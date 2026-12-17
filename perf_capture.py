#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""自由使用 + 自动采集的性能定位工具。

用途：测试同学像平时一样随意使用真机上的 App，本脚本在电脑侧全程采集，结束后自动出报告，回答：
  - 整段使用里哪个模块、哪个函数最占 CPU；
  - 哪些时段是 CPU / 功率高峰，高峰时比平稳时多出来的是哪些函数；
  - 采集期间的温度档位、整机功率、电池温度、电量怎么变化（时间线）。

不需要按固定步骤操作。想给时间线加说明时，随时在终端输入一句话再回车（例如「开始对话」），
会作为标记出现在报告里；不输入也不影响结果。

采集手段：
  - CPU 函数 + GPU / 屏幕 / 网络耗电分项 + 内存峰值：`xcrun xctrace record --template "Power Profiler"`，
    整段录成一份 trace（真机实测该模板同时带 CPU 采样表）；
  - 整机功率 / 电池温度 / 电量：`idevicediagnostics`（可选，未安装则跳过；`brew install libimobiledevice`）。

用法：
  python3 tools/perf_capture.py record                  # 开始采集，输入 q 回车（或 Ctrl-C）结束并出报告
  python3 tools/perf_capture.py record --minutes 20     # 采 20 分钟后自动结束
  python3 tools/perf_capture.py analyze <输出目录>       # 对已有目录重新分析
  python3 tools/perf_capture.py analyze <输出目录> --groups-config 分组.json  # 换一套模块细分方式
  python3 tools/perf_capture.py analyze-trace x.trace   # 分析任意一份 Time Profiler trace
  python3 tools/perf_capture.py export-index            # 打包时生成「类型→模块」对照表，随包发给没有源码的电脑

输出：report.md 是主报告（总览、模块汇总、整个 App 的前 20 名函数、高峰分析、时间线）；modules/ 下每个模块一份专项报告
（时间线、完整函数表、线程、热点函数调用栈），主报告的模块汇总表里有链接；配套数据文件 modules_timeline.csv、
modules_function_timeline.csv、modules_full.json。默认把感知的人脸 / 人体 / 手部检测、人脸特征编码、身份识别与比对、
人员融合和注意力单独拆成组，其余代码按模块目录各成一组。

没有源码的电脑（测试用）：把本脚本和打包时生成的 perf_type_index.json 放在同一个目录即可，
模块排行靠这份对照表；默认输出到当前目录下的 perf_measurements/。

前提：手机已连接并信任本机、App 已在前台运行；测试包须带符号（本机编译的
ReleaseInternal / Profile 包），否则函数名只有地址。只依赖 Python 标准库。
"""

import argparse
import csv
import json
import os
import plistlib
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
import xml.etree.ElementTree as ET
import xml.parsers.expat
from collections import defaultdict
from datetime import datetime

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(SCRIPT_DIR)
# 脚本是否在仓库里运行（旁边有源码）。测试电脑上只有脚本，没有源码。
HAS_SOURCE = os.path.isdir(os.path.join(REPO_ROOT, "RubyAR")) and os.path.isdir(os.path.join(REPO_ROOT, "帮助文档"))
DEFAULT_OUT_ROOT = (os.path.join(REPO_ROOT, "帮助文档", "模块功能", "功耗优化", "measurements") if HAS_SOURCE
                    else os.path.join(os.getcwd(), "perf_measurements"))
# 「类型→模块」对照表的默认文件名：打包的电脑用 export-index 生成，随包发给没有源码的电脑。
TYPE_INDEX_FILE = "perf_type_index.json"

# 视为「我们自己的代码」的二进制：路径里带 .app/ 的主程序与内嵌框架。
DEFAULT_APP_BINARY_REGEX = r"\.app/"
HEX_NAME = re.compile(r"^(0x[0-9a-fA-F]+|<unknown>|\?\?\?)$")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
TYPE_DECL = re.compile(r"^\s*(?:(?:public|internal|private|fileprivate|open|final|indirect|nonisolated|@\w+(?:\([^)]*\))?)\s+)*"
                       r"(?:class|struct|enum|actor|protocol)\s+([A-Za-z_][A-Za-z0-9_]*)", re.M)


# --------------------------------------------------------------------------
# 模块归属：扫描仓库里的类型声明，建立「类型名 → 模块目录」索引
# --------------------------------------------------------------------------

def module_of_path(rel_path):
    """把源码相对路径折叠成模块名，例如 RubyAR/Capabilities/SpeechKit/x.swift → Capabilities/SpeechKit。"""
    parts = rel_path.split(os.sep)
    if parts and parts[0] == "RubyAR":
        parts = parts[1:]
    dirs = parts[:-1]
    if not dirs:
        return "App 根目录"
    depth = 2
    # Services / Behavior 下面还有一层真正的域，多取一级才有区分度。
    if len(dirs) >= 3 and dirs[0] == "Capabilities" and dirs[1] in ("Services", "Behavior"):
        depth = 3
    return "/".join(dirs[:depth])


def scan_types(repo_root):
    """扫描源码里的类型声明，返回 ({类型名: 模块名}, {类型名: 源码目录})。

    同名类型出现在多处时取出现次数最多的那个。源码目录比模块名细（例如
    Capabilities/Perception/Detection/Face），专项报告靠它把同一个模块下的人脸 / 人体 / 手部检测分开。
    """
    votes = defaultdict(lambda: defaultdict(int))
    dir_votes = defaultdict(lambda: defaultdict(int))
    src_root = os.path.join(repo_root, "RubyAR")
    for dirpath, dirnames, filenames in os.walk(src_root):
        dirnames[:] = [d for d in dirnames if not d.startswith(".") and d not in ("Pods", "build")]
        for fn in filenames:
            if not fn.endswith(".swift"):
                continue
            full = os.path.join(dirpath, fn)
            try:
                with open(full, "r", encoding="utf-8", errors="ignore") as f:
                    text = f.read()
            except OSError:
                continue
            rel = os.path.relpath(full, repo_root)
            module = module_of_path(rel)
            parts = rel.split(os.sep)
            src_dir = "/".join(parts[1:-1] if parts[0] == "RubyAR" else parts[:-1])
            for name in TYPE_DECL.findall(text):
                votes[name][module] += 1
                dir_votes[name][src_dir] += 1
    pick = lambda table: {name: max(v.items(), key=lambda kv: kv[1])[0] for name, v in table.items()}
    return pick(votes), pick(dir_votes)


def build_type_index(repo_root):
    """返回 {类型名: 模块名}。"""
    return scan_types(repo_root)[0]


def load_type_index(explicit_path=None):
    """取「类型名 → 模块名」索引，返回 (索引, 来源说明, 打包时的代码版本, 类型名 → 源码目录)。

    最后一项只给专项报告用；旧版对照表里没有，返回空字典，专项报告退回到只按类型名分组。

    代码版本只有对照表里才有（打包时记下的）；现扫本机源码时不知道被测的包是哪一版代码，返回 None。

    顺序：--type-index 指定的文件 → 脚本旁边的 perf_type_index.json → 现扫源码 → 空（模块排行失效）。
    对照表优先于源码，是为了让报告和被测的那个包对应，而不是和本机当前检出的代码对应。
    """
    path = explicit_path or os.path.join(SCRIPT_DIR, TYPE_INDEX_FILE)
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        return data.get("types") or {}, "对照表 %s（生成于 %s，代码版本 %s）" % (
            os.path.basename(path), data.get("generated_at", "?"), data.get("commit", "?")), data.get("commit"), \
            data.get("dirs") or {}
    if explicit_path:
        raise SystemExit("找不到对照表：%s" % explicit_path)
    if HAS_SOURCE:
        index, dirs = scan_types(REPO_ROOT)
        return index, "本机源码", None, dirs
    return {}, None, None, {}


def source_commit():
    """当前代码的版本：提交号 + 分支；有未提交改动时注明，因为那样光凭提交号还原不出这份代码。"""
    def git(*a):
        return run(["git", "-C", REPO_ROOT] + list(a)).stdout.strip()
    sha = git("rev-parse", "--short", "HEAD")
    if not sha:
        return "?"
    text = sha
    branch = git("branch", "--show-current")
    if branch:
        text += "（%s）" % branch
    # 只看被跟踪的 App 源码目录，工具和文档的改动不影响打出来的包。
    if git("status", "--porcelain", "--untracked-files=no", "--", "RubyAR", "RubyAR.xcodeproj", "Podfile.lock"):
        text += " + 未提交改动"
    return text


def cmd_export_index(args):
    """扫描源码生成对照表。应在打包的那台电脑、打包用的那份代码上执行。"""
    if not HAS_SOURCE:
        raise SystemExit("本机没有源码，无法生成对照表。请在打包的电脑上、仓库目录里执行。")
    index, dirs = scan_types(REPO_ROOT)
    commit = source_commit()
    out = os.path.abspath(args.out or TYPE_INDEX_FILE)
    with open(out, "w", encoding="utf-8") as f:
        json.dump({"generated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"), "commit": commit, "types": index,
                   "dirs": dirs},
                  f, ensure_ascii=False, indent=0, sort_keys=True)
    print("已生成对照表：%s（%d 个类型，代码版本 %s）" % (out, len(index), commit))
    print("把它和 perf_capture.py 放在同一个目录，一起发给测试。")
    return 0


def module_of_frame(func_name, binary_name, main_binary, type_index):
    """给一个应用侧栈帧定模块：内嵌三方框架按二进制名，主程序按符号里的类型名查索引。"""
    # Debug 包的应用代码在 <App>.debug.dylib 里（真机实测），同样算主程序，按类型名归模块。
    is_main = binary_name in (main_binary, "%s.debug.dylib" % main_binary)
    if binary_name and main_binary and not is_main:
        return "内嵌库/" + binary_name
    for token in IDENT.findall(func_name or ""):
        if token in type_index:
            return type_index[token]
    if func_name and "::" in func_name:
        return "C++/" + func_name.split("::")[0].split()[-1]
    return "App 未归类"


# --------------------------------------------------------------------------
# xctrace 导出解析
# --------------------------------------------------------------------------

def run(cmd, **kwargs):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, **kwargs)


def export_table(trace_path, schema, out_path):
    """导出 trace 里指定 schema 的表；表不存在时返回 False。"""
    xpath = '/trace-toc/run[@number="1"]/data/table[@schema="%s"]' % schema
    with open(out_path, "w", encoding="utf-8") as f:
        proc = subprocess.run(["xcrun", "xctrace", "export", "--input", trace_path, "--xpath", xpath],
                              stdout=f, stderr=subprocess.PIPE, text=True)
    return proc.returncode == 0 and os.path.getsize(out_path) > 200


def iter_time_profile(xml_path):
    """流式解析 time-profile 表，逐条产出 (采样时刻 ns, 线程描述, 权重 ns, 栈帧元组)。

    使用 C 层 expat 流式解析，避免 ElementTree 构造海量 Element；
    sample-time 按时间顺序出现且只会被相近行 ref，用滚动窗口限制内存，防止 8 小时大 XML 把 8GB 内存打爆触发交换。
    """
    binaries = {}
    frames = {}
    backtraces = {}
    tagged = {}
    weights = {}
    threads = {}
    times = {}

    row_t = 0
    row_thread = "?"
    row_weight = 0
    row_stack = None
    row_tagged = None

    in_bt_id = None
    bt_frames = []
    in_tagged_id = None
    tagged_bt = None
    in_frame_id = None
    frame_name = "?"
    frame_bin = ("?", "")
    text_tag = None
    text_id = None
    text_buf = []
    yield_buf = []

    def start(name, attrs):
        nonlocal row_t, row_thread, row_weight, row_stack, row_tagged
        nonlocal in_bt_id, bt_frames, in_tagged_id, tagged_bt
        nonlocal in_frame_id, frame_name, frame_bin, text_tag, text_id, text_buf
        if name == "row":
            row_t = 0
            row_thread = "?"
            row_weight = 0
            row_stack = None
            row_tagged = None
        elif name == "frame":
            ref = attrs.get("ref")
            if ref is not None:
                f = frames.get(int(ref))
                if f is not None:
                    bt_frames.append(f)
            else:
                eid = attrs.get("id")
                in_frame_id = int(eid) if eid is not None else -1
                frame_name = attrs.get("name") or "?"
                frame_bin = ("?", "")
        elif name == "binary":
            ref = attrs.get("ref")
            if ref is not None:
                frame_bin = binaries.get(int(ref), ("?", ""))
            else:
                b = (attrs.get("name") or "?", attrs.get("path") or "")
                eid = attrs.get("id")
                if eid is not None:
                    binaries[int(eid)] = b
                frame_bin = b
        elif name == "backtrace":
            ref = attrs.get("ref")
            if ref is not None:
                bt = backtraces.get(int(ref), ())
                if in_tagged_id is not None:
                    tagged_bt = bt
                else:
                    row_stack = bt
            else:
                eid = attrs.get("id")
                in_bt_id = int(eid) if eid is not None else -1
                bt_frames = []
        elif name == "sample-time":
            ref = attrs.get("ref")
            if ref is not None:
                row_t = times.get(int(ref), 0)
            else:
                eid = attrs.get("id")
                text_tag = "sample-time"
                text_id = int(eid) if eid is not None else None
                text_buf = []
        elif name == "weight":
            ref = attrs.get("ref")
            if ref is not None:
                row_weight = weights.get(int(ref), 0)
            else:
                eid = attrs.get("id")
                text_tag = "weight"
                text_id = int(eid) if eid is not None else None
                text_buf = []
        elif name == "thread":
            ref = attrs.get("ref")
            if ref is not None:
                row_thread = threads.get(int(ref), "?")
            else:
                fmt = attrs.get("fmt") or "?"
                eid = attrs.get("id")
                if eid is not None:
                    threads[int(eid)] = fmt
                row_thread = fmt
        elif name == "tagged-backtrace":
            ref = attrs.get("ref")
            if ref is not None:
                row_tagged = tagged.get(int(ref), ())
            else:
                eid = attrs.get("id")
                in_tagged_id = int(eid) if eid is not None else -1
                tagged_bt = None

    def char_data(data):
        if text_tag is not None:
            text_buf.append(data)

    def end_el(name):
        nonlocal row_t, row_weight, row_stack, row_tagged
        nonlocal in_bt_id, in_tagged_id, tagged_bt, in_frame_id, text_tag, text_id
        if name == "row":
            if row_weight:
                st = row_tagged if row_tagged is not None else (row_stack or ())
                yield_buf.append((row_t, row_thread, row_weight, st))
            if len(times) > 4096:
                times.clear()
        elif name == "frame" and in_frame_id is not None:
            f = (frame_name, frame_bin[0], frame_bin[1])
            if in_frame_id >= 0:
                frames[in_frame_id] = f
            bt_frames.append(f)
            in_frame_id = None
        elif name == "backtrace" and in_bt_id is not None:
            bt = tuple(bt_frames)
            if in_bt_id >= 0:
                backtraces[in_bt_id] = bt
            if in_tagged_id is not None:
                tagged_bt = bt
            else:
                row_stack = bt
            in_bt_id = None
        elif name == "sample-time" and text_tag == "sample-time":
            try:
                v = int("".join(text_buf))
            except ValueError:
                v = 0
            if text_id is not None:
                times[text_id] = v
            row_t = v
            text_tag = None
        elif name == "weight" and text_tag == "weight":
            try:
                v = int("".join(text_buf))
            except ValueError:
                v = 0
            if text_id is not None:
                weights[text_id] = v
            row_weight = v
            text_tag = None
        elif name == "tagged-backtrace" and in_tagged_id is not None:
            bt = tagged_bt or ()
            if in_tagged_id >= 0:
                tagged[in_tagged_id] = bt
            row_tagged = bt
            in_tagged_id = None

    p = xml.parsers.expat.ParserCreate()
    p.buffer_text = True
    p.StartElementHandler = start
    p.CharacterDataHandler = char_data
    p.EndElementHandler = end_el

    total_size = os.path.getsize(xml_path)
    read_bytes = 0
    next_report = 10
    with open(xml_path, "rb") as f:
        while True:
            buf = f.read(4 * 1024 * 1024)
            if not buf:
                p.Parse(b"", True)
                if yield_buf:
                    yield from yield_buf
                    yield_buf.clear()
                break
            p.Parse(buf, False)
            if yield_buf:
                yield from yield_buf
                yield_buf.clear()
            read_bytes += len(buf)
            if total_size > 200 * 1024 * 1024:
                pct = int(read_bytes * 100 / total_size)
                if pct >= next_report:
                    print("  解析进度：%d%%（%.1f / %.1f MB，唯一栈 %d）"
                          % (pct, read_bytes / 1024 / 1024, total_size / 1024 / 1024, len(backtraces)), flush=True)
                    next_report = (pct // 10 + 1) * 10


def parse_thermal(xml_path):
    """解析温度档位区间表，返回 [(开始秒, 持续秒, 档位)]，按出现顺序。"""
    ids = {}
    result = []
    for _, el in ET.iterparse(xml_path, events=("end",)):
        el_id = el.get("id")
        if el.tag == "row":
            children = list(el)
            def val(child):
                return ids.get(child.get("ref") or child.get("id"))
            # 列顺序固定为 start / duration / end / thermal-state，start 与 end 同为 start-time 标签。
            start = next((val(c) for c in children if c.tag == "start-time"), 0)
            duration = next((val(c) for c in children if c.tag == "duration"), 0)
            state = next((val(c) for c in children if c.tag == "thermal-state"), None)
            if state is not None:
                result.append(((start or 0) / 1e9, (duration or 0) / 1e9, state))
            el.clear()
        elif el_id is not None and el.tag in ("start-time", "duration"):
            ids[el_id] = int(el.text or 0)
        elif el_id is not None and el.tag == "thermal-state":
            ids[el_id] = el.text
    return result


def trace_start_epoch(trace_path):
    """从 trace 目录信息里读录制开始的墙上时间（秒），用于把功率读数、标记对齐到采样时间轴。"""
    out = run(["xcrun", "xctrace", "export", "--input", trace_path, "--toc"]).stdout
    m = re.search(r"<start-date>([^<]+)</start-date>", out)
    if not m:
        return None
    try:
        return datetime.fromisoformat(m.group(1)).timestamp()
    except ValueError:
        return None


# --------------------------------------------------------------------------
# 聚合
# --------------------------------------------------------------------------

# 栈上没有应用代码的采样，按栈里出现的系统库归类（从上到下第一条命中的规则生效）。
# 这些耗时是我们的调用间接引起的，只是发生在系统的后台线程上，栈里看不到发起方。
SYSTEM_CATEGORIES = (
    ("视觉检测与模型推理（Vision / CoreML 的后台部分）",
     re.compile(r"^(Vision|Espresso|CoreML|AppleNeuralEngine|ANEServices|MLCompute|BNNS)")),
    ("GPU 提交与画面合成", re.compile(r"^(Metal|IOGPU|QuartzCore|FramePacing|AGX|CoreAnimation|RenderBox)")),
    ("相机取帧", re.compile(r"^(CMCapture|AVFCapture|CoreMedia)")),
    ("图像格式转换与缩放", re.compile(r"^(vImage|VideoToolbox|CoreVideo|IOSurface|CoreImage|CoreGraphics|libvDSP)")),
    ("音频输入输出", re.compile(r"^(AVFAudio|AudioToolbox|libEmbeddedSystemAUs|libAudioToolboxUtility|CoreAudio|caulk)")),
    ("运动传感器（IMU）", re.compile(r"^CoreMotion")),
    ("网页引擎（JavaScriptCore / WebKit）", re.compile(r"^(JavaScriptCore|WebKit|WebCore)")),
    ("网络", re.compile(r"^(Network|CFNetwork|libnetwork|Security|libboringssl)")),
    ("蓝牙", re.compile(r"^CoreBluetooth")),
    ("界面框架（UIKit / SwiftUI）", re.compile(r"^(UIKit|SwiftUI|AttributeGraph|BackBoardServices)")),
)
# 通用底层库：出现在几乎所有栈里，不能说明在干什么，归类时跳过。
GENERIC_LIB = re.compile(r"^(libsystem_|libdispatch|libobjc|CoreFoundation$|Foundation$|libswift|dyld|libdyld|libc\+\+|"
                         r"libxpc|IOKit$|\?$)")
SYSTEM_UNKNOWN = "线程调度 / 栈不完整（只有内核与线程库，看不出来源）"


def classify_system_stack(stack):
    """给一条不含应用代码的栈归类，返回 (类别, 代表函数)。代表函数取离叶子最近的、属于该类系统库的函数。"""
    for title, pattern in SYSTEM_CATEGORIES:
        for name, binary, _ in stack:
            if pattern.match(binary or ""):
                return title, "%s  (%s)" % (name, binary)
    for name, binary, _ in stack:
        if not GENERIC_LIB.match(binary or "?"):
            return "其它系统库", "%s  (%s)" % (name, binary)
    return SYSTEM_UNKNOWN, "%s  (%s)" % (stack[0][0], stack[0][1]) if stack else "(无调用栈)"


def aggregate(samples, app_binary_regex, type_index, process_name, window_s, collector=None):
    """把采样聚合成整体排行 + 按时间窗的排行。权重单位统一为 ns 的 CPU 时间。

    collector 是可选的 ModuleCollector：同一遍采样里顺带收集各模块专项报告的数据，长录制不用再读第二遍。
    """
    app_re = re.compile(app_binary_regex)
    total = 0
    self_by_func = defaultdict(int)       # 叶子函数自身耗时（含系统库）
    attributed = defaultdict(int)         # 归到「离叶子最近的应用侧函数」
    inclusive = defaultdict(int)          # 应用侧函数含子调用耗时
    by_module = defaultdict(int)
    by_leaf_lib = defaultdict(int)
    by_thread = defaultdict(int)
    windows = {}                          # 窗口序号 → {total, attributed, by_module}
    app_frames = unsymbolicated = 0
    t_min = t_max = None
    owner_cache = {}                      # 栈元组 → (归属函数, 模块, 应用帧数, 未符号化帧数, 去重后的应用帧)
    system_by_category = defaultdict(int)  # 无应用栈的采样按系统库归类
    system_detail = defaultdict(int)       # (类别, 代表函数) → 耗时
    system_cache = {}

    for t, thread, weight, stack in samples:
        total += weight
        t_min = t if t_min is None else min(t_min, t)
        t_max = t if t_max is None else max(t_max, t)
        thread_name = thread.split(" (")[0].strip() or thread
        by_thread[thread_name] += weight
        win = windows.get(int(t / 1e9 // window_s))
        if win is None:
            win = windows[int(t / 1e9 // window_s)] = {
                "total": 0, "attributed": defaultdict(int), "by_module": defaultdict(int)}
        win["total"] += weight

        if stack:
            leaf = stack[0]
            self_by_func[(leaf[0], leaf[1])] += weight
            by_leaf_lib[leaf[1]] += weight
        info = owner_cache.get(stack)
        if info is None:
            owner, n_app, n_hex, uniq = None, 0, 0, []
            for name, binary, path in stack:
                if not app_re.search(path or ""):
                    continue
                n_app += 1
                if HEX_NAME.match(name):
                    n_hex += 1
                if owner is None:
                    owner = (name, binary)
                if (name, binary) not in uniq:
                    uniq.append((name, binary))
            # 栈上没有应用代码时，模块直接记成按系统库归出的类别（如「系统：视觉检测与模型推理」），
            # 不再笼统记成一行「系统 / 无应用栈」。
            if not stack:
                owner_key, module = ("(无调用栈)", ""), "系统：" + SYSTEM_UNKNOWN
            elif owner is None:
                owner_key = ("(系统库 %s，栈上无应用代码)" % stack[0][1], "")
                module = "系统：" + classify_system_stack(stack)[0]
            else:
                owner_key = owner
                module = module_of_frame(owner[0], owner[1], process_name, type_index)
            if len(owner_cache) > 50000:
                owner_cache.clear()
            info = owner_cache[stack] = (owner_key, module, n_app, n_hex, tuple(uniq))
        owner_key, module, n_app, n_hex, uniq = info
        app_frames += n_app
        unsymbolicated += n_hex
        for key in uniq:
            inclusive[key] += weight
        attributed[owner_key] += weight
        by_module[module] += weight
        if n_app == 0:
            category = system_cache.get(stack)
            if category is None:
                if len(system_cache) > 50000:
                    system_cache.clear()
                category = system_cache[stack] = classify_system_stack(stack)
            system_by_category[category[0]] += weight
            system_detail[category] += weight
        win["attributed"][owner_key] += weight
        win["by_module"][module] += weight
        if collector is not None:
            collector.add(int(t / 1e9 // window_s), thread, weight, stack, owner_key, module)

    duration = ((t_max - t_min) / 1e9) if (t_min is not None and t_max > t_min) else 0.0
    return {
        "total_ns": total,
        "duration_s": duration,
        "window_s": window_s,
        "windows": windows,
        "self_by_func": self_by_func,
        "attributed": attributed,
        "inclusive": inclusive,
        "by_module": by_module,
        "by_leaf_lib": by_leaf_lib,
        "by_thread": by_thread,
        "system_by_category": system_by_category,
        "system_detail": system_detail,
        "unsymbolicated_ratio": (unsymbolicated / app_frames) if app_frames else 0.0,
    }


def iter_table_rows(xml_path):
    """通用解析：把导出的表逐行还原成 {列名: 文本值}，处理 id / ref 去重；空单元格为 None。"""
    ids, columns = {}, []
    for _, el in ET.iterparse(xml_path, events=("end",)):
        if el.tag == "mnemonic":
            columns.append(el.text)
        elif el.tag == "row":
            values = []
            for cell in el:
                if cell.tag == "sentinel":
                    values.append(None)
                elif cell.get("ref") is not None:
                    values.append(ids.get(cell.get("ref")))
                else:
                    values.append(cell.text if cell.text is not None else cell.get("fmt"))
            yield dict(zip(columns, values))
            el.clear()
        elif el.get("id") is not None:
            ids[el.get("id")] = el.text if el.text is not None else el.get("fmt")


# Power Profiler 的耗电分项：系统给的无量纲「影响分」，只能比大小和看占比，不是瓦数。
SUBSYSTEMS = (("cpu", "cpu-impact", "CPU"), ("gpu", "gpu-impact", "GPU"),
              ("display", "display-impact", "屏幕"), ("network", "networking-impact", "网络"))


def parse_subsystem_impact(xml_path):
    """解析各子系统耗电影响分，返回 {分项: [(开始秒, 持续秒, 分值)]}。"""
    result = {key: [] for key, _, _ in SUBSYSTEMS}
    for row in iter_table_rows(xml_path):
        try:
            start, duration = int(row["start"]) / 1e9, int(row["duration"]) / 1e9
        except (KeyError, TypeError, ValueError):
            continue
        for key, column, _ in SUBSYSTEMS:
            if row.get(column) is not None:
                result[key].append((start, duration, float(row[column])))
    return result


def parse_process_metrics(xml_path):
    """解析进程级指标（内存峰值、磁盘读写、每秒指令数），返回 {指标名: [数值]}。"""
    result = defaultdict(list)
    for row in iter_table_rows(xml_path):
        try:
            result[row["name"]].append(float(row["metric-value"]))
        except (KeyError, TypeError, ValueError):
            continue
    return dict(result)


def detect_target_pid(trace_path):
    """从同目录 xctrace.log 里读取被附加进程的 PID；找不到返回 None。"""
    log_path = os.path.join(os.path.dirname(os.path.abspath(trace_path)), "xctrace.log")
    if not os.path.isfile(log_path):
        return None
    try:
        with open(log_path, "r", encoding="utf-8", errors="ignore") as f:
            head = f.read(4096)
    except OSError:
        return None
    m = re.search(r"Attaching to:.*?\((\d+)\)", head)
    return int(m.group(1)) if m else None


def prepare_fast_trace(trace_path, work_dir):
    """大 trace 的 form.template 会包含数百万条无关系统线程，触发 xctrace 的 O(N^2) 解码瓶颈。

    在 work_dir 里用硬链接建一份临时副本，只保留目标进程的线程字典并压缩 $objects，不改动原始 trace。
    返回 (实际用于导出的 trace 路径, 是否使用了加速副本)。
    """
    ft_src = os.path.join(trace_path, "form.template")
    if not os.path.isfile(ft_src) or os.path.getsize(ft_src) < 10 * 1024 * 1024:
        return trace_path, False
    fast_dst = os.path.join(work_dir, "fast.trace")
    if os.path.isfile(os.path.join(fast_dst, "form.template")):
        print("复用已准备好的加速 trace 副本 ……", flush=True)
        return fast_dst, True
    target_pid = detect_target_pid(trace_path)
    if target_pid is None:
        return trace_path, False
    print("检测到超大 form.template（%.1f MB），正在生成临时精简副本（保留 PID %d，不改动原 trace）……"
          % (os.path.getsize(ft_src) / 1024 / 1024, target_pid), flush=True)
    with open(ft_src, "rb") as f:
        data = plistlib.load(f)
    objs = data.get("$objects") or []
    pruned = False
    for idx, o in enumerate(objs):
        if isinstance(o, dict) and "$class" in o and isinstance(o["$class"], plistlib.UID):
            cls = objs[o["$class"].data]
            if isinstance(cls, dict) and cls.get("$classname") == "XRIntKeyedDictionary" and "$0" in o and o["$0"] > 5000:
                cnt = o["$0"]
                v0 = objs[o["$2"].data] if isinstance(o.get("$2"), plistlib.UID) else None
                if isinstance(v0, dict) and "pid" in v0 and "tid" in v0:
                    kept = []
                    for i in range(cnt):
                        ku = o["$%d" % (2 * i + 1)]
                        vu = o["$%d" % (2 * i + 2)]
                        v = objs[vu.data] if isinstance(vu, plistlib.UID) else vu
                        if isinstance(v, dict) and v.get("pid") == target_pid:
                            kept.append((ku, vu))
                    new_o = {"$class": o["$class"], "$0": len(kept)}
                    for j, (ku, vu) in enumerate(kept):
                        new_o["$%d" % (2 * j + 1)] = ku
                        new_o["$%d" % (2 * j + 2)] = vu
                    objs[idx] = new_o
                    pruned = True
                    print("  已过滤无关线程字典：%d → %d 条" % (cnt, len(kept)), flush=True)
    if not pruned:
        return trace_path, False

    # 从 $top 做 BFS 压缩 $objects，去掉未被引用的数百万个线程对象
    uid_map = {0: 0}
    new_objs = [objs[0]]
    queue = []

    def remap(val):
        if isinstance(val, plistlib.UID):
            old = val.data
            if old not in uid_map:
                uid_map[old] = len(new_objs)
                new_objs.append(None)
                queue.append(old)
            return plistlib.UID(uid_map[old])
        if isinstance(val, list):
            return [remap(x) for x in val]
        if isinstance(val, dict):
            return {k: remap(v) for k, v in val.items()}
        return val

    data["$top"] = remap(data["$top"])
    qi = 0
    while qi < len(queue):
        old = queue[qi]
        qi += 1
        new_objs[uid_map[old]] = remap(objs[old])
    data["$objects"] = new_objs

    if os.path.exists(fast_dst):
        shutil.rmtree(fast_dst)
    shutil.copytree(trace_path, fast_dst, copy_function=os.link)
    ft_dst = os.path.join(fast_dst, "form.template")
    os.unlink(ft_dst)
    with open(ft_dst, "wb") as f:
        plistlib.dump(data, f, fmt=plistlib.FMT_BINARY)
    print("  临时精简副本就绪（form.template %.1f MB，对象数 %d → %d）"
          % (os.path.getsize(ft_dst) / 1024 / 1024, len(objs), len(new_objs)), flush=True)
    return fast_dst, True


def xml_is_complete(path):
    if not os.path.isfile(path) or os.path.getsize(path) <= 200:
        return False
    try:
        with open(path, "rb") as f:
            f.seek(max(0, os.path.getsize(path) - 256))
            tail = f.read()
        return b"</trace-query-result>" in tail
    except OSError:
        return False


def analyze_trace(trace_path, work_dir, app_binary_regex, type_index, process_name, window_s,
                  collector=None, fallback_start_epoch=None):
    os.makedirs(work_dir, exist_ok=True)
    export_trace, used_fast = prepare_fast_trace(trace_path, work_dir)
    tp_xml = os.path.join(work_dir, "time_profile.xml")
    if xml_is_complete(tp_xml):
        print("复用已导出的 time_profile.xml（%.1f MB）……" % (os.path.getsize(tp_xml) / 1024 / 1024), flush=True)
    else:
        print("正在导出 time-profile（长录制需数分钟，请稍候）……", flush=True)
        if not export_table(export_trace, "time-profile", tp_xml):
            raise RuntimeError("trace 里没有 time-profile 表（是否用 Power Profiler 或 Time Profiler 模板录制？）: %s" % trace_path)
    print("正在流式解析 time-profile（%.1f MB）……" % (os.path.getsize(tp_xml) / 1024 / 1024), flush=True)
    agg = aggregate(iter_time_profile(tp_xml), app_binary_regex, type_index, process_name, window_s, collector)
    try:
        os.remove(tp_xml)
    except OSError:
        pass
    print("正在导出温度档位 / GPU 耗电分项 / 进程指标 ……", flush=True)
    thermal_xml = os.path.join(work_dir, "thermal.xml")
    agg["thermal"] = parse_thermal(thermal_xml) if export_table(
        export_trace, "device-thermal-state-intervals", thermal_xml) else []
    # 以下两张表只有 Power Profiler 模板才有；用 Time Profiler 录的旧 trace 没有，报告里对应部分自动省略。
    impact_xml = os.path.join(work_dir, "impact.xml")
    agg["subsystem"] = parse_subsystem_impact(impact_xml) if export_table(
        export_trace, "ProcessSubsystemPowerImpact", impact_xml) else {}
    metrics_xml = os.path.join(work_dir, "metrics.xml")
    agg["process_metrics"] = parse_process_metrics(metrics_xml) if export_table(
        export_trace, "metal-perf-overview-process-metric", metrics_xml) else {}
    agg["start_epoch"] = fallback_start_epoch if (used_fast and fallback_start_epoch) else (
        trace_start_epoch(export_trace) or fallback_start_epoch)
    return agg


# --------------------------------------------------------------------------
# 整机功率 / 电池温度轮询（可选）
# --------------------------------------------------------------------------

def find_keys(obj, wanted, found=None):
    """在嵌套 plist 里递归找指定键，先找到的优先。"""
    found = {} if found is None else found
    if isinstance(obj, dict):
        # 先收本层再往下找：CurrentCapacity 顶层是百分比，嵌套层里同名键是 mAh，要取顶层的。
        for k, v in obj.items():
            if k in wanted and k not in found and isinstance(v, (int, float, bool)):
                found[k] = v
        for v in obj.values():
            find_keys(v, wanted, found)
    elif isinstance(obj, list):
        for v in obj:
            find_keys(v, wanted, found)
    return found


class PowerPoller(threading.Thread):
    """后台每隔 interval 秒读一次电池诊断数据。未安装 idevicediagnostics 时不启动。"""

    WANTED = ("SystemLoad", "SystemPowerIn", "Temperature", "CurrentCapacity", "IsCharging")

    def __init__(self, udid, interval=2.0):
        super().__init__(daemon=True)
        self.udid, self.interval = udid, interval
        self.rows, self._stop_flag = [], threading.Event()
        self.error = None

    @staticmethod
    def executable():
        bundled = os.path.join(SCRIPT_DIR, ".loona-dependencies", "bin", "idevicediagnostics")
        return shutil.which("idevicediagnostics") or shutil.which(bundled)

    @staticmethod
    def available():
        return PowerPoller.executable() is not None

    def read_once(self):
        proc = run([self.executable(), "-u", self.udid, "ioregentry", "AppleSmartBattery"], timeout=10)
        if proc.returncode != 0 or not proc.stdout.strip():
            raise RuntimeError(proc.stderr.strip() or "idevicediagnostics 无输出")
        return find_keys(plistlib.loads(proc.stdout.encode("utf-8")), self.WANTED)

    def run(self):
        while not self._stop_flag.is_set():
            try:
                row = self.read_once()
                row["ts"] = time.time()
                self.rows.append(row)
            except Exception as exc:  # 读数失败不打断录制，只记一次原因
                self.error = str(exc)
            self._stop_flag.wait(self.interval)

    def stop(self):
        self._stop_flag.set()
        self.join(timeout=15)


# --------------------------------------------------------------------------
# 测试环境：机型、系统、包版本、电池健康度、起始电量
# --------------------------------------------------------------------------
# 历史功耗测试表明起始电量、电池健康度、机型、屏幕亮度都会明显改变结果，
# 所以每次录制都记下来，报告之间才知道能不能比。

BATTERY_ENV_KEYS = ("DesignCapacity", "NominalChargeCapacity", "AppleRawMaxCapacity", "CycleCount",
                    "CurrentCapacity", "IsCharging", "ExternalConnected", "Temperature")


def devicectl_json(args):
    """跑一条 devicectl 命令并取它的 JSON 结果；失败返回 {}。"""
    fd, path = tempfile.mkstemp(suffix=".json")
    os.close(fd)
    try:
        run(["xcrun", "devicectl"] + args + ["--json-output", path], timeout=60)
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f).get("result") or {}
    except Exception:
        return {}
    finally:
        os.unlink(path)


def battery_health_pct(batt):
    """估算电池最大容量百分比 = 当前满充容量 ÷ 设计容量。和「设置 → 电池健康」里的数接近但不保证相同。"""
    design = batt.get("DesignCapacity")
    full = batt.get("NominalChargeCapacity") or batt.get("AppleRawMaxCapacity")
    if not design or not full:
        return None
    return round(100.0 * full / design, 1)


def collect_environment(udid, process_name, note):
    """录制开始时采一次测试环境。每一项都可能取不到（没装工具、无线连接等），取不到就留空。"""
    env = {"note": note or None}
    details = devicectl_json(["device", "info", "details", "--device", udid])
    hw, dev = details.get("hardwareProperties") or {}, details.get("deviceProperties") or {}
    env["model"] = hw.get("marketingName")
    env["product_type"] = hw.get("productType")
    env["os_version"] = dev.get("osVersionNumber")
    env["os_build"] = dev.get("osBuildUpdate")
    # wired = USB 线（会给手机充电）；localNetwork = 无线连接。充电方式影响发热，必须记。
    env["transport"] = (details.get("connectionProperties") or {}).get("transportType")

    bundle_id = BUNDLE_IDS.get(process_name)
    if bundle_id:
        apps = devicectl_json(["device", "info", "apps", "--device", udid, "--bundle-id", bundle_id]).get("apps") or []
        if apps:
            env["app_version"] = apps[0].get("version")
            env["app_build"] = apps[0].get("bundleVersion")

    if PowerPoller.available():
        try:
            proc = run([PowerPoller.executable(), "-u", udid, "ioregentry", "AppleSmartBattery"], timeout=10)
            batt = find_keys(plistlib.loads(proc.stdout.encode("utf-8")), BATTERY_ENV_KEYS)
            env["battery"] = batt
            env["battery_health_pct"] = battery_health_pct(batt)
        except Exception as exc:
            env["battery_error"] = str(exc)
    return env


def environment_lines(env):
    """把测试环境排成报告里的一张表。"""
    if not env:
        return []
    batt = env.get("battery") or {}
    transport = {"wired": "USB 线（同时在给手机充电）", "localNetwork": "无线连接（未接线）"}.get(
        env.get("transport"), env.get("transport"))

    # 电池数据走 USB 线上的诊断通道，无线连接或没装 libimobiledevice 时读不到。
    no_batt = "未取到（需 USB 连接并安装 libimobiledevice）"

    def val(v, fmt="%s", missing="未取到"):
        return (fmt % v) if v not in (None, "") else missing

    rows = [("机型", val(env.get("model")) + ("（%s）" % env["product_type"] if env.get("product_type") else "")),
            ("系统版本", val(env.get("os_version")) + ("（%s）" % env["os_build"] if env.get("os_build") else "")),
            ("包版本", val(env.get("app_version")) + ("（%s）" % env["app_build"] if env.get("app_build") else "")),
            ("连接方式", val(transport)),
            ("电池健康度（估算）", val(env.get("battery_health_pct"), "%s%%", no_batt) +
             ("，循环 %s 次" % batt["CycleCount"] if batt.get("CycleCount") is not None else "")),
            ("起始电量", val(batt.get("CurrentCapacity"), "%s%%", no_batt) +
             ("，正在充电" if batt.get("IsCharging") else "，未在充电" if "IsCharging" in batt else "")),
            ("起始电池温度", val(batt["Temperature"] / 100.0 if batt.get("Temperature") else None, "%.1f℃", no_batt)),
            ("亮度 / 室温 / 充电方式等（手工填写）", env.get("note") or "未填写（录制时用 --env \"全亮，室温 25，无线充底座\" 填）")]
    if env.get("video_plan"):
        rows.append(("自动压测方案", env["video_plan"]))
    lines = ["**测试环境**", "", "不同机型、起始电量、电池健康度、亮度下的结果差别很大，这几项不一样的两份报告不要直接比。", "",
             "| 项 | 值 |", "|---|---|"]
    lines += ["| %s | %s |" % r for r in rows]
    return lines + [""]


# --------------------------------------------------------------------------
# 录制
# --------------------------------------------------------------------------

def list_online_devices():
    """解析 `xctrace list devices` 的在线真机，返回 [(名称, 系统版本, UDID)]。"""
    out = run(["xcrun", "xctrace", "list", "devices"]).stdout
    devices, section = [], None
    for line in out.splitlines():
        if line.startswith("=="):
            section = line.strip("= ").strip()
            continue
        m = re.match(r"^(.*) \(([\d.]+)\) \(([0-9A-Fa-f-]{20,})\)$", line.strip())
        if section == "Devices" and m:
            devices.append((m.group(1), m.group(2), m.group(3)))
    return devices


def resolve_device(arg):
    """把 --device 参数解析成 (名称, UDID)。`mac` 表示录本机进程（自测用）。"""
    if arg == "mac":
        return ("本机", None)
    # 真机刚插上或刚解锁时，xctrace 偶尔会短暂把它列为离线（真机实测遇到过），所以重试几次再放弃。
    # 真实观察（未查明原因）：一段时间没访问手机后 xctrace 会把它列为离线，
    # 用 devicectl 访问一次后才恢复在线。所以每次重试前先用 devicectl 碰一下。
    devices = list_online_devices()
    for _ in range(12):
        if any(arg in (None, name, udid) for name, _, udid in devices):
            break
        if arg:
            run(["xcrun", "devicectl", "device", "info", "details", "--device", arg], timeout=60)
        else:
            run(["xcrun", "devicectl", "list", "devices"], timeout=60)
        time.sleep(3)
        devices = list_online_devices()
    if arg:
        for name, _, udid in devices:
            if arg == udid or arg == name:
                return (name, udid)
        raise SystemExit("找不到在线设备「%s」。在线设备：%s" % (arg, devices or "无"))
    if len(devices) == 1:
        return (devices[0][0], devices[0][2])
    if not devices:
        raise SystemExit("没有在线的真机。请连接手机、解锁并信任本机后重试（xcrun xctrace list devices 可查看）。")
    raise SystemExit("有多台在线设备，请用 --device 指定：\n" +
                     "\n".join("  %s  %s" % (n, u) for n, _, u in devices))


def device_pid(udid, process_name):
    """用 devicectl 查真机上进程的 pid；查不到返回 None。

    真机实测：`xctrace --attach <进程名>` 会报找不到进程，按 pid 附加才行。
    """
    out = run(["xcrun", "devicectl", "device", "info", "processes", "--device", udid], timeout=60).stdout
    for line in out.splitlines():
        parts = line.split(None, 1)
        if len(parts) == 2 and parts[0].isdigit() and parts[1].strip().endswith("/%s.app/%s" % (process_name, process_name)):
            return parts[0]
    return None


VIDEO_EXTENSIONS = {".mov", ".mp4", ".m4v"}


def list_video_files(video_dir):
    if not os.path.isdir(video_dir):
        raise SystemExit("压测视频文件夹不存在：%s" % video_dir)
    files = sorted(
        entry.name for entry in os.scandir(video_dir)
        if entry.is_file() and not entry.name.startswith(".")
        and os.path.splitext(entry.name)[1].lower() in VIDEO_EXTENSIONS
    )
    if not files:
        raise SystemExit("压测视频文件夹里没有可播放的视频（.mp4 / .mov / .m4v）：%s" % video_dir)
    return files


def prepare_video_player(video_dir):
    files = list_video_files(video_dir)
    source = os.path.join(SCRIPT_DIR, "loona_video_player.swift")
    if not os.path.isfile(source):
        raise SystemExit("找不到压测视频播放器源码：%s" % source)
    cache = os.path.join(SCRIPT_DIR, ".loona-dependencies", "bin")
    player = os.path.join(cache, "loona-video-player")
    if os.path.isfile(player) and os.path.getmtime(player) >= os.path.getmtime(source):
        return player, len(files)
    os.makedirs(cache, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache) as stage:
        compiled = os.path.join(stage, "loona-video-player")
        proc = run(["xcrun", "swiftc", "-O", source, "-o", compiled], timeout=120)
        if proc.returncode:
            raise SystemExit("无法准备压测视频播放器：\n%s" % proc.stderr.strip())
        os.replace(compiled, player)
    return player, len(files)


def start_caffeinate(flags, watch_pid=None):
    exe = shutil.which("caffeinate")
    if not exe:
        return None
    cmd = [exe] + list(flags)
    if watch_pid is not None:
        cmd += ["-w", str(watch_pid)]
    try:
        return subprocess.Popen(cmd, stdin=subprocess.DEVNULL,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except OSError:
        return None


def stop_process(proc, timeout=5):
    if proc is None or proc.poll() is not None:
        return
    try:
        proc.terminate()
    except OSError:
        return
    try:
        proc.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            proc.kill()
            proc.wait(timeout=5)
        except (OSError, subprocess.TimeoutExpired):
            pass


def cleanup_xctrace_caches():
    """清理 xctrace 录制和导出残留的系统临时大文件（8 小时压测可残留 40+ GB .ktrace 与 InstrumentsCLI 缓存）。

    仅在当前没有其它 xctrace / Instruments 进程运行时执行，避免误删正在进行的会话。
    """
    for name in ("xctrace", "Instruments"):
        if run(["pgrep", "-x", name]).returncode == 0:
            return
    tmp_dir = tempfile.gettempdir()
    try:
        for entry in os.scandir(tmp_dir):
            if entry.name.startswith("instruments") and entry.name.endswith(".ktrace"):
                try:
                    os.remove(entry.path)
                except OSError:
                    shutil.rmtree(entry.path, ignore_errors=True)
    except OSError:
        pass
    cache_root = run(["getconf", "DARWIN_USER_CACHE_DIR"]).stdout.strip()
    if cache_root:
        shutil.rmtree(os.path.join(cache_root, "com.apple.dt.InstrumentsCLI"), ignore_errors=True)


def fmt_duration_brief(minutes):
    if minutes is None:
        return "不限时"
    if minutes >= 60:
        return "%g 分钟（%.1f 小时）" % (minutes, minutes / 60.0)
    return "%g 分钟" % minutes


def start_video_playback(player, video_dir, video_seconds, recorder, log_path, out_dir, stop):
    deadline = time.monotonic() + 60
    buf = ""
    with open(log_path, encoding="utf-8", errors="replace") as log:
        while recorder.poll() is None and time.monotonic() < deadline:
            chunk = log.read()
            if chunk:
                buf += chunk
                if "Starting recording" in buf:
                    break
            if stop.wait(0.1):
                return None, None, None
        else:
            print("未确认 Instruments 开始录制，未自动播放压测视频。", flush=True)
            return None, None, None
    if stop.is_set() or recorder.poll() is not None:
        return None, None, None
    video_log = os.path.join(out_dir, "video-playback.log")
    cmd = [player, video_dir]
    if video_seconds is not None and video_seconds > 0:
        cmd += ["--duration", "%.3f" % video_seconds]
    else:
        cmd += ["--loop"]
    try:
        with open(video_log, "w", encoding="utf-8") as log:
            playback = subprocess.Popen(cmd, stdin=subprocess.DEVNULL,
                                        stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    except OSError as exc:
        print("无法启动压测视频播放器：%s" % exc, flush=True)
        return None, None, None
    display_awake = start_caffeinate(["-d"], watch_pid=playback.pid)
    print("已启动最大窗口循环播放压测视频，播放记录：%s" % video_log, flush=True)
    return playback, display_awake, video_log


def cmd_record(args):
    device_name, udid = resolve_device(args.device)
    attach_target = args.process
    if udid:
        attach_target = device_pid(udid, args.process)
        if not attach_target:
            raise SystemExit("手机上没有找到正在运行的 %s。请先打开 App 并保持在前台（中国版用 --process LoonaDMChina）。"
                             % args.process)

    video_dir = args.video_dir
    video_minutes = args.video_minutes
    standby_minutes = args.standby_minutes
    total_minutes = args.minutes

    if video_minutes is not None and video_minutes < 0:
        raise SystemExit("--video-minutes 不能小于 0。")
    if standby_minutes is not None and standby_minutes < 0:
        raise SystemExit("--standby-minutes 不能小于 0。")
    if total_minutes is not None and total_minutes <= 0:
        raise SystemExit("--minutes 必须大于 0。")

    if video_dir:
        if total_minutes is None and (video_minutes is not None or standby_minutes is not None):
            total_minutes = (video_minutes or 0.0) + (standby_minutes or 0.0)
        if video_minutes is None and total_minutes is not None:
            video_minutes = max(0.0, total_minutes - (standby_minutes or 0.0))
        if standby_minutes is None and total_minutes is not None and video_minutes is not None:
            standby_minutes = max(0.0, total_minutes - video_minutes)
        if total_minutes is not None and video_minutes is not None and video_minutes > total_minutes:
            total_minutes = video_minutes + (standby_minutes or 0.0)
        if total_minutes is not None and total_minutes <= 0:
            raise SystemExit("视频压测与待机的总时长必须大于 0。")
    elif total_minutes is None and standby_minutes is not None:
        total_minutes = standby_minutes

    want_video = bool(video_dir) and (video_minutes is None or video_minutes > 0)
    player, video_count = prepare_video_player(video_dir) if want_video else (None, 0)

    out_dir = args.out or os.path.join(DEFAULT_OUT_ROOT, "perf_" + datetime.now().strftime("%Y%m%d_%H%M%S"))
    os.makedirs(out_dir, exist_ok=True)
    trace_path = os.path.join(out_dir, "session.trace")

    cmd = ["xcrun", "xctrace", "record", "--template", args.template, "--attach", attach_target,
           "--output", trace_path, "--no-prompt"]
    if udid:
        cmd[3:3] = ["--device", udid]
    if total_minutes:
        cmd += ["--time-limit", "%ds" % int(round(total_minutes * 60))]

    video_plan = None
    if want_video:
        parts = ["循环播放压测视频 %s（共 %d 个视频，最大窗口）" % (fmt_duration_brief(video_minutes), video_count)]
        if standby_minutes and standby_minutes > 0:
            parts.append("待机 %s" % fmt_duration_brief(standby_minutes))
        video_plan = " + ".join(parts)

    use_power = bool(udid) and PowerPoller.available()
    print("设备：%s    进程：%s    输出：%s" % (device_name, args.process, out_dir))
    if video_plan:
        print("压测方案：%s" % video_plan)
    if udid and not use_power:
        print("提示：未安装 idevicediagnostics，本次不采整机功率、电池温度和电量（brew install libimobiledevice 后可用）。")

    # 防止长时间压测（如 6 小时视频 + 2 小时待机）期间 Mac 进入系统休眠导致录制中断。
    system_awake = start_caffeinate(["-i", "-m", "-s"], watch_pid=os.getpid())

    # xctrace 放进独立会话：终端的 Ctrl-C 只到本脚本，由本脚本给它发一次 SIGINT，
    # 避免它收到重复信号而来不及保存 trace。
    log_path = os.path.join(out_dir, "xctrace.log")
    log_file = open(log_path, "w", encoding="utf-8")
    proc = subprocess.Popen(cmd, stdout=log_file, stderr=subprocess.STDOUT, start_new_session=True)
    poller = PowerPoller(udid) if use_power else None
    if poller:
        poller.start()

    markers, stop = [], threading.Event()

    def read_notes():
        # 终端输入：q 结束；其它文字记为时间线标记。标准输入关闭时线程自然退出，不影响录制。
        for line in sys.stdin:
            text = line.strip()
            if text.lower() == "q":
                stop.set()
                return
            if text:
                markers.append({"ts": time.time(), "text": text})
                print("  已标记：%s" % text)

    threading.Thread(target=read_notes, daemon=True).start()
    print("\n采集中，请随意使用手机上的 App。")
    print("  · 随时输入一句话再回车，可在时间线上做标记（可选）")
    print("  · 输入 q 回车，或按 Ctrl-C，结束采集并生成报告"
          + ("；到 %s会自动结束" % fmt_duration_brief(total_minutes) if total_minutes else "") + "\n")
    started = time.time()
    environment = None
    playback = None
    display_awake = None
    video_log = None
    video_deadline = None
    try:
        if player:
            video_seconds = (video_minutes * 60.0) if (video_minutes is not None and video_minutes > 0) else None
            playback, display_awake, video_log = start_video_playback(
                player, video_dir, video_seconds, proc, log_path, out_dir, stop)
            if playback is not None:
                video_started_wall = time.time()
                if video_seconds is not None:
                    video_deadline = time.monotonic() + video_seconds
                    standby_at = datetime.fromtimestamp(video_started_wall + video_seconds).strftime("%H:%M:%S")
                    if standby_minutes and standby_minutes > 0:
                        end_at = datetime.fromtimestamp(video_started_wall + video_seconds + standby_minutes * 60.0).strftime("%H:%M:%S")
                        print("  · 预计 %s 结束视频压测并进入待机（%s），预计 %s 结束全部采集"
                              % (standby_at, fmt_duration_brief(standby_minutes), end_at), flush=True)
                    else:
                        print("  · 预计 %s 结束视频压测" % standby_at, flush=True)
                markers.append({
                    "ts": video_started_wall,
                    "text": "开始视频压测（循环播放 %s，共 %d 个视频）" % (fmt_duration_brief(video_minutes), video_count),
                })
        # 环境信息趁录制刚开始时采（起始电量、起始温度要的是开始时的值）；放视频启动后以免挡住开场。
        if udid:
            environment = collect_environment(udid, args.process, args.env)
            if video_plan:
                environment["video_plan"] = video_plan
        while proc.poll() is None and not stop.is_set():
            if playback is not None:
                code = playback.poll()
                if code is not None:
                    stop_process(display_awake)
                    display_awake = None
                    playback = None
                    if code == 0:
                        standby_note = "视频压测结束，进入待机阶段" + (
                            "（%s）" % fmt_duration_brief(standby_minutes) if standby_minutes and standby_minutes > 0 else "")
                        markers.append({"ts": time.time(), "text": standby_note})
                        print("\n✓ %s" % standby_note, flush=True)
                    else:
                        markers.append({"ts": time.time(), "text": "压测视频播放器提前退出（退出码 %d）" % code})
                        print("\n⚠️ 压测视频播放器提前退出（退出码 %d），请查看 video-playback.log；采集继续进行。" % code, flush=True)
                elif video_deadline is not None and time.monotonic() >= video_deadline + 5.0:
                    stop_process(playback, timeout=5)
                    stop_process(display_awake)
                    display_awake = None
                    playback = None
                    standby_note = "视频压测到时停止，进入待机阶段" + (
                        "（%s）" % fmt_duration_brief(standby_minutes) if standby_minutes and standby_minutes > 0 else "")
                    markers.append({"ts": time.time(), "text": standby_note})
                    print("\n✓ %s" % standby_note, flush=True)
            time.sleep(0.5)
    except KeyboardInterrupt:
        pass
    finally:
        stop_process(playback, timeout=5)
        stop_process(display_awake)
        if proc.poll() is None:
            print("正在结束录制并保存 trace（录得越久越慢，请稍候）……")
            proc.send_signal(signal.SIGINT)
        try:
            proc.wait(timeout=3600)
        except subprocess.TimeoutExpired:
            proc.kill()
        log_file.close()
        if poller:
            poller.stop()
        cleanup_xctrace_caches()
        stop_process(system_awake)

    if not os.path.exists(trace_path):
        with open(log_path, "r", encoding="utf-8", errors="ignore") as f:
            tail = [line for line in f.read().splitlines() if line.strip()][-3:]
        print("录制失败，没有生成 trace。xctrace 输出：\n  " + "\n  ".join(tail or ["(空)"]))
        print("常见原因：App 没在前台运行、手机锁屏或未信任本机、进程名不对（--process）。")
        return 1

    app_log = None
    if udid:
        print("正在从手机拉取 App 日志（用于自动标出当时在做什么）……")
        try:
            app_log = pull_app_logs(udid, args.process, out_dir, started)
        except Exception as exc:  # 拉日志失败不影响 CPU 报告
            app_log = {"error": str(exc)}
        if app_log.get("error"):
            print("  未能拉到 App 日志：%s" % app_log["error"])

    meta = {"device": device_name, "udid": udid, "process": args.process, "template": args.template,
            "created_at": datetime.now().isoformat(timespec="seconds"),
            "trace": "session.trace", "wall_started": started, "wall_seconds": time.time() - started,
            "markers": markers, "power_rows": poller.rows if poller else [],
            "power_error": poller.error if poller else None, "app_log": app_log,
            "environment": environment,
            "video_stress": {
                "video_dir": video_dir,
                "video_minutes": video_minutes,
                "standby_minutes": standby_minutes,
                "total_minutes": total_minutes,
                "video_count": video_count,
                "video_log": os.path.basename(video_log) if video_log else None,
            } if want_video else None}
    with open(os.path.join(out_dir, "session.json"), "w", encoding="utf-8") as f:
        json.dump(meta, f, ensure_ascii=False, indent=2)
    print("开始分析 ……")
    return run_analysis(out_dir, args)


# --------------------------------------------------------------------------
# App 日志自动打点：录完把手机上的 App 日志拉下来，按规则挑出「当时在做什么」
# --------------------------------------------------------------------------

BUNDLE_IDS = {"RubyAR": "com.keyirobot.loona-dm", "LoonaDMChina": "com.keyirobot.loona-dm-cn"}
APP_LOG_DIR = "tmp/Log"

# (日志正则, 标签)。标签里的 \\1 会换成正则的第一个分组。规则按重要程度从前到后排，
# 一个时间窗里事件太多时优先显示靠前的。日志文案变了就改这里。
APP_EVENT_RULES = (
    (r"Triggering SPEECH_START", "用户开始说话"),
    (r"Triggering SPEECH_END", "用户说完"),
    (r"\[MgrASR\] start", "语音识别启动"),
    (r"\[ASRPresentation\] source=written_final", "识别出整句"),
    (r"【UI】thinking", "思考中（等云端回复）"),
    (r"【决策验收】【新决策对话态】status=WS 音频播放中", "机器人说话"),
    (r"native\.onTap mode=poke", "戳眼睛"),
    (r"native\.onTap mode=idle", "点眼睛"),
    (r"点击眼睛外区域", "点眼睛外区域"),
    (r"界面:(\w+) - onAppear", "进入页面 \\1"),
    (r"【(Rb\w+Page)】- onAppear", "进入页面 \\1"),
    (r"【任务链编排】switch to chain: (\w+)", "任务链 \\1"),
    (r"【注意力目标】出现 target=(\w+)", "目标出现(\\1)"),
    (r"【注意力目标】消失", "目标消失"),
    (r"【播放器管理】start\(.*? name:(\S+)", "播放素材 \\1"),
    (r"【Api】接口请求", "接口请求"),
)
APP_EVENT_COMPILED = tuple((re.compile(pattern), text) for pattern, text in APP_EVENT_RULES)
APP_LOG_LINE = re.compile(r"^(\d{4}/\d\d/\d\d \d\d:\d\d:\d\d\.\d{3}) (.*)")


def log_line_epoch(text):
    """日志行首时间按本机时区换成 epoch（与手机时区的差值另由 clock_offset 修正）。"""
    return datetime.strptime(text, "%Y/%m/%d %H:%M:%S.%f").timestamp()


def pull_app_logs(udid, process_name, out_dir, started):
    """把覆盖本次录制的 App 日志从手机拷到 out_dir/applog，返回写进 session.json 的信息；失败返回带 error 的字典。

    日志时间戳的时区与电脑可能不同（真机实测差整 1 小时），用「最新一行 ≈ 现在」估出差值，取整到 15 分钟。
    """
    bundle = BUNDLE_IDS.get(process_name)
    if not bundle:
        return {"error": "不知道 %s 的包名，无法拉日志" % process_name}
    base = ["xcrun", "devicectl", "device"]
    scope = ["--device", udid, "--domain-type", "appDataContainer", "--domain-identifier", bundle]
    listing = run(base + ["info", "files"] + scope + ["--subdirectory", APP_LOG_DIR], timeout=120).stdout
    names = sorted(set(re.findall(r"\blog_[\d.]+\.log\b", listing)))
    if not names:
        return {"error": "手机上没有找到 App 日志（%s）" % APP_LOG_DIR}
    # 文件名就是该次启动的时间，按名字排序即时间顺序；取最后两个，覆盖录制中途重启的情况。
    log_dir = os.path.join(out_dir, "applog")
    os.makedirs(log_dir, exist_ok=True)
    pulled_at, files = time.time(), []
    failure = ""
    for name in names[-2:]:
        dest = os.path.join(log_dir, name)
        # 真机实测：拷贝偶尔拷回 0 字节的空文件（录制刚结束时遇到过连续 3 次都是空的，几十秒后手动再拷就正常），
        # 所以检查大小，失败后把空文件删掉、隔越来越久再试。
        for wait in (2, 5, 10, 20, 0):
            proc = run(base + ["copy", "from"] + scope + ["--source", "%s/%s" % (APP_LOG_DIR, name),
                                                          "--destination", dest], timeout=600)
            if os.path.exists(dest) and os.path.getsize(dest) > 0:
                files.append(os.path.join("applog", name))
                break
            if os.path.exists(dest):
                os.remove(dest)
            # 记下 devicectl 自己报的原因，下次失败时能知道是连接问题还是文件问题。
            detail = [l.strip() for l in (proc.stderr + "\n" + proc.stdout).splitlines() if l.strip()]
            failure = "%s：%s" % (name, shorten(detail[-1], 160) if detail else "devicectl 没有输出，拷回的是空文件")
            time.sleep(wait)
    # 时钟差要用最新那个文件的最后一行来估，它没拷下来就不能用。
    if not files or os.path.basename(files[-1]) != names[-1]:
        return {"error": "App 日志拷贝失败（%s）。可稍后执行 analyze <目录> --pull-logs 补拉" % (failure or names[-1])}
    last = None
    with open(os.path.join(out_dir, files[-1]), "r", encoding="utf-8", errors="ignore") as f:
        for line in f:
            m = APP_LOG_LINE.match(line)
            if m:
                last = m.group(1)
    if not last:
        return {"error": "App 日志里没有带时间的行"}
    offset = round((pulled_at - log_line_epoch(last)) / 900.0) * 900
    return {"files": files, "clock_offset_s": offset, "last_line": last}


def load_app_events(out_dir, info):
    """按规则从 App 日志里挑事件，返回 [(epoch, 规则序号, 标签)]。"""
    events = []
    offset = info.get("clock_offset_s", 0)
    for rel in info.get("files") or []:
        path = os.path.join(out_dir, rel)
        if not os.path.exists(path):
            continue
        with open(path, "r", encoding="utf-8", errors="ignore") as f:
            for line in f:
                m = APP_LOG_LINE.match(line)
                if not m:
                    continue
                for order, (pattern, text) in enumerate(APP_EVENT_COMPILED):
                    hit = pattern.search(m.group(2))
                    if hit:
                        events.append((log_line_epoch(m.group(1)) + offset, order, hit.expand(text)))
                        break
    return events


def describe_events(counter, limit=8):
    """把一个时间窗里的事件计数写成一句话：按规则顺序排，同名合并成 ×N。"""
    items = sorted(counter.items(), key=lambda kv: kv[0])[:limit]
    text = "；".join("%s%s" % (name, "×%d" % n if n > 1 else "") for (_, name), n in items)
    return text + (" 等" if len(counter) > limit else "")


# --------------------------------------------------------------------------
# 报告
# --------------------------------------------------------------------------

def top(d, n):
    """按值从高到低排序；n <= 0 表示不截断，全部返回。"""
    ordered = sorted(d.items(), key=lambda kv: kv[1], reverse=True)
    return ordered if n <= 0 else ordered[:n]


def shorten(text, limit=90):
    """C++ 模板函数名可以长到几百字符，表格里截断显示。"""
    return text if len(text) <= limit else text[:limit - 1] + "…"


def fmt_pct(part, total):
    return "%.1f%%" % (100.0 * part / total) if total else "-"


def label(key):
    name, binary = key
    return "`%s`%s" % (name.replace("|", "\\|"), ("  (%s)" % binary) if binary else "")


def clock(seconds):
    return "%02d:%02d" % (int(seconds) // 60, int(seconds) % 60)


def thermal_at(intervals, second):
    for start, duration, state in intervals:
        if start <= second < start + duration:
            return state
    return intervals[-1][2] if intervals else "-"


def thermal_text(intervals):
    if not intervals:
        return "-"
    return " → ".join("%s %.0fs" % (state, duration) for _, duration, state in intervals)


def ranking_table(lines, title, items, total, with_index=True):
    lines += ["", "**%s**" % title, ""]
    # 占比四舍五入后显示为 0.0% 的行不列出（长尾有上万行，没有阅读价值），只在表后说明省略了多少。
    shown = [(k, w) for k, w in items if not total or round(100.0 * w / total, 1) > 0]
    hidden = len(items) - len(shown)
    hidden_ms = sum(w for _, w in items) / 1e6 - sum(w for _, w in shown) / 1e6
    items = shown
    if with_index:
        # 数值列放在函数名前面：函数名很长，数值排在后面会被挤到屏幕外。
        lines += ["| # | CPU 时间 | 占比 | 函数 |", "|---|---|---|---|"]
        lines += ["| %d | %.0f ms | %s | %s |" % (i, w / 1e6, fmt_pct(w, total), label(k))
                  for i, (k, w) in enumerate(items, 1)]
    else:
        lines += ["| CPU 时间 | 占比 | 名称 |", "|---|---|---|"]
        lines += ["| %.0f ms | %s | %s |" % (w / 1e6, fmt_pct(w, total), str(k).replace("|", "\\|")) for k, w in items]
    if hidden:
        lines += ["", "另有 %d 项占比不足 0.05%%（显示为 0.0%%），合计 %.0f ms（%s），未列出。"
                  % (hidden, hidden_ms, fmt_pct(hidden_ms * 1e6, total))]


def write_report(out_dir, meta, agg, top_n, modules=None, collector=None):
    window_s, total, duration = agg["window_s"], agg["total_ns"], agg["duration_s"]
    start_epoch = agg.get("start_epoch")

    # 把功率读数、标记换算到采样时间轴（秒），再分到各时间窗。
    def offset(ts):
        return (ts - start_epoch) if start_epoch else None

    power_by_win, temps, caps = defaultdict(list), [], []
    for row in meta.get("power_rows") or []:
        off = offset(row.get("ts", 0))
        if off is None or off < 0:
            continue
        if "SystemLoad" in row:
            power_by_win[int(off // window_s)].append(row["SystemLoad"])
        if "Temperature" in row:
            temps.append(row["Temperature"] / 100.0)
        if "CurrentCapacity" in row:
            caps.append(row["CurrentCapacity"])
    markers_by_win = defaultdict(list)
    for m in meta.get("markers") or []:
        off = offset(m["ts"])
        if off is not None and off >= 0:
            markers_by_win[int(off // window_s)].append(m["text"])

    # App 日志里的事件按时间窗计数，键为 (规则序号, 标签)，规则序号用于排序。
    events_by_win = defaultdict(lambda: defaultdict(int))
    app_log = meta.get("app_log") or {}
    for epoch, order, text in (load_app_events(out_dir, app_log) if app_log.get("files") else []):
        off = offset(epoch)
        if off is not None and 0 <= off <= duration + window_s:
            events_by_win[int(off // window_s)][(order, text)] += 1
    has_events = bool(events_by_win)

    def events_of(selected):
        merged = defaultdict(int)
        for r in selected:
            for key, n in events_by_win.get(r["index"], {}).items():
                merged[key] += n
        return merged

    # 各子系统影响分按时间窗取时间加权平均；时间窗内没有读数的记为 None。
    subsystem = agg.get("subsystem") or {}
    impact_by_win = {key: defaultdict(lambda: [0.0, 0.0]) for key in subsystem}
    for key, samples in subsystem.items():
        for start, dur, value in samples:
            slot = impact_by_win[key][int(start // window_s)]
            slot[0] += value * dur
            slot[1] += dur

    def impact_at(key, index):
        slot = impact_by_win.get(key, {}).get(index)
        return slot[0] / slot[1] if slot and slot[1] > 0 else None

    def impact_stats(key):
        samples = subsystem.get(key) or []
        covered = sum(d for _, d, _ in samples)
        if covered <= 0:
            return None
        return sum(v * d for _, d, v in samples) / covered, max(v for _, _, v in samples)

    has_gpu = bool(subsystem.get("gpu"))
    rows = []
    for index in sorted(agg["windows"]):
        win = agg["windows"][index]
        loads = power_by_win.get(index)
        rows.append({
            "gpu": impact_at("gpu", index),
            "index": index, "start": index * window_s,
            "cpu": 100.0 * win["total"] / 1e9 / window_s,
            # 有模块专项数据时，时间线上的「最耗 CPU 的模块」用同一套归类，和汇总表、专项报告对得上。
            "module": (top({n: g["windows"].get(index, 0) for n, g in collector.groups.items()}, 1)
                       if collector is not None else top(win["by_module"], 1)),
            "func": top(win["attributed"], 1),
            "mw": statistics.median(loads) if loads else None, "win": win,
        })
    # 首尾窗口通常不满一个窗宽，CPU 占用会偏低，不参与高峰 / 平稳的挑选。
    full = rows[1:-1] if len(rows) > 4 else rows
    cpu_avg = 100.0 * total / 1e9 / duration if duration else 0.0
    has_power = any(r["mw"] is not None for r in rows)
    all_loads = [v for vals in power_by_win.values() for v in vals]

    lines = ["# 性能采集报告（自由使用）", "",
             "- 设备：%s    进程：%s    生成时间：%s" % (
                 meta.get("device", "?"), meta.get("process", "?"), datetime.now().strftime("%Y-%m-%d %H:%M:%S")),
             "- 打包时的代码版本：%s" % (meta.get("build_commit") or
                                    "未知（没有用对照表 %s，无法确定被测的包对应哪一版代码）" % TYPE_INDEX_FILE),
             "- CPU 口径：CPU 采样（time-profile 表）；「CPU 占用」= 采样到的 CPU 时间 ÷ 时长，100% 表示占满 1 个核。",
             "- 「归属函数」= 调用栈上离叶子最近的应用侧函数，系统库耗时归到调用它的我们自己的函数上。", "",
             "## 一、总览", ""] + environment_lines(meta.get("environment")) + [
             "**本次结果**", "", "| 项 | 值 |", "|---|---|",
             "| 采集时长 | %s（%.0f 秒） |" % (clock(duration), duration),
             "| 平均 CPU 占用 | %.1f%% |" % cpu_avg,
             "| 最高 CPU 占用（%d 秒窗口） | %s |" % (
                 window_s, "%.1f%%，出现在 %s" % max((r["cpu"], clock(r["start"])) for r in full) if full else "-"),
             "| 温度档位 | %s |" % thermal_text(agg["thermal"])]
    if has_power:
        lines += ["| 整机功率 | 中位 %.0f mW，平均 %.0f mW，最高 %.0f mW |" % (
            statistics.median(all_loads), statistics.mean(all_loads), max(all_loads))]
    if temps:
        lines += ["| 电池温度 | 开始 %.1f℃ → 结束 %.1f℃，最高 %.1f℃ |" % (temps[0], temps[-1], max(temps))]
    if caps:
        lines += ["| 电量 | %s%% → %s%% |" % (caps[0], caps[-1])]
    metrics = agg.get("process_metrics") or {}
    if metrics.get("Peak Physical Footprint"):
        lines += ["| 内存峰值 | %.0f MiB |" % max(metrics["Peak Physical Footprint"])]
    if metrics.get("Disk Logical Write/s"):
        lines += ["| 磁盘写入 | 平均 %.2f MiB/秒，最高 %.2f MiB/秒 |" % (
            statistics.mean(metrics["Disk Logical Write/s"]), max(metrics["Disk Logical Write/s"]))]
    lines.append("")

    # GPU 与耗电分项：影响分是系统给的相对值，只用来比大小和看占比。
    stats = [(name, impact_stats(key)) for key, _, name in SUBSYSTEMS]
    stats = [(name, st) for name, st in stats if st]
    if stats:
        total_impact = sum(st[0] for _, st in stats)
        lines += ["**GPU 与耗电分项（Power Profiler）**", "",
                  "系统给出的「耗电影响分」是相对值，不是瓦数，只能比较各分项谁大、占多少。"
                  "相机、神经网络芯片不在这四项里，它们的耗电只体现在整机功率中。", "",
                  "| 分项 | 平均影响分 | 最高影响分 | 占四项合计 |", "|---|---|---|---|"]
        lines += ["| %s | %.2f | %.2f | %s |" % (name, st[0], st[1], fmt_pct(st[0], total_impact))
                  for name, st in sorted(stats, key=lambda x: -x[1][0])]
        lines.append("")
    else:
        lines += ["> 本次没有 GPU 与耗电分项数据（需用 Power Profiler 模板录制，新版脚本默认就是）。", ""]
    if not has_power:
        lines += ["> 本次未采集整机功率（需要 idevicediagnostics）。「最耗电」暂以 CPU 占用近似，"
                  "相机、屏幕、神经网络芯片的耗电不在 CPU 数据里。", ""]
    if meta.get("type_index_source"):
        lines += ["> 模块归属依据：%s。" % meta["type_index_source"], ""]
    else:
        lines += ["> ⚠️ 本机没有源码，也没有找到对照表 %s，模块排行不可用（我们自己的函数大多会落在"
                  "「App 未归类」）。函数排行不受影响。请向打包的同事要这份文件，放在脚本同一目录后用 analyze 重新分析。"
                  % TYPE_INDEX_FILE, ""]
    if agg["unsymbolicated_ratio"] > 0.3:
        lines += ["> ⚠️ 较多函数名未解析成符号（只有地址）。请确认测试包带 dSYM。", ""]

    # 二、整体排行。模块不截断，全部按占用从高到低列出。
    lines += ["## 二、整段使用的排行"]
    # 各表默认全部列出（top_n <= 0）；传 --top N 时只列前 N 行。
    scope = "全部" if top_n <= 0 else "前 %d" % top_n
    if modules is not None:
        lines += module_summary_lines(modules, total, duration, collector)
    else:
        ranking_table(lines, "模块排行（全部，按 CPU 占用从高到低）", top(agg["by_module"], 0),
                      total, with_index=False)
    # 把「系统 / 无应用栈」拆开：按栈里的系统库归类，并列出每类里最大的几个代表函数。
    system_total = sum(agg.get("system_by_category", {}).values())
    if system_total:
        lines += ["", "**「系统：」开头的各行是什么（合计占 %s）**" % fmt_pct(system_total, total), "",
                  "这些是 App 进程自己的 CPU，但采样时栈上没有我们写的函数（系统后台线程替我们干活），"
                  "所以归不到具体模块，按栈里出现的系统库分了类。代表函数是系统函数，用来判断是哪类工作引起的。", "",
                  "| 类别 | CPU 时间 | 占整体 | 占本部分 | 最大的几个代表函数 |", "|---|---|---|---|---|"]
        for category, weight in top(agg["system_by_category"], 0):
            detail = top({k[1]: w for k, w in agg["system_detail"].items() if k[0] == category}, 3)
            lines.append("| %s | %.0f ms | %s | %s | %s |" % (
                category, weight / 1e6, fmt_pct(weight, total), fmt_pct(weight, system_total),
                "<br>".join("`%s` %s" % (shorten(name).replace("|", "\\|"), fmt_pct(w, weight))
                                     for name, w in detail)))
        lines.append("")
    if modules is not None and top_n > 0:
        lines += ["下面三张函数表是整个 App 的前 %d 名；每个模块自己的完整函数表在它的专项报告里。" % top_n]
    ranking_table(lines, "归属函数排行（%s，最该看的一张表）" % scope, top(agg["attributed"], top_n), total)
    ranking_table(lines, "含子调用耗时排行（%s，应用侧函数，越靠上越接近入口）" % scope,
                  top(agg["inclusive"], top_n), total)
    ranking_table(lines, "叶子函数自身耗时排行（%s，含系统库，看真正在烧 CPU 的指令在哪）" % scope,
                  top(agg["self_by_func"], top_n), total)
    ranking_table(lines, "叶子所在库排行（全部）", top(agg["by_leaf_lib"], 0), total, with_index=False)
    ranking_table(lines, "线程排行（全部）", top(agg["by_thread"], 0), total, with_index=False)
    lines.append("")

    # 三、高峰时段：高峰比平稳多出来的函数
    def rate(selected):
        acc = defaultdict(float)
        for r in selected:
            for key, weight in r["win"]["attributed"].items():
                acc[key] += weight / 1e6 / window_s / len(selected)
        return acc

    def peak_section(title, key, unit):
        def num(value):  # 影响分是零点几的小数，其余口径取整即可
            return "%.2f" % value if key == "gpu" else "%.0f" % value

        usable = [r for r in full if r[key] is not None]
        if len(usable) < 4:
            return
        ordered = sorted(usable, key=lambda r: r[key], reverse=True)
        peaks = ordered[:max(1, len(ordered) // 10)]
        calm = ordered[-max(1, len(ordered) * 3 // 10):]
        peak_rate, calm_rate = rate(peaks), rate(calm)
        deltas = {k: v - calm_rate.get(k, 0.0) for k, v in peak_rate.items()}
        lines.extend(["### %s" % title, "",
                      "- 高峰时段（最高的 10%%）：%s" % "、".join(
                          "%s (%s%s)" % (clock(r["start"]), num(r[key]), unit) for r in sorted(peaks, key=lambda r: r["start"])),
                      "- 对照的平稳时段（最低的 30%%）平均：%s%s" % (num(statistics.mean(r[key] for r in calm)), unit)])
        if has_events:
            lines.extend(["- 高峰时 App 在做什么（来自 App 日志）：%s" % (describe_events(events_of(peaks), 12) or "日志里没有匹配到事件"),
                          "- 平稳时 App 在做什么：%s" % (describe_events(events_of(calm), 12) or "日志里没有匹配到事件")])
        lines.extend(["", "| # | 多花的 CPU (ms/秒) | 高峰时多出来的函数 |", "|---|---|---|"])
        lines.extend("| %d | %+.1f | %s |" % (i, d, label(k))
                     for i, (k, d) in enumerate(top(deltas, top_n), 1) if d > 0)
        lines.append("")

    lines += ["## 三、高峰时段分析", "", "把时间线切成 %d 秒一个窗口，对比最高的窗口和最平稳的窗口，"
              "找出高峰时被拉起来的函数。" % window_s, ""]
    peak_section("CPU 高峰", "cpu", "%")
    if has_power:
        peak_section("整机功率高峰（最耗电的时段）", "mw", " mW")
    if has_gpu:
        lines += ["下面这张表列的是 GPU 高峰时 CPU 侧同时变忙的函数，用来找是谁在驱动渲染；"
                  "GPU 内部花在哪个渲染通道上，这里看不出来。", ""]
        peak_section("GPU 高峰", "gpu", " 分")

    # 按活动对照：某个活动出现过的时间窗，平均 CPU / 功率 / GPU 是多少。只是同时出现，不等于由它引起。
    if has_events:
        windows_of = defaultdict(list)
        for r in full:
            for (_, name) in events_by_win.get(r["index"], {}):
                if not name.startswith("播放素材"):  # 素材名太多太碎，只在时间线里显示
                    windows_of[name].append(r)

        def avg(selected, key):
            values = [r[key] for r in selected if r[key] is not None]
            return statistics.mean(values) if values else None

        quiet = [r for r in full if not events_by_win.get(r["index"])]
        table = [("（没有匹配到任何事件的时段）", quiet)] if quiet else []
        table += sorted(windows_of.items(), key=lambda kv: -(avg(kv[1], "mw" if has_power else "cpu") or 0))
        lines += ["### 按活动对照", "",
                  "某个活动出现过的时间窗（%d 秒一窗）里，平均 CPU、整机功率、GPU 是多少。"
                  "同一个窗口里常常有多个活动，这张表只说明「同时出现」，不能直接当成是它引起的。" % window_s, "",
                  "| 活动 | 出现的窗口数 | 平均 CPU | 平均整机功率 | 平均 GPU 影响分 |", "|---|---|---|---|---|"]
        for name, selected in table:
            mw, gpu = avg(selected, "mw"), avg(selected, "gpu")
            lines.append("| %s | %d | %.0f%% | %s | %s |" % (
                name, len(selected), avg(selected, "cpu") or 0,
                "%.0f mW" % mw if mw is not None else "-", "%.2f" % gpu if gpu is not None else "-"))
        lines.append("")
    elif app_log.get("error"):
        lines += ["> 没有 App 日志打点：%s。" % app_log["error"], ""]

    # 四、时间线
    lines += ["## 四、时间线", ""]
    header, sep = "| 时间 | CPU 占用 | 最耗 CPU 的模块 | 最耗 CPU 的函数 | 温度档位 |", "|---|---|---|---|---|"
    if has_power:
        header, sep = header + " 整机功率 |", sep + "---|"
    if has_gpu:
        header, sep = header + " GPU 影响分 |", sep + "---|"
    if has_events:
        header, sep = header + " 当时在做什么（App 日志） |", sep + "---|"
    header, sep = header + " 标记 |", sep + "---|"
    lines += [header, sep]
    for r in rows:
        line = "| %s | %.0f%% | %s | %s | %s |" % (
            clock(r["start"]), r["cpu"], r["module"][0][0] if r["module"] else "-",
            label(r["func"][0][0]) if r["func"] else "-", thermal_at(agg["thermal"], r["start"]))
        if has_power:
            line += " %s |" % ("%.0f mW" % r["mw"] if r["mw"] is not None else "-")
        if has_gpu:
            line += " %s |" % ("%.2f" % r["gpu"] if r["gpu"] is not None else "-")
        if has_events:
            line += " %s |" % describe_events(events_by_win.get(r["index"], {}))
        line += " %s |" % "；".join(markers_by_win.get(r["index"], []))
        lines.append(line)
    lines.append("")

    path = os.path.join(out_dir, "report.md")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return path, rows, cpu_avg


# --------------------------------------------------------------------------
# 模块专项报告：每个模块单独一份，给出函数、调用栈、线程和时间线；主报告只放汇总
# --------------------------------------------------------------------------

# 细分配置：默认把感知下面的几个子模块和注意力单独拆出来，其余代码自动按模块目录各成一组。
# 每组可用两种方式圈定范围，两者都可省略其一：
#   types —— 类型名，优先级最高，用来把同一目录下的某个类型单独拎出来（如 FaceEncoder）；
#   dirs  —— 源码目录前缀，命中多个时取最长的那个。
DEFAULT_GROUPS_CONFIG = {
    "groups": [
        {"name": "人脸检测", "dirs": ["Capabilities/Perception/Detection/Face"], "types": ["FaceDetector"]},
        {"name": "人体检测", "dirs": ["Capabilities/Perception/Detection/Body"], "types": ["BodyDetector"]},
        {"name": "手部检测", "dirs": ["Capabilities/Perception/Detection/Hand"], "types": ["VisionHandSource"]},
        {"name": "人脸特征编码", "types": ["FaceEncoder"]},
        {"name": "身份识别与比对", "dirs": ["Capabilities/Perception/Recognition", "Capabilities/Perception/Identity"],
         "types": ["FaceRecognizer"]},
        {"name": "人员融合", "dirs": ["Capabilities/Perception/Fusion"], "types": ["PersonBinding"]},
        {"name": "注意力", "dirs": ["Capabilities/AttentionKit"], "types": ["RbInteractionIntentFusion"]},
    ],
}
STACK_DEPTH = 4             # 调用栈汇总时，上游 / 下游各保留几层
STACKS_KEPT = 50            # 完整结果里每个函数最多保留多少条不同的上游 / 下游栈
THREADS_SHOWN = 10          # 报告里每个模块最多列多少个线程
HOT_FUNCTIONS = 5           # 每个模块展开调用栈的热点函数个数
TIMELINE_FUNCTIONS = 30     # 函数时间线文件里每个模块保留落点最高的多少个函数（长录制时控制文件大小）
MODULE_REPORT_DIR = "modules"
# 线程描述形如「名字 (0x线程号) (进程名, pid: N)」，去掉末尾的进程部分，保留线程号。
# 没起名的线程名字就是进程名，只有线程号能把它们区分开。
THREAD_PROCESS_SUFFIX = re.compile(r"\s*\([^()]*pid: \d+\)\s*$")
# 按线程入口函数判断线程类型：线程池里的线程会轮流执行不同模块的任务，不属于某一个模块。
THREAD_KINDS = {"start_wqthread": "系统线程池", "thread_start": "专用线程", "start": "主线程"}


def load_groups_config(path=None):
    if not path:
        return DEFAULT_GROUPS_CONFIG
    with open(path, "r", encoding="utf-8") as f:
        config = json.load(f)
    if not isinstance(config.get("groups"), list):
        raise SystemExit("分组配置里没有 groups：%s" % path)
    return config


class ModuleCollector:
    """在聚合采样的同一遍里，把每条采样分到一个模块，并收集该模块的函数、调用栈、线程和时间线。

    一条采样归给「栈上离叶子最近的、主程序里能认出类型的那个函数」（下称落点）所在的模块：
      - 该函数往下调用的系统库、内嵌三方库（Vision / CoreML / onnxruntime / 图像转换）都算在它头上；
      - 人脸编码被身份识别调用时，时间记在人脸编码，不会在身份识别里再算一次。
    栈上没有这样的函数时，退回主报告原来的归类（内嵌库 / 系统：某类后台工作 / App 未归类）。
    每条采样只进一个模块，所以各模块的数互不重叠，加起来等于整个 App。
    """

    def __init__(self, config, type_dirs, type_modules, app_binary_regex, main_binary):
        self.configured = [g["name"] for g in config["groups"]]
        self.type_group = {}
        self.dir_group = []
        for g in config["groups"]:
            for t in g.get("types", []):
                self.type_group[t] = g["name"]
            for d in g.get("dirs", []):
                self.dir_group.append((d.rstrip("/"), g["name"]))
        self.dir_group.sort(key=lambda kv: len(kv[0]), reverse=True)
        self.type_dirs = type_dirs or {}
        # 旧版对照表没有源码目录，退回用模块名（只到 Capabilities/Perception 这一级）：
        # 按目录细分的组只能靠配置里列出的类型名识别，结果会偏低，其余落进所在的大模块。
        self.type_modules = type_modules or {}
        self.coarse = bool(self.dir_group) and not self.type_dirs
        # 细分组占掉了某个大模块的一部分目录时，大模块剩下的部分改名，免得被当成整个模块。
        self.split_modules = {m for m in set(self.type_modules.values())
                              if any(d == m or d.startswith(m + "/") for d, _ in self.dir_group)}
        self.app_re = re.compile(app_binary_regex)
        self.main_binaries = (main_binary, "%s.debug.dylib" % main_binary)
        self.frame_cache = {}
        self.stack_cache = {}
        self.thread_total = defaultdict(int)   # 线程（带线程号）→ 该线程全部采样，用来算本模块占该线程多少
        self.thread_kind = {}
        self.groups = defaultdict(lambda: {
            "total": 0, "touch": 0,
            "windows": defaultdict(int), "threads": defaultdict(int),
            "land": defaultdict(int), "incl": defaultdict(int), "attr": defaultdict(int), "self": defaultdict(int),
            "func_windows": defaultdict(lambda: defaultdict(int)),
            "callers": defaultdict(lambda: defaultdict(int)),
            "callees": defaultdict(lambda: defaultdict(int)),
            "leaves": defaultdict(lambda: defaultdict(int)),
        })

    def group_of_frame(self, frame):
        """栈帧属于哪个模块；认不出类型返回 None。只认主程序里的代码，内嵌三方库不算。"""
        name, binary, path = frame
        key = (name, binary)
        if key in self.frame_cache:
            return self.frame_cache[key]
        group = None
        if self.app_re.search(path or "") and binary in self.main_binaries:
            # 与模块归属同一规则：取符号里第一个能认出来的类型。specialized / closure 等前缀不是类型，会被跳过。
            for token in IDENT.findall(name or ""):
                if token in self.type_group:
                    group = self.type_group[token]
                    break
                module = self.type_modules.get(token)
                src_dir = self.type_dirs.get(token) or module
                if src_dir is None:
                    continue
                for prefix, g in self.dir_group:
                    if src_dir == prefix or src_dir.startswith(prefix + "/"):
                        group = g
                        break
                else:
                    group = module or src_dir
                    if group in self.split_modules:
                        group += "（其余）"
                break
        self.frame_cache[key] = group
        return group

    def add(self, window, thread, weight, stack, owner_key, fallback_module):
        thread = THREAD_PROCESS_SUFFIX.sub("", thread) or thread
        self.thread_total[thread] += weight
        if stack and thread not in self.thread_kind:
            self.thread_kind[thread] = THREAD_KINDS.get(stack[-1][0], "")
        info = self.stack_cache.get((stack, fallback_module))
        if info is None:
            index = group = None
            members = []
            for i, frame in enumerate(stack):
                g = self.group_of_frame(frame)
                if g is None:
                    continue
                if index is None:
                    index, group = i, g
                item = (g, (frame[0], frame[1]))
                if item not in members:
                    members.append(item)
            if index is not None:
                func = (stack[index][0], stack[index][1])
                callers = tuple((f[0], f[1]) for f in stack[index + 1:] if self.app_re.search(f[2] or ""))
            else:
                # 栈上没有能认出类型的主程序函数：沿用主报告的归类，落点取那里的归属函数。
                group = fallback_module
                index = next((i for i, f in enumerate(stack) if (f[0], f[1]) == owner_key), 0)
                func = (stack[index][0], stack[index][1]) if stack else owner_key
                callers = tuple((f[0], f[1]) for f in stack[index + 1:])   # 没有应用代码，上游只能列系统函数
                members = [(group, func)]
            callees = tuple((f[0], f[1]) for f in reversed(stack[max(0, index - STACK_DEPTH):index]))
            leaf = (stack[0][0], stack[0][1]) if stack else func
            info = (group, func, index == 0, tuple(members), callers[:STACK_DEPTH], callees, leaf)
            if len(self.stack_cache) > 50000:
                self.stack_cache.clear()
            self.stack_cache[(stack, fallback_module)] = info
        group, func, is_leaf, members, callers, callees, leaf = info
        data = self.groups[group]
        data["total"] += weight
        data["windows"][window] += weight
        data["threads"][thread] += weight
        data["land"][func] += weight
        data["func_windows"][func][window] += weight
        if is_leaf:
            data["self"][func] += weight
        if owner_key == func:
            data["attr"][func] += weight
        data["callers"][func][callers] += weight
        data["callees"][func][callees] += weight
        data["leaves"][func][leaf] += weight
        touched = set()
        for g, f in members:
            self.groups[g]["incl"][f] += weight
            touched.add(g)
        for g in touched:
            self.groups[g]["touch"] += weight


def clock_long(seconds):
    """长录制用的时刻：不足 1 小时显示 mm:ss，否则 h:mm:ss。"""
    seconds = int(seconds)
    if seconds < 3600:
        return "%02d:%02d" % (seconds // 60, seconds % 60)
    return "%d:%02d:%02d" % (seconds // 3600, seconds % 3600 // 60, seconds % 60)


def percentile(values, q):
    """最近秩分位数；空列表返回 0。"""
    if not values:
        return 0.0
    ordered = sorted(values)
    return ordered[min(len(ordered) - 1, max(0, int(round(q * (len(ordered) - 1)))))]


def stack_text(frames):
    return " → ".join("`%s`" % shorten(name, 70).replace("|", "\\|") for name, _ in frames)


def module_kind(name):
    """模块的来源说明，写在各模块报告开头，解释这一组里装的是什么。"""
    if name.startswith("系统："):
        return ("这一组是 App 进程里**调用栈上没有我们代码**的 CPU 时间（系统后台线程替我们干活），按栈里的系统库归的类。"
                "看不出是哪个模块触发的；由我们的函数直接调用的系统库耗时不在这里，已经算在调用它的模块头上。")
    if name.startswith("内嵌库/"):
        return ("这一组是内嵌三方库里**调用栈上没有我们代码**的 CPU 时间（库自己的线程）。"
                "由我们的函数直接调用的部分不在这里，已经算在调用它的模块头上。")
    if name == "App 未归类":
        return "这一组是主程序里的代码，但函数名里认不出类型（多为编译器合并的符号、全局函数、闭包转发），栈上也没有能认出的调用方。"
    if name.endswith("（其余）"):
        return "这个模块里有几块代码已经单独成组，这里是剩下的部分。"
    return ""


def write_module_reports(out_dir, meta, agg, collector):
    """给每个模块写一份专项报告和配套数据文件，返回汇总行，供主报告列表。

    汇总行：{name, total, avg, p95, peak, peak_at, report（相对路径，占比太小没单独出报告时为 None）}，按 CPU 时间从高到低。
    """
    window_s, total, duration = agg["window_s"], agg["total_ns"], agg["duration_s"]
    names = sorted(collector.groups, key=lambda n: collector.groups[n]["total"], reverse=True)
    names += [n for n in collector.configured if n not in collector.groups]   # 配置里有、但整段没采到的也列出来
    indices = sorted(agg["windows"])
    all_windows = list(range(indices[0], indices[-1] + 1))
    # 首尾两个窗口通常不满一个窗口宽度，算分位数和最高值时去掉，避免被拉低。
    full_windows = all_windows[1:-1] if len(all_windows) > 4 else all_windows
    to_pct = lambda ns: 100.0 * ns / 1e9 / window_s          # 折合成「占一个核的百分比」

    def window_stats(series):
        values = [to_pct(series.get(w, 0)) for w in full_windows]
        peak_w = max(full_windows, key=lambda w: series.get(w, 0))
        active = sum(1 for v in values if v > 0)
        return (sum(values) / len(values), percentile(values, 0.95), to_pct(series.get(peak_w, 0)),
                clock_long(peak_w * window_s), 100.0 * active / len(values))

    report_dir = os.path.join(out_dir, MODULE_REPORT_DIR)
    shutil.rmtree(report_dir, ignore_errors=True)
    os.makedirs(report_dir)
    for stale in ("focus_report.md", "focus_timeline.csv", "focus_function_timeline.csv", "focus_full.json"):
        if os.path.exists(os.path.join(out_dir, stale)):   # 上一版脚本的产物，内容已并入各模块报告
            os.remove(os.path.join(out_dir, stale))
    merge = max(1, -(-len(all_windows) // 120))
    summary = []
    full = {"window_s": window_s, "duration_s": duration, "total_ns": total, "windows": all_windows, "modules": {}}
    for rank, name in enumerate(names, 1):
        g = collector.groups.get(name)
        if not g or not g["total"]:
            summary.append({"name": name, "total": 0, "report": None})
            full["modules"][name] = {"total_ns": 0}
            continue
        avg, p95, peak, peak_at, active = window_stats(g["windows"])
        row = {"name": name, "total": g["total"], "avg": avg, "p95": p95, "peak": peak, "peak_at": peak_at,
               "report": None}
        summary.append(row)
        funcs = sorted(set(g["land"]) | set(g["incl"]), key=lambda f: (g["land"].get(f, 0), g["incl"].get(f, 0)),
                       reverse=True)
        threads = top(g["threads"], 0)
        chains = lambda table: [[[list(x) for x in chain], w] for chain, w in top(table, STACKS_KEPT)]
        full["modules"][name] = {
            "total_ns": g["total"], "touch_ns": g["touch"],
            "windows_ns": [g["windows"].get(w, 0) for w in all_windows],
            "threads": [[t, collector.thread_kind.get(t, ""), w, collector.thread_total.get(t, 0)] for t, w in threads],
            "functions": [{
                "name": f[0], "binary": f[1], "land_ns": g["land"].get(f, 0), "inclusive_ns": g["incl"].get(f, 0),
                "attributed_ns": g["attr"].get(f, 0), "self_ns": g["self"].get(f, 0),
                "callers": chains(g["callers"].get(f, {})), "callees": chains(g["callees"].get(f, {})),
                "leaves": [[list(k), w] for k, w in top(g["leaves"].get(f, {}), STACKS_KEPT)],
            } for f in funcs],
        }
        # 占比四舍五入后是 0.0% 的模块不单独出报告，只在汇总表和完整数据里保留。
        if round(100.0 * g["total"] / total, 1) <= 0:
            continue

        lines = ["# 模块专项报告：%s" % name, "",
                 "- 录制目录：`%s`　[返回主报告](../report.md)" % os.path.basename(os.path.abspath(out_dir)),
                 "- 打包时的代码版本：%s" % (meta.get("build_commit") or "未知（没有用对照表）"),
                 "- 有效采样时长：%s（%.0f 秒），时间线窗口 %d 秒" % (clock_long(duration), duration, window_s),
                 "- 本模块 CPU 时间：%.0f ms，占整个 App 采样的 %s（第 %d 位），折合平均占 %.1f%% 个核" % (
                     g["total"] / 1e6, fmt_pct(g["total"], total), rank, avg),
                 "- %d 秒窗口：P95 %.1f%%，最高 %.1f%%（出现在 %s），%.0f%% 的窗口里采到本模块" % (
                     window_s, p95, peak, peak_at, active), ""]
        if module_kind(name):
            lines += [module_kind(name), ""]
        if g["touch"] > g["total"]:
            lines += ["调用栈上任何位置出现本模块的函数都算进来的话是 %.0f ms，比上面多出的 %.0f ms 是本模块调用其它模块花的时间，"
                      "已经记在那些模块头上。" % (g["touch"] / 1e6, (g["touch"] - g["total"]) / 1e6), ""]
        lines += ["读数说明见主报告「模块汇总」一节。", "", "## 1. 时间线", ""]
        if merge > 1:
            lines.append("窗口较多，下表每行合并了 %d 个窗口（%d 秒）取平均；逐窗口数据见 `../modules_timeline.csv`。" % (
                merge, merge * window_s))
        else:
            lines.append("每行一个 %d 秒窗口；同样的数据也存在 `../modules_timeline.csv`。" % window_s)
        lines += ["数值为折合单核占用（%）。", "", "| 时刻 | 整个 App | 本模块 | 本模块占比 |", "|---|---|---|---|"]
        for i in range(0, len(all_windows), merge):
            chunk = all_windows[i:i + merge]
            app = sum(agg["windows"][w]["total"] for w in chunk if w in agg["windows"])
            mine = sum(g["windows"].get(w, 0) for w in chunk)
            lines.append("| %s | %.1f | %.1f | %s |" % (clock_long(chunk[0] * window_s), to_pct(app / len(chunk)),
                                                      to_pct(mine / len(chunk)), fmt_pct(mine, app)))

        shown = [f for f in funcs if max(g["land"].get(f, 0), g["incl"].get(f, 0)) * 1000 >= g["total"]]
        if name.startswith("系统："):
            # 这类模块的栈上没有我们的代码，采样只能记给正在执行的那个系统函数：
            # 落点、含子调用、自身三个数相同，归属恒为 0，所以只列一列耗时。
            lines += ["", "## 2. 函数", "",
                      "这个模块的调用栈上没有我们的代码，下表列的是采样时 CPU 正在执行的系统函数，各行相加等于模块总数。"
                      "想知道是什么流程触发的，看第 4 节里每个函数的「谁调用它」。", "",
                      "| # | CPU 时间 | 占本模块 | 函数 |", "|---|---|---|---|"]
            for i, f in enumerate(shown, 1):
                lines.append("| %d | %.0f ms | %s | `%s`%s |" % (
                    i, g["land"].get(f, 0) / 1e6, fmt_pct(g["land"].get(f, 0), g["total"]),
                    f[0].replace("|", "\\|"), ("  (%s)" % f[1]) if f[1] else ""))
        else:
            lines += ["", "## 2. 函数", "", "四种耗时口径，不同口径之间不能相加：", "",
                      "- **落点**：采样记给本函数，包含它调用的系统库和内嵌库。本表各函数的落点相加等于模块总数。",
                      "- **含子调用**：调用栈上任何位置出现本函数就计入。父函数包含子函数，互相重叠。",
                      "- **归属**：栈上离叶子最近的应用侧函数（含内嵌库）正好是它，与主报告的「归属函数排行」同一口径。",
                      "- **自身**：采样时 CPU 正在执行本函数自己的指令。", "",
                      "| # | 落点 | 占本模块 | 含子调用 | 归属 | 自身 | 函数 |", "|---|---|---|---|---|---|---|"]
            for i, f in enumerate(shown, 1):
                lines.append("| %d | %.0f ms | %s | %.0f ms | %.0f ms | %.0f ms | `%s` |" % (
                    i, g["land"].get(f, 0) / 1e6, fmt_pct(g["land"].get(f, 0), g["total"]), g["incl"].get(f, 0) / 1e6,
                    g["attr"].get(f, 0) / 1e6, g["self"].get(f, 0) / 1e6, f[0].replace("|", "\\|")))
        if len(shown) < len(funcs):
            lines += ["", "另有 %d 个函数不足本模块的 0.1%%，未列出，完整列表见 `../modules_full.json`。" % (
                len(funcs) - len(shown))]

        pool = sum(w for t, w in threads if collector.thread_kind.get(t) == "系统线程池")
        lines += ["", "## 3. 线程", "",
                  "本模块的采样出现在 %d 个线程上，其中系统线程池的线程占 %s。" % (len(threads), fmt_pct(pool, g["total"])), "",
                  "| 本模块在该线程的 CPU | 占本模块 | 占该线程全部采样 | 线程 | 类型 |", "|---|---|---|---|---|"]
        for thread, w in threads[:THREADS_SHOWN]:
            lines.append("| %.0f ms | %s | %s | %s | %s |" % (
                w / 1e6, fmt_pct(w, g["total"]), fmt_pct(w, collector.thread_total.get(thread, 0)),
                thread.replace("|", "\\|"), collector.thread_kind.get(thread) or "-"))
        if len(threads) > THREADS_SHOWN:
            rest = sum(w for _, w in threads[THREADS_SHOWN:])
            lines += ["", "另有 %d 个线程合计 %.0f ms（%s），完整列表见 `../modules_full.json`。" % (
                len(threads) - THREADS_SHOWN, rest / 1e6, fmt_pct(rest, g["total"]))]
        lines += ["", "「占该线程全部采样」不到 100% 说明这个线程还在干别的事，不能把整个线程算给本模块。"
                  "系统线程池的线程由系统分配，轮流执行各模块的任务，线程号每次运行都不同。"]

        hot = [f for f in funcs if g["land"].get(f, 0)][:HOT_FUNCTIONS]
        lines += ["", "## 4. 热点函数的调用栈与时间分布", "", "落点最高的 %d 个函数。" % len(hot)]
        for f in hot:
            land = g["land"][f]
            f_avg, f_p95, f_peak, f_peak_at, f_active = window_stats(g["func_windows"][f])
            lines += ["", "### `%s`" % shorten(f[0], 110).replace("|", "\\|"), "",
                      "- 落点 %.0f ms，占本模块 %s。" % (land / 1e6, fmt_pct(land, g["total"])),
                      "- 时间分布：%.0f%% 的窗口里采到它；折合单核平均 %.1f%%，窗口 P95 %.1f%%，最高 %.1f%%（%s）。" % (
                          f_active, f_avg, f_p95, f_peak, f_peak_at),
                      "- 谁调用它（由近到远）："]
            for chain, w in top(g["callers"][f], 5):
                lines.append("  - %s　%s" % (fmt_pct(w, land), stack_text(chain) if chain else "（栈上没有更上层的应用代码）"))
            lines.append("- 它往下调用了什么（紧接着的 %d 层）：" % STACK_DEPTH)
            for chain, w in top(g["callees"][f], 8):
                lines.append("  - %s　%s" % (fmt_pct(w, land), stack_text(chain) if chain else "（本函数自身）"))
            lines.append("- CPU 最终停在哪些函数上：")
            for leaf, w in top(g["leaves"][f], 8):
                lines.append("  - %s　`%s`%s" % (fmt_pct(w, land), shorten(leaf[0], 70).replace("|", "\\|"),
                                               ("（%s）" % leaf[1]) if leaf[1] else ""))

        file_name = "%02d_%s.md" % (rank, re.sub(r"[^\w一-鿿]+", "_", name).strip("_"))
        with open(os.path.join(report_dir, file_name), "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        row["report"] = "%s/%s" % (MODULE_REPORT_DIR, file_name)

    with open(os.path.join(out_dir, "modules_timeline.csv"), "w", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["start_s", "clock", "app_cpu_pct"] + names)
        for w in all_windows:
            app = agg["windows"][w]["total"] if w in agg["windows"] else 0
            writer.writerow([w * window_s, clock_long(w * window_s), "%.2f" % to_pct(app)] + [
                "%.2f" % to_pct(collector.groups[n]["windows"].get(w, 0) if n in collector.groups else 0) for n in names])
    with open(os.path.join(out_dir, "modules_function_timeline.csv"), "w", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["start_s", "clock", "module", "function", "cpu_ms"])
        for name in names:
            g = collector.groups.get(name)
            for func, _ in (top(g["land"], TIMELINE_FUNCTIONS) if g else []):
                series = g["func_windows"][func]
                for w in sorted(series):
                    writer.writerow([w * window_s, clock_long(w * window_s), name, func[0], "%.2f" % (series[w] / 1e6)])
    with open(os.path.join(out_dir, "modules_full.json"), "w", encoding="utf-8") as f:
        json.dump(full, f, ensure_ascii=False)
    return summary


def module_summary_lines(summary, total, duration, collector):
    """主报告里的模块汇总表：每个模块一行，带到专项报告的链接。"""
    lines = ["", "**模块汇总**", "",
             "每个模块的函数、调用栈、线程和时间线在各自的专项报告里，点模块名打开。", "",
             "| # | 模块 | CPU 时间 | 占比 | 折合单核（平均） | 窗口 P95 | 窗口最高（时刻） |", "|---|---|---|---|---|---|---|"]
    small = [r for r in summary if r["total"] and not r["report"]]
    for i, r in enumerate(summary, 1):
        if not r["total"]:
            lines.append("| %d | %s | 未采到 | - | - | - | - |" % (i, r["name"]))
        elif r["report"]:
            lines.append("| %d | [%s](%s) | %.0f ms | %s | %.1f%% | %.1f%% | %.1f%%（%s） |" % (
                i, r["name"], r["report"].replace(" ", "%20"), r["total"] / 1e6, fmt_pct(r["total"], total),
                r["avg"], r["p95"], r["peak"], r["peak_at"]))
    if small:
        rest = sum(r["total"] for r in small)
        lines += ["", "另有 %d 个模块占比不足 0.05%%，合计 %.0f ms（%s），没有单独出报告，数据在 `modules_full.json`：%s。" % (
            len(small), rest / 1e6, fmt_pct(rest, total), "、".join(r["name"] for r in small))]
    lines += ["", "读数说明：", "",
              "- **占比**的分母是整个 App 进程采到的 CPU 时间，不是手机的 CPU 占用率。",
              "- **折合单核**是 CPU 时间除以经过的时间，100% 表示占满一个核，多线程时可以超过 100%。",
              "- 一条采样只记给一个模块：调用栈上离叶子最近的、主程序里能认出类型的那个函数所在的模块。"
              "它往下调用的系统库和内嵌库都算在它头上。各模块互不重叠，加起来是 100%。",
              "- 「系统：」和「内嵌库/」开头的行只包含**调用栈上没有我们代码**的那部分，看不出是谁触发的。",
              "- 「未采到」不代表没执行：采样每毫秒一次，执行太少或太短的采不到。这里是 CPU 时间，不是调用次数。",
              "- 配套数据：`modules_timeline.csv`（各模块逐窗口占用）、`modules_function_timeline.csv`"
              "（各模块落点最高的 %d 个函数逐窗口耗时）、`modules_full.json`（全部函数与调用栈，不截断）。" % TIMELINE_FUNCTIONS]
    if collector.coarse:
        lines += ["", "> ⚠️ 本次用的对照表是旧版，没有源码目录信息：人脸 / 人体 / 手部检测、身份识别、人员融合这几组"
                  "只认到了入口类型，其余代码落进了「Capabilities/Perception（其余）」，这几组数字偏低。"
                  "请在打包的那份代码上重新执行 `export-index` 生成对照表后再分析。"]
    return lines


def run_analysis(out_dir, args):
    with open(os.path.join(out_dir, "session.json"), "r", encoding="utf-8") as f:
        meta = json.load(f)
    trace_path = os.path.join(out_dir, meta["trace"])
    if getattr(args, "pull_logs", False):
        # 录制时没拉到 App 日志，事后补拉。手机上的日志文件按启动时间命名、一直保留，只要 App 没被卸载重装就还在。
        udid = meta.get("udid") or resolve_device(args.device)[1]
        if not udid:
            raise SystemExit("补拉日志需要连着手机。")
        print("正在从手机补拉 App 日志 ……")
        meta["app_log"] = pull_app_logs(udid, meta.get("process"), out_dir, meta.get("wall_started"))
        if meta["app_log"].get("error"):
            print("  未能拉到 App 日志：%s" % meta["app_log"]["error"])
        else:
            # 时钟差是按「日志最后一行 ≈ 拉取时刻」估的；补拉时 App 可能已经停了，所以只适合录完不久、App 还在运行时用。
            print("  已拉到：%s" % "、".join(meta["app_log"]["files"]))
        with open(os.path.join(out_dir, "session.json"), "w", encoding="utf-8") as f:
            json.dump({k: v for k, v in meta.items() if k not in ("type_index_source", "build_commit")},
                      f, ensure_ascii=False, indent=2)
    export_dir = os.path.join(out_dir, "_export")
    type_index, index_source, build_commit, type_dirs = load_type_index(args.type_index)
    meta["type_index_source"] = index_source
    meta["build_commit"] = build_commit
    collector = None
    if not args.no_module_reports:
        collector = ModuleCollector(load_groups_config(args.groups_config), type_dirs, type_index,
                                    args.app_binary_regex, meta.get("process"))
    analysis_awake = start_caffeinate(["-i", "-m", "-s"], watch_pid=os.getpid())
    try:
        agg = analyze_trace(trace_path, export_dir, args.app_binary_regex, type_index,
                            meta.get("process"), args.window, collector,
                            fallback_start_epoch=meta.get("wall_started"))
    except RuntimeError as exc:
        print("分析失败：%s" % exc)
        return 1
    finally:
        # 导出的中间 XML 体积大（长录制可达数 GB），用完即删，trace 本身保留可重新分析。
        shutil.rmtree(export_dir, ignore_errors=True)
        cleanup_xctrace_caches()
        stop_process(analysis_awake)
    if not agg["total_ns"]:
        print("trace 里没有采到 CPU 采样（App 是否在前台运行？）。")
        return 1
    # 先写各模块专项报告，主报告只放它们的汇总表和链接。
    modules = write_module_reports(out_dir, meta, agg, collector) if collector is not None else None
    report, rows, cpu_avg = write_report(out_dir, meta, agg, args.top, modules, collector)
    summary = {"cpu_avg_pct": cpu_avg, "duration_s": agg["duration_s"], "thermal": agg["thermal"],
               "modules": ([[r["name"], r["total"]] for r in modules] if modules is not None
                           else top(agg["by_module"], 0)),
               "functions": [[k[0], k[1], w] for k, w in top(agg["attributed"], 50)],
               "timeline": [{"start_s": r["start"], "cpu_pct": r["cpu"], "system_load_mw": r["mw"]} for r in rows]}
    with open(os.path.join(out_dir, "summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, indent=2)
    print("\n报告：%s" % report)
    if modules is not None:
        print("模块专项报告：%s（%d 份，主报告的模块汇总表里有链接）" % (
            os.path.join(out_dir, MODULE_REPORT_DIR), sum(1 for r in modules if r["report"])))
    return 0


def cmd_analyze(args):
    return run_analysis(args.dir, args)


def cmd_analyze_trace(args):
    """分析单份 trace，报告写在 trace 旁边的 <名字>_report 目录。"""
    trace = os.path.abspath(args.trace)
    out_dir = os.path.splitext(trace)[0] + "_report"
    os.makedirs(out_dir, exist_ok=True)
    meta = {"device": "?", "process": args.process, "trace": os.path.relpath(trace, out_dir)}
    with open(os.path.join(out_dir, "session.json"), "w", encoding="utf-8") as f:
        json.dump(meta, f, ensure_ascii=False, indent=2)
    return run_analysis(out_dir, args)


def main():
    parser = argparse.ArgumentParser(description="自由使用 + 自动采集的性能定位工具")
    sub = parser.add_subparsers(dest="command", required=True)

    def common(p):
        p.add_argument("--process", default="RubyAR", help="被测进程名（中国版用 LoonaDMChina）")
        p.add_argument("--top", type=int, default=20,
                       help="主报告每张函数表列多少行（默认 20，各模块的完整函数表在专项报告里）；0 表示全部列出")
        p.add_argument("--window", type=int, default=10, help="时间线窗口宽度（秒）")
        p.add_argument("--app-binary-regex", default=DEFAULT_APP_BINARY_REGEX,
                       help="二进制路径匹配此正则即视为应用侧代码")
        p.add_argument("--groups-config", help="模块细分配置（JSON）；默认把感知的几个子模块和注意力单独拆出来")
        p.add_argument("--no-module-reports", action="store_true", help="不生成各模块专项报告，主报告退回按目录的模块排行")
        p.add_argument("--type-index", help="「类型→模块」对照表路径；默认用脚本旁边的 %s，没有则扫本机源码" % TYPE_INDEX_FILE)

    p = sub.add_parser("record", help="开始采集，结束后自动分析")
    common(p)
    p.add_argument("--device", help="设备名或 UDID；只有一台在线真机时可省略；mac 表示录本机进程")
    p.add_argument("--env", help="手工补充的测试环境，原样写进报告，例如 \"全亮，室温 25，无线充底座，带壳\"")
    p.add_argument("--minutes", type=float, help="总采集时长（分钟，不填则手动结束或由视频+待机时长决定）")
    p.add_argument("--video-dir", help="录制开始后自动以最大窗口循环播放该目录里的压测视频")
    p.add_argument("--video-minutes", type=float, help="视频循环压测时长（分钟），到时后自动停止播放并关闭窗口")
    p.add_argument("--standby-minutes", type=float, help="视频结束后继续待机采集的时长（分钟）")
    p.add_argument("--template", default="Power Profiler",
                       help="录制模板；默认 Power Profiler（真机实测同时带 CPU 采样、GPU 与耗电分项）")
    p.add_argument("--out", help="输出目录（默认：仓库内为 帮助文档/模块功能/功耗优化/measurements/perf_时间戳，"
                                "没有源码的电脑为 当前目录/perf_measurements/perf_时间戳）")
    p.set_defaults(func=cmd_record)

    p = sub.add_parser("analyze", help="对已录制的目录重新分析")
    common(p)
    p.add_argument("dir")
    p.add_argument("--pull-logs", action="store_true", help="录制时没拉到 App 日志的，先从手机补拉再分析（App 需仍在运行）")
    p.add_argument("--device", help="补拉日志用的设备名或 UDID；只有一台在线真机时可省略")
    p.set_defaults(func=cmd_analyze)

    p = sub.add_parser("analyze-trace", help="分析单份 Time Profiler trace")
    common(p)
    p.add_argument("trace")
    p.set_defaults(func=cmd_analyze_trace)

    p = sub.add_parser("export-index", help="扫描源码生成「类型→模块」对照表（在打包的电脑上执行）")
    p.add_argument("--out", help="输出文件（默认 当前目录/%s）" % TYPE_INDEX_FILE)
    p.set_defaults(func=cmd_export_index)

    args = parser.parse_args()
    sys.exit(args.func(args) or 0)


if __name__ == "__main__":
    main()
