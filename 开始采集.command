#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""一键采集：双击运行。依次完成环境检查、选手机、装包、打开 App、采集、打开报告。

和 perf_capture.py、RubyAR.app、perf_type_index.json 放在同一个文件夹里使用。
"""

import glob
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True

APP_PATH = os.path.join(HERE, "RubyAR.app")
PROCESS = "RubyAR"
BUNDLE_ID = "com.keyirobot.loona-dm"
VIDEO_DIR = ("/Users/a123/Documents/Codex/2026-11-18/app-session-session-users-doudou-codex/"
             "outputs/Loona压测视频")
DEFAULT_VIDEO_MINUTES = "360"    # 6 小时视频循环压测
DEFAULT_STANDBY_MINUTES = "120"  # 2 小时待机


def say(text=""):
    print(text, flush=True)


def step(n, text):
    say("\n\033[1m【%d】%s\033[0m" % (n, text))


def finish(code=0):
    """双击运行时窗口会在脚本结束后留着，这里停一下让人看清最后的提示。"""
    try:
        input("\n按回车键关闭。")
    except (EOFError, KeyboardInterrupt):
        pass
    sys.exit(code)


def fail(text):
    say("\n\033[31m✗ %s\033[0m" % text)
    finish(1)


def read_key():
    """读一个按键，方向键归一成 up / down。"""
    import termios
    import tty
    fd = sys.stdin.fileno()
    old = termios.tcgetattr(fd)
    try:
        tty.setraw(fd)
        ch = sys.stdin.read(1)
        if ch == "\x1b":
            seq = sys.stdin.read(2)
            return {"[A": "up", "[B": "down"}.get(seq, "")
        if ch in ("\r", "\n"):
            return "enter"
        if ch == "\x03":
            return "quit"
        return {"k": "up", "j": "down", "q": "quit"}.get(ch, "")
    finally:
        termios.tcsetattr(fd, termios.TCSADRAIN, old)


def choose(title, options, default=0):
    """上下键选择、回车确认，返回选中的下标。不在真终端里时退回成输入序号。"""
    say(title)
    if not sys.stdin.isatty():
        for i, opt in enumerate(options):
            say("  %d. %s" % (i + 1, opt))
        raw = input("输入序号后回车（默认 %d）：" % (default + 1)).strip()
        return int(raw) - 1 if raw.isdigit() and 1 <= int(raw) <= len(options) else default
    say("\033[2m（↑ ↓ 选择，回车确认）\033[0m")
    index = default
    first = True
    while True:
        if not first:
            sys.stdout.write("\033[%dA" % len(options))  # 光标回到列表第一行重画
        first = False
        for i, opt in enumerate(options):
            mark = "\033[36m❯ %s\033[0m" % opt if i == index else "  %s" % opt
            sys.stdout.write("\r\033[K" + mark + "\n")
        sys.stdout.flush()
        key = read_key()
        if key == "up":
            index = (index - 1) % len(options)
        elif key == "down":
            index = (index + 1) % len(options)
        elif key == "enter":
            return index
        elif key == "quit":
            say("\n已取消。")
            finish(1)


def ask(prompt, default=""):
    """等用户输入一行；直接回车用默认值。"""
    hint = "（直接回车 = %s）" % default if default else "（可直接回车跳过）"
    try:
        raw = input("%s %s：" % (prompt, hint)).strip()
    except (EOFError, KeyboardInterrupt):
        say("\n已取消。")
        finish(1)
    return raw or default


def check_xcode():
    step(1, "检查 Xcode")
    ok = subprocess.run(["xcrun", "xctrace", "version"], stdout=subprocess.PIPE, stderr=subprocess.PIPE).returncode == 0
    ok = ok and subprocess.run(["xcrun", "devicectl", "--version"], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE).returncode == 0
    if not ok:
        fail("没有找到可用的 Xcode。请先在 App Store 安装 Xcode，打开一次并装完附加组件，然后重新运行。")
    say("✓ Xcode 可用")


def check_power_tool(perf):
    step(2, "检查功率 / 电池采集工具（libimobiledevice）")
    if perf.PowerPoller.available():
        say("✓ 已安装")
        return
    brew = shutil.which("brew") or next((p for p in ("/opt/homebrew/bin/brew", "/usr/local/bin/brew")
                                         if os.path.exists(p)), None)
    if not brew:
        say("未安装，本机也没有 Homebrew，无法自动安装。")
        say("这次会跳过整机功率、电池温度、电量，其它数据不受影响。")
        return
    if choose("未安装。装了才能采整机功率、电池温度和电量，要现在安装吗？",
              ["现在安装（需要联网，约 1～3 分钟）", "跳过，这次不采这几项"]) == 1:
        return
    if subprocess.run([brew, "install", "libimobiledevice"]).returncode != 0:
        say("安装没有成功，这次先跳过功率和电池数据。")
    else:
        os.environ["PATH"] = os.path.dirname(brew) + os.pathsep + os.environ.get("PATH", "")
        say("✓ 安装完成")


def list_phones(perf):
    result = perf.devicectl_json(["list", "devices"])
    phones = []
    for d in result.get("devices") or []:
        hw, dev = d.get("hardwareProperties") or {}, d.get("deviceProperties") or {}
        transport = (d.get("connectionProperties") or {}).get("transportType")
        if hw.get("platform") != "iOS" or not transport or not hw.get("udid"):
            continue  # 没有连接方式 = 不在线，不列出来
        phones.append({"name": dev.get("name") or "?", "model": hw.get("marketingName") or "?",
                       "os": dev.get("osVersionNumber") or "?", "udid": hw["udid"], "wired": transport == "wired"})
    phones.sort(key=lambda p: (not p["wired"], p["name"]))
    return phones


def pick_phone(perf):
    step(3, "选择手机")
    while True:
        phones = list_phones(perf)
        if not phones:
            if choose("没有找到手机。请用数据线把手机插到这台 Mac 上，解锁并点「信任」。",
                      ["已经插好了，重新查找", "退出"]) == 1:
                finish(1)
            continue
        labels = ["%s  ·  %s  ·  iOS %s  ·  %s" % (p["name"], p["model"], p["os"],
                                                    "USB 线" if p["wired"] else "无线（读不到电池数据，建议插线）")
                  for p in phones]
        index = choose("找到以下手机：", labels + ["重新查找"])
        if index < len(phones):
            return phones[index]


def installed_build(perf, udid):
    apps = perf.devicectl_json(["device", "info", "apps", "--device", udid, "--bundle-id", BUNDLE_ID]).get("apps") or []
    return (apps[0].get("version"), apps[0].get("bundleVersion")) if apps else None


def package_build():
    import plistlib
    try:
        with open(os.path.join(APP_PATH, "Info.plist"), "rb") as f:
            info = plistlib.load(f)
        return info.get("CFBundleShortVersionString"), info.get("CFBundleVersion")
    except Exception:
        return None


def install_app(perf, phone):
    step(4, "安装测试包")
    if not os.path.isdir(APP_PATH):
        say("文件夹里没有 RubyAR.app，跳过安装，直接用手机上现有的 App。")
        return
    on_phone, in_kit = installed_build(perf, phone["udid"]), package_build()
    say("手机上：%s    工具包里：%s" % (
        "%s（%s）" % on_phone if on_phone else "未安装", "%s（%s）" % in_kit if in_kit else "?"))
    say("\033[2m只有工具包里的这个包能被采集；从 TestFlight 装的包即使版本号一样也采不了。\033[0m")
    if choose("要安装工具包里的测试包吗？", ["安装（第一次使用、或不确定时选这个）", "跳过（这台手机已经用本工具包装过）"]) == 1:
        return
    say("正在安装，大约 1 分钟，请保持手机解锁 ……")
    proc = subprocess.run(["xcrun", "devicectl", "device", "install", "app", "--device", phone["udid"], APP_PATH],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode != 0:
        say(proc.stdout[-1500:])
        hint = "这台手机的 UDID 可能没有登记，请联系开发。" if "erif" in proc.stdout else "请确认手机已解锁并信任本机后重试。"
        fail("安装失败。" + hint)
    say("✓ 安装完成")


def ensure_running(perf, phone):
    step(5, "打开 App")
    if perf.device_pid(phone["udid"], PROCESS):
        say("✓ App 已在运行。请确认它在手机前台。")
        return
    subprocess.run(["xcrun", "devicectl", "device", "process", "launch", "--device", phone["udid"], BUNDLE_ID],
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if not perf.device_pid(phone["udid"], PROCESS):
        ask("没能自动打开 App。请在手机上手动打开 Loona App，然后按回车继续")
        if not perf.device_pid(phone["udid"], PROCESS):
            fail("手机上仍然没有找到正在运行的 App。")
    say("✓ App 已打开")


def ask_non_negative_minutes(prompt, default):
    while True:
        raw = ask(prompt, default)
        try:
            val = float(raw)
            if val >= 0:
                return val
        except ValueError:
            pass
        say("请输入一个大于等于 0 的数字。")


def fmt_hours(minutes):
    return "%g 分钟（%.1f 小时）" % (minutes, minutes / 60.0) if minutes >= 60 else "%g 分钟" % minutes


def record(phone):
    step(6, "采集设置")
    say("压测视频目录：%s" % VIDEO_DIR)
    say("\033[2m默认方案：最大窗口循环播放视频 6 小时（360 分钟），随后自动停止播放并待机 2 小时（120 分钟），共 8 小时。\033[0m")
    while True:
        video_minutes = ask_non_negative_minutes("视频循环压测多少分钟（0 表示不播视频）", DEFAULT_VIDEO_MINUTES)
        standby_minutes = ask_non_negative_minutes("视频结束后待机多少分钟", DEFAULT_STANDBY_MINUTES)
        total_minutes = video_minutes + standby_minutes
        if total_minutes > 0:
            break
        say("视频压测时长和待机时长不能同时为 0，请重新输入。")
    if video_minutes > 0 and standby_minutes > 0:
        say("✓ 本次计划：最大窗口循环播放视频 %s → 自动停播并待机 %s，总计 %s。"
            % (fmt_hours(video_minutes), fmt_hours(standby_minutes), fmt_hours(total_minutes)))
    elif video_minutes > 0:
        say("✓ 本次计划：最大窗口循环播放视频 %s（无待机阶段）。" % fmt_hours(video_minutes))
    else:
        say("✓ 本次计划：不播放视频，仅采集 %s。" % fmt_hours(total_minutes))
    env = ask("测试环境说明，例如：亮度全亮，室温 25，无线充底座，带壳")

    step(7, "开始采集")
    cmd = [sys.executable, "-B", os.path.join(HERE, "perf_capture.py"), "record",
           "--device", phone["udid"], "--minutes", "%g" % total_minutes]
    if video_minutes > 0:
        cmd += ["--video-dir", VIDEO_DIR, "--video-minutes", "%g" % video_minutes,
                "--standby-minutes", "%g" % standby_minutes]
    if env:
        cmd += ["--env", env]
    before = set(glob.glob(os.path.join(HERE, "perf_measurements", "perf_*")))
    code = subprocess.run(cmd).returncode
    new = sorted(set(glob.glob(os.path.join(HERE, "perf_measurements", "perf_*"))) - before)
    report = os.path.join(new[-1], "report.md") if new else None
    if report and os.path.exists(report):
        say("\n\033[32m✓ 完成。主报告：%s\033[0m" % report)
        say("  各模块的专项报告在同目录的 modules/ 下，从主报告的模块汇总表点模块名即可打开。")
        subprocess.run(["open", "-R", report])  # 在访达里选中报告，方便整个文件夹一起发
        subprocess.run(["open", report])
    else:
        fail("没有生成报告（退出码 %d）。请把上面的输出截图发给开发。" % code)


def main():
    say("\033[1mLoona App 性能采集\033[0m")
    say("全程按提示操作即可；任何时候按 Ctrl-C 可以退出。")
    if not os.path.exists(os.path.join(HERE, "perf_capture.py")):
        fail("同一个文件夹里没有 perf_capture.py，请不要把本文件单独拿出来用。")
    check_xcode()
    import perf_capture as perf
    check_power_tool(perf)
    phone = pick_phone(perf)
    install_app(perf, phone)
    ensure_running(perf, phone)
    record(phone)
    finish(0)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        say("\n已取消。")
        finish(1)
