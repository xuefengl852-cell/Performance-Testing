import AppKit
import AVFoundation
import Foundation

private let logDateFormatter: DateFormatter = {
    let f = DateFormatter()
    f.locale = Locale(identifier: "en_US_POSIX")
    f.dateFormat = "yyyy-MM-dd HH:mm:ss"
    return f
}()

func playbackLog(_ message: String) {
    let timestamp = logDateFormatter.string(from: Date())
    if let data = "\(timestamp) \(message)\n".data(using: .utf8) {
        FileHandle.standardOutput.write(data)
    }
}

func formatHMS(_ seconds: Double) -> String {
    let total = max(0, Int(seconds.rounded(.down)))
    let h = total / 3600
    let m = (total % 3600) / 60
    let s = total % 60
    return String(format: "%02d:%02d:%02d", h, m, s)
}

final class PlayerView: NSView {
    let videoLayer: AVPlayerLayer

    init(frame: NSRect, player: AVPlayer) {
        self.videoLayer = AVPlayerLayer(player: player)
        super.init(frame: frame)
        wantsLayer = true
        layer?.backgroundColor = NSColor.black.cgColor
        videoLayer.videoGravity = .resizeAspect
        videoLayer.frame = bounds
        layer?.addSublayer(videoLayer)
    }

    @available(*, unavailable)
    required init?(coder: NSCoder) {
        fatalError("init(coder:) has not been implemented")
    }

    override func layout() {
        super.layout()
        CATransaction.begin()
        CATransaction.setDisableActions(true)
        videoLayer.frame = bounds
        CATransaction.commit()
    }
}

final class PlaylistWindow: NSObject, NSApplicationDelegate {
    private let videos: [URL]
    private let loop: Bool
    private let durationSeconds: Double?
    private let player = AVPlayer()
    private var window: NSWindow?
    private var timer: Timer?
    private var signalSources: [DispatchSourceSignal] = []

    private var round = 1
    private var index = 0
    private var roundFailures = 0
    private var totalFailures = 0
    private var lastPosition = 0.0
    private var startedUptime = ProcessInfo.processInfo.systemUptime
    private var lastProgress = ProcessInfo.processInfo.systemUptime
    private var resumed = false
    private var exiting = false

    init(videos: [URL], loop: Bool, durationSeconds: Double?) {
        self.videos = videos
        self.loop = loop || durationSeconds != nil
        self.durationSeconds = durationSeconds
    }

    func applicationDidFinishLaunching(_ notification: Notification) {
        startedUptime = ProcessInfo.processInfo.systemUptime
        setupSignalHandlers()

        let screen = NSScreen.main ?? NSScreen.screens.first
        let maxFrame = screen?.visibleFrame ?? NSRect(x: 0, y: 0, width: 1440, height: 900)
        let window = NSWindow(
            contentRect: maxFrame,
            styleMask: [.titled, .closable, .miniaturizable, .resizable],
            backing: .buffered,
            defer: false
        )
        window.isReleasedWhenClosed = false
        window.backgroundColor = .black

        let view = PlayerView(frame: window.contentRect(forFrameRect: maxFrame), player: player)
        view.autoresizingMask = [.width, .height]
        window.contentView = view
        self.window = window

        let center = NotificationCenter.default
        center.addObserver(forName: .AVPlayerItemDidPlayToEndTime, object: nil, queue: .main) { [weak self] event in
            guard let self, !self.exiting,
                  let item = event.object as? AVPlayerItem,
                  self.player.currentItem === item else { return }
            playbackLog("播完 \(self.label)")
            self.advance()
        }
        center.addObserver(forName: .AVPlayerItemFailedToPlayToEndTime, object: nil, queue: .main) { [weak self] event in
            guard let self, !self.exiting,
                  let item = event.object as? AVPlayerItem,
                  self.player.currentItem === item else { return }
            self.fail(item.error?.localizedDescription ?? "无法播放到结尾")
        }

        player.automaticallyWaitsToMinimizeStalling = false
        window.setFrame(maxFrame, display: true)
        window.makeKeyAndOrderFront(nil)
        window.orderFrontRegardless()
        NSApp.activate(ignoringOtherApps: true)

        let actual = window.frame
        if let durationSeconds {
            playbackLog("播放器已启动（最大窗口 \(Int(actual.width))x\(Int(actual.height))，共 \(videos.count) 个视频，循环压测 \(formatHMS(durationSeconds))）")
        } else if loop {
            playbackLog("播放器已启动（最大窗口 \(Int(actual.width))x\(Int(actual.height))，共 \(videos.count) 个视频，无限循环）")
        } else {
            playbackLog("播放器已启动（最大窗口 \(Int(actual.width))x\(Int(actual.height))，共 \(videos.count) 个视频，单轮播放）")
        }

        playCurrent()

        timer = Timer.scheduledTimer(withTimeInterval: 1.0, repeats: true) { [weak self] _ in
            self?.tick()
        }
    }

    private func setupSignalHandlers() {
        for sig in [SIGTERM, SIGINT] {
            signal(sig, SIG_IGN)
            let source = DispatchSource.makeSignalSource(signal: sig, queue: .main)
            source.setEventHandler { [weak self] in
                self?.shutdown(reason: "收到停止信号，停止播放并关闭窗口", code: 0)
            }
            source.resume()
            signalSources.append(source)
        }
    }

    private var label: String {
        if loop {
            return "第 \(round) 轮 \(index + 1)/\(videos.count) \(videos[index].lastPathComponent)"
        }
        return "\(index + 1)/\(videos.count) \(videos[index].lastPathComponent)"
    }

    private func updateTitle() {
        if let durationSeconds {
            let remaining = max(0, durationSeconds - (ProcessInfo.processInfo.systemUptime - startedUptime))
            window?.title = "Loona 压测视频 · \(label) · 剩余 \(formatHMS(remaining))"
        } else {
            window?.title = "Loona 压测视频 · \(label)"
        }
    }

    private func playCurrent() {
        guard !exiting else { return }
        lastPosition = 0
        lastProgress = ProcessInfo.processInfo.systemUptime
        resumed = false
        updateTitle()
        player.replaceCurrentItem(with: AVPlayerItem(url: videos[index]))
        playbackLog("播放 \(label)")
        player.playImmediately(atRate: 1)
    }

    private func advance() {
        guard !exiting else { return }
        index += 1
        if index == videos.count {
            if loop {
                playbackLog("完成第 \(round) 轮播放（本轮失败 \(roundFailures) 个，累计失败 \(totalFailures) 个）")
                if roundFailures == videos.count {
                    shutdown(reason: "整轮视频全部播放失败，退出播放器", code: 1)
                    return
                }
                if let durationSeconds,
                   ProcessInfo.processInfo.systemUptime - startedUptime >= durationSeconds {
                    shutdown(reason: "已达到视频压测时长（\(formatHMS(durationSeconds))），停止播放并关闭窗口", code: 0)
                    return
                }
                index = 0
                roundFailures = 0
                round += 1
            } else {
                shutdown(reason: "播放队列结束（\(totalFailures) 个失败）", code: totalFailures == 0 ? 0 : 1)
                return
            }
        }
        playCurrent()
    }

    private func fail(_ message: String) {
        roundFailures += 1
        totalFailures += 1
        playbackLog("播放失败 \(label)：\(message)")
        advance()
    }

    private func tick() {
        guard !exiting else { return }
        let now = ProcessInfo.processInfo.systemUptime
        if let durationSeconds, now - startedUptime >= durationSeconds {
            shutdown(reason: "已达到视频压测时长（\(formatHMS(durationSeconds))），停止播放并关闭窗口", code: 0)
            return
        }
        updateTitle()

        guard let item = player.currentItem else { return }
        if item.status == .failed {
            fail(item.error?.localizedDescription ?? "无法读取视频")
            return
        }
        let position = item.currentTime().seconds
        if position.isFinite, position > lastPosition + 0.05 {
            lastPosition = position
            lastProgress = now
            resumed = false
        } else if now - lastProgress > 20 {
            fail(String(format: "在 %.1f 秒处停止推进", lastPosition))
        } else if now - lastProgress > 4, !resumed {
            resumed = true
            playbackLog(String(format: "恢复播放 \(label)，位置 %.1f 秒", lastPosition))
            player.playImmediately(atRate: 1)
        }
    }

    private func shutdown(reason: String, code: Int32) {
        guard !exiting else { return }
        exiting = true
        timer?.invalidate()
        timer = nil
        player.pause()
        player.replaceCurrentItem(with: nil)
        window?.orderOut(nil)
        playbackLog(reason)
        exit(code)
    }

    func applicationShouldTerminateAfterLastWindowClosed(_ sender: NSApplication) -> Bool {
        if !exiting {
            shutdown(reason: "播放窗口被手动关闭", code: 1)
        }
        return true
    }
}

struct Config {
    let folder: URL
    let loop: Bool
    let durationSeconds: Double?
}

func parseArgs() throws -> Config {
    let args = Array(CommandLine.arguments.dropFirst())
    guard !args.isEmpty else { throw CocoaError(.fileReadInvalidFileName) }
    var folderPath: String?
    var loop = false
    var durationSeconds: Double?
    var i = 0
    while i < args.count {
        let arg = args[i]
        if arg == "--loop" {
            loop = true
            i += 1
        } else if arg == "--duration", i + 1 < args.count {
            guard let seconds = Double(args[i + 1]), seconds > 0 else {
                throw CocoaError(.fileReadInvalidFileName)
            }
            durationSeconds = seconds
            loop = true
            i += 2
        } else if !arg.hasPrefix("-"), folderPath == nil {
            folderPath = arg
            i += 1
        } else {
            throw CocoaError(.fileReadInvalidFileName)
        }
    }
    guard let folderPath else { throw CocoaError(.fileReadInvalidFileName) }
    return Config(folder: URL(fileURLWithPath: folderPath, isDirectory: true),
                  loop: loop, durationSeconds: durationSeconds)
}

do {
    let config = try parseArgs()
    let extensions: Set<String> = ["mov", "mp4", "m4v"]
    let videos = try FileManager.default.contentsOfDirectory(
        at: config.folder, includingPropertiesForKeys: [.isRegularFileKey], options: .skipsHiddenFiles
    ).filter {
        extensions.contains($0.pathExtension.lowercased()) &&
            (try? $0.resourceValues(forKeys: [.isRegularFileKey]).isRegularFile) == true
    }.sorted { $0.lastPathComponent.localizedStandardCompare($1.lastPathComponent) == .orderedAscending }
    guard !videos.isEmpty else { throw CocoaError(.fileReadNoSuchFile) }
    let app = NSApplication.shared
    let playlist = PlaylistWindow(videos: videos, loop: config.loop, durationSeconds: config.durationSeconds)
    app.delegate = playlist
    app.setActivationPolicy(.regular)
    withExtendedLifetime(playlist) { app.run() }
} catch {
    playbackLog("无法打开压测视频：\(error.localizedDescription)")
    exit(1)
}
