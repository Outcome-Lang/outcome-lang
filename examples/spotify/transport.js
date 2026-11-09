// Transport/codec only. Navigation, library state and control intent live in OL.
(function (root) {
  "use strict";
  const integer = (v, lo = 0, hi = Number.MAX_SAFE_INTEGER) => Math.min(hi, Math.max(lo, Math.round(Number(v) || 0)));
  const str = (v, limit = 500) => String(v || "").slice(0, limit);
  const safeImage = v => /^https:\/\/(i\.scdn\.co|mosaic\.scdn\.co|image-cdn[^/]*\.spotifycdn\.com)\//.test(v || "") ? v : "";
  const safeLink = v => /^https:\/\/open\.spotify\.com\//.test(v || "") ? v : "";
  const validUri = v => /^spotify:(track|album|artist|playlist|show|episode):[A-Za-z0-9]{22}$/.test(v || "");
  function entity(item = {}) {
    const d = item.decorations || {};
    const covers = d.visual_identity?.cover || [];
    const image = covers.find(c => c.size === "small") || covers.find(c => c.size === "default") || covers[0];
    return { uri: str(item.uri, 100), name: str(d.identity?.name || "Nothing playing"),
      artist: str((d.creators || []).map(c => c.entity?.decorations?.identity?.name || "").filter(Boolean).join(", ")),
      cover: safeImage(image?.url), duration: integer(d.playback?.duration_ms) };
  }
  function apiFacts(id, r) {
    const out = {api_done: [[id, r.ok === true, str(r.message || (r.ok ? "Ready." : "Request failed."), 1000)]]};
    if (!r.ok) return out;
    if (r.kind === "account") out.api_account = [[id, r.connected === true]];
    if (r.kind === "page") {
      out.api_page = [[id, r.more === true, integer(r.step, 1, 50)]];
      out.api_item = (r.items || []).slice(0, 50).map((i, n) => [id, n, str(i.uri, 100), str(i.name), str(i.byline), str(i.album),
        integer(i.duration), safeImage(i.cover), str(i.kind, 20), safeLink(i.url)]);
    }
    if (r.kind === "devices") {
      out.api_devices = [[id]];
      out.api_device = (r.devices || []).slice(0, 50).map((d, n) => [id, n, str(d.id, 200), str(d.name), d.active === true, d.restricted === true]);
    }
    return out;
  }
  function contextRow(state) {
    const uri = str(state.context?.uri, 500);
    const liked = /^spotify:user:[^:]+:collection$/.test(uri) || uri === "spotify:collection:tracks";
    return [uri, liked ? "Liked songs" : str(state.context?.decorations?.identity?.name),
      state.options?.modes?.context_enhancement === "RECOMMENDATION"];
  }
  function controlFrames(action, arg, state) {
    const cmd = (command, fields = {}) => ({type: "command", command, ...fields});
    switch (action) {
      case "toggle": return [cmd(state.status === "playing" ? "pause" : "play")];
      case "play":
        if (!validUri(arg) || !/^spotify:(track|album|playlist|episode):/.test(arg)) throw Error("Use a Spotify track, album, playlist or episode URI.");
        return [cmd("activate"), cmd("play", {uri: arg})];
      case "add_to_queue":
        if (!validUri(arg) || !arg.startsWith("spotify:track:")) throw Error("Only Spotify tracks can be added to this queue.");
        return [cmd(action, {uri: arg})];
      case "seek": return [cmd(action, {position_ms: integer(arg, 0, entity(state.item).duration)})];
      case "set_volume": return [cmd(action, {volume: integer(arg, 0, 100)})];
      case "set_shuffle": return [cmd(action, {enabled: arg === "true"})];
      case "repeat":
        if (arg === "track") return [cmd("set_repeat_context", {enabled: false}), cmd("set_repeat_track", {enabled: true})];
        return [cmd("set_repeat_track", {enabled: false}), cmd("set_repeat_context", {enabled: arg === "context"})];
      case "get_queue": return [cmd(action, {limit: 50})];
      case "activate": case "skip_next": case "skip_prev": return [cmd(action)];
      default: throw Error("Unsupported playback command.");
    }
  }
  // A small CommonJS export lets protocol tests run without a DOM or account.
  if (typeof module !== "undefined" && module.exports) module.exports = {entity, apiFacts, controlFrames, validUri, contextRow};
  if (!root.customElements) return;
  const emit = facts => queueMicrotask(() => root.olhost?.act(Object.fromEntries(
    Object.entries(facts).map(([name, rows]) => [name === "click" ? name : "wire_" + name, rows]))));

  class ApiResult extends HTMLElement {
    static observedAttributes = ["job", "payload"];
    attributeChangedCallback() {
      queueMicrotask(() => {
        const id = Number(this.getAttribute("job")), raw = this.getAttribute("payload");
        if (!id || !raw || this.last === id) return;
        this.last = id;
        try { emit(apiFacts(id, JSON.parse(raw))); }
        catch { emit({api_done: [[id, false, "The Spotify adapter returned an unreadable response. Try again."]]}); }
      });
    }
  }
  class SpotifyIO extends HTMLElement {
    static observedAttributes = ["command-id", "command", "argument"];
    connectedCallback() {
      this.stopped = false;
      this.state = {};
      this.delay = 1000;
      // A persisted command is history, never something to replay on startup.
      this.last = Number(this.getAttribute("command-id")) || 0;
      this.connect();
      this.tick = setInterval(() => this.positionTick(), 1000);
      this.visibility = () => this.positionTick();
      document.addEventListener("visibilitychange", this.visibility);
      if (navigator.mediaSession) {
        for (const [name, action] of [["play", "toggle"], ["pause", "toggle"], ["nexttrack", "next"], ["previoustrack", "previous"]]) {
          try { navigator.mediaSession.setActionHandler(name, () => {
            if (name === "play" && this.state.status === "playing") return;
            if (name === "pause" && this.state.status !== "playing") return;
            emit({click: [[action, 0]]});
          }); } catch {}
        }
      }
    }
    disconnectedCallback() {
      this.stopped = true;
      clearTimeout(this.retry); clearInterval(this.tick);
      document.removeEventListener("visibilitychange", this.visibility);
      this.socket?.close();
    }
    connect() {
      if (this.stopped) return;
      const socket = this.socket = new WebSocket("ws://127.0.0.1:18742");
      socket.onopen = () => { this.delay = 1000; };
      socket.onmessage = e => {
        if (typeof e.data !== "string" || e.data.length > 262144) return;
        try { this.receive(JSON.parse(e.data)); } catch { this.error("The local player sent an unreadable update."); }
      };
      socket.onerror = () => {}; // close supplies the actionable message once
      socket.onclose = () => {
        if (this.stopped) return;
        this.state = {}; this.loggedIn = false;
        emit({player_connection: [[false, "Local player disconnected. Check Settings."]]});
        this.publish();
        this.retry = setTimeout(() => this.connect(), this.delay);
        this.delay = Math.min(30000, this.delay * 2);
      };
    }
    receive(m) {
      const s = this.state;
      switch (m.type) {
        case "auth_state":
          this.loggedIn = m.logged_in === true;
          emit({player_connection: [[this.loggedIn, this.loggedIn ? "Local player connected" : "Select Spoltify in Spotify Connect to pair."]]});
          if (this.loggedIn) { this.send({type: "command", command: "get_state"}); this.send({type: "command", command: "get_queue", limit: 50}); }
          return;
        case "playback_state": this.state = m; break;
        case "track_changed": s.item = m.item; s.position = {position_ms: 0, timestamp_ms: Date.now(), speed: 0}; break;
        case "playback_changed": s.status = m.status; if (m.status !== "playing" && s.position) s.position = {position_ms: this.position(), timestamp_ms: Date.now(), speed: 0}; break;
        case "volume_changed": s.volume = m.volume; break;
        case "device_changed": s.is_active = m.is_active; break;
        case "context_changed": s.context = m.context; break;
        case "options_changed": s.options = m.options; break;
        case "position_sync": s.position = m.position; break;
        case "queue_changed": emit({queue_reset: [[]], queue_item: (m.upcoming || []).slice(0, 50).map((q, n) => { const i = entity(q.item); return [n, i.uri, i.name, i.artist, i.duration]; })}); return;
        case "error": this.error(str(m.message, 1000)); return;
        default: return;
      }
      this.publish();
    }
    position() {
      const p = this.state.position || {}, d = entity(this.state.item).duration;
      const delta = this.state.status === "playing" ? Math.max(0, Date.now() - (p.timestamp_ms || Date.now())) * (p.speed ?? 1) : 0;
      return integer((p.position_ms || 0) + delta, 0, d);
    }
    positionTick() {
      if (!document.hidden && this.state.status === "playing") this.publish();
    }
    publish() {
      const s = this.state, i = entity(s.item);
      // Mode/context changes can arrive without a track or position change.
      const context = contextRow(s), contextFingerprint = JSON.stringify(context);
      if (this.contextSent !== contextFingerprint) {
        this.contextSent = contextFingerprint;
        emit({playback_context: [context]});
      }
      const row = [i.name, i.artist, i.uri, i.cover, s.status === "playing", s.is_active === true,
        this.position(), i.duration, integer(s.volume, 0, 100), s.options?.shuffle === true, str(s.options?.repeat || "off", 20)];
      const fingerprint = JSON.stringify(row);
      if (this.sent === fingerprint) return;
      this.sent = fingerprint;
      emit({playback: [row]});
      if (navigator.mediaSession) navigator.mediaSession.playbackState = s.status === "playing" ? "playing" : s.status === "paused" ? "paused" : "none";
      if (navigator.mediaSession && typeof MediaMetadata !== "undefined" && this.mediaUri !== i.uri) {
        this.mediaUri = i.uri;
        navigator.mediaSession.metadata = new MediaMetadata({title: i.name, artist: i.artist, artwork: i.cover ? [{src: i.cover}] : []});
      }
    }
    attributeChangedCallback() {
      queueMicrotask(() => {
        const id = Number(this.getAttribute("command-id"));
        if (!id || this.last === undefined || id === this.last) return;
        this.last = id;
        if (!this.loggedIn || this.socket?.readyState !== WebSocket.OPEN) { this.error("Connect and pair the local player in Settings first."); return; }
        try { for (const frame of controlFrames(this.getAttribute("command"), this.getAttribute("argument"), this.state)) this.send(frame); }
        catch (e) { this.error(e.message); }
      });
    }
    send(frame) { if (this.socket?.readyState === WebSocket.OPEN) this.socket.send(JSON.stringify(frame)); }
    error(message) { emit({player_error: [[message]]}); }
  }
  class RangeControl extends HTMLElement {
    static observedAttributes = ["value", "max", "label"];
    connectedCallback() {
      if (this.input) return;
      const shadow = this.attachShadow({mode: "open"});
      shadow.innerHTML = '<style>:host{display:block}label{display:flex;align-items:center;gap:10px;font:12px Segoe UI,sans-serif;color:var(--muted,#626c80)}input{width:100%;min-width:40px;accent-color:var(--blue,#485ec0)}span{white-space:nowrap;min-width:36px}[data-volume-icon]{width:18px;min-width:18px;height:18px;background:currentColor;mask:var(--icon-volume) center/contain no-repeat}</style><label><span></span><input type="range" min="0"><span></span></label>';
      this.input = shadow.querySelector("input");
      this.input.addEventListener("input", () => { this.dragging = true; this.labels(Number(this.input.value)); });
      this.input.addEventListener("change", () => {
        const value = this.input.value;
        this.dragging = false;
        this.dispatchEvent(new CustomEvent("ol", {bubbles: true, composed: true, detail: {name: "change", value}}));
      });
      this.sync();
    }
    labels(value) {
      const spans = this.shadowRoot.querySelectorAll("span");
      const fmt = n => Math.floor(n / 60000) + ":" + String(Math.floor(n / 1000) % 60).padStart(2, "0");
      const time = this.getAttribute("unit") === "time";
      spans[0].textContent = time ? fmt(value) : "";
      spans[0].toggleAttribute("data-volume-icon", !time);
      spans[0].setAttribute("aria-hidden", String(!time));
      spans[1].textContent = time ? fmt(Number(this.input.max)) : value + "%";
    }
    sync() {
      if (!this.input || this.dragging) return;
      this.input.max = this.getAttribute("max") || "0";
      this.input.disabled = Number(this.input.max) === 0;
      this.input.value = this.getAttribute("value") || "0";
      this.input.setAttribute("aria-label", this.getAttribute("label") || "");
      this.labels(Number(this.input.value));
    }
    attributeChangedCallback() { this.sync(); }
  }
  customElements.define("ol-api-result", ApiResult);
  customElements.define("ol-spotify-io", SpotifyIO);
  customElements.define("ol-range", RangeControl);
})(typeof window === "undefined" ? globalThis : window);
