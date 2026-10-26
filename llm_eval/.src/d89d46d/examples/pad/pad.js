// <ol-pad strokes="x,y x,y|x,y ...">: draws the strokes, and reports each new
// one the user draws as CustomEvent("ol", {detail: {name: "stroke", value}}).
// A widget is ordinary JavaScript: ol draws the element and its attributes,
// the widget draws inside its own shadow root.
class OlPad extends HTMLElement {
  static observedAttributes = ["strokes"];
  constructor() {
    super();
    const root = this.attachShadow({ mode: "open" });
    this.canvas = document.createElement("canvas");
    this.canvas.style.cssText = "display:block;width:100%;height:420px;touch-action:none;cursor:crosshair";
    root.append(this.canvas);
    this.current = null;
    this.canvas.addEventListener("pointerdown", e => { this.current = [this.at(e)]; this.canvas.setPointerCapture(e.pointerId); });
    this.canvas.addEventListener("pointermove", e => { if (this.current) { this.current.push(this.at(e)); this.draw(); } });
    this.canvas.addEventListener("pointerup", () => {
      const pts = this.current; this.current = null;
      if (pts && pts.length > 1) {
        const value = pts.map(p => p.join(",")).join(" ").slice(0, 4000);
        this.dispatchEvent(new CustomEvent("ol", { bubbles: true, composed: true, detail: { name: "stroke", value } }));
      }
    });
    new ResizeObserver(() => this.draw()).observe(this.canvas);
  }
  at(e) {
    const r = this.canvas.getBoundingClientRect();
    return [Math.round((e.clientX - r.left) / r.width * 1000), Math.round((e.clientY - r.top) / r.height * 1000)];
  }
  attributeChangedCallback() { this.draw(); }
  draw() {
    const c = this.canvas, dpr = window.devicePixelRatio || 1;
    c.width = c.clientWidth * dpr; c.height = c.clientHeight * dpr;
    const g = c.getContext("2d");
    g.lineWidth = 3 * dpr; g.lineCap = g.lineJoin = "round"; g.strokeStyle = "#222";
    const line = pts => {
      g.beginPath();
      pts.forEach(([x, y], i) => { const X = x / 1000 * c.width, Y = y / 1000 * c.height; i ? g.lineTo(X, Y) : g.moveTo(X, Y); });
      g.stroke();
    };
    for (const s of (this.getAttribute("strokes") || "").split("|"))
      if (s) line(s.split(" ").map(p => p.split(",").map(Number)));
    if (this.current) { g.strokeStyle = "#c33"; line(this.current); }
  }
}
customElements.define("ol-pad", OlPad);
