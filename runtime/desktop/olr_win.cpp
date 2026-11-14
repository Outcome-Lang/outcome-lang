// olr_win.cpp: windows drawn by olr (ol-desktop --native), on Windows.
//
// Included by host_stubs.cpp (it uses that file's runtime handoff, message
// window and icon). The page is laid out and painted by olr.ol, a program
// ol proves; what is left here is trusted and small:
//
//   - a window, and its events (pointer, wheel, keys, typed text, size)
//     handed to OCaml as they come (ol_nw_event);
//   - drawing a display list: rectangles filled or outlined (with rounded
//     corners) and runs of text, each inside an axis-aligned clip, with
//     Direct2D;
//   - the width of a glyph in a font (sans-serif or monospace, at any weight,
//     upright or italic), with DirectWrite, which falls back to another font
//     for a character the font lacks.
//
// Coordinates are DIPs (CSS pixels): the render target takes the window's
// DPI, and mouse positions are scaled back to DIPs.

#include <d2d1.h>
#include <d2d1_1.h>
#include <d2d1effects.h>
#include <dwrite.h>
#include <dwrite_3.h>
#include <windowsx.h>
#include <cctype>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <map>
#include <thread>
#include <tuple>
#include <vector>

static const UINT OLR_PAINT = WM_APP + 21;
static const UINT OLR_POPUP = WM_APP + 22; // a select's menu (ol_nw_popup), shown once the event that asked is done

struct nwin {
  intnat wid;
  HWND hwnd = nullptr;
  ID2D1HwndRenderTarget *rt = nullptr;
  std::string ops;         // the display list it shows
  std::string shown;       // the one its target holds (drawn again only where they differ); "": none
  LPCWSTR cursor = MAKEINTRESOURCEW(32512);
  bool tracking = false;    // asked to hear when the mouse leaves
  bool maximized = false;
  std::vector<RECT> drag, nodrag; // the page's title bar, 1/100 DIP: where a press moves the window
  std::string popup;               // a menu to show (OLR_POPUP): "KIND\tKEY" then lines "* VALUE\tLABEL"
  int popup_x = 0, popup_y = 0;    // where, DIP
};

static std::map<intnat, nwin *> nwins;
static ID2D1Factory *d2d = nullptr;
static IDWriteFactory *dwf = nullptr;
static std::map<std::pair<int, int>, IDWriteTextFormat *> formats; // (font, size in 1/100 px)
// laid-out text by (format, line height in 1/100 DIP, text): drawing a run
// again does not shape it again (cleared when it grows past layouts_max)
static std::map<std::tuple<IDWriteTextFormat *, int, std::wstring>, IDWriteTextLayout *> layouts;
static const size_t layouts_max = 8192;
static std::wstring sans = L"Segoe UI", mono = L"Consolas", icons = L"Segoe MDL2 Assets";

static nwin *nwin_of(intnat wid) {
  auto it = nwins.find(wid);
  return it == nwins.end() ? nullptr : it->second;
}

static nwin *nwin_by_hwnd(HWND h) {
  for (auto &kv : nwins)
    if (kv.second->hwnd == h) return kv.second;
  return nullptr;
}

static bool has_family(const wchar_t *name) {
  IDWriteFontCollection *fc = nullptr;
  if (FAILED(dwf->GetSystemFontCollection(&fc, FALSE)) || !fc) return false;
  UINT32 i;
  BOOL exists = FALSE;
  fc->FindFamilyName(name, &i, &exists);
  fc->Release();
  return exists;
}

// The GPU's driver made ready on another thread while the first page is
// worked out: the first window's render target would load it (most of the
// 140 ms its first draw took). The device is kept, so the driver stays.
static void warm_gpu() {
  std::thread([] {
    HMODULE m = LoadLibraryW(L"d3d11.dll");
    if (!m) return;
    typedef HRESULT(WINAPI * create_t)(void *, int, HMODULE, UINT, const void *, UINT, UINT, void **, void *, void **);
    auto create = (create_t)(void *)GetProcAddress(m, "D3D11CreateDevice");
    static void *dev = nullptr;
    // hardware driver (1), with BGRA surfaces as Direct2D's (0x20), SDK version 7
    if (create) create(nullptr, 1, nullptr, 0x20, nullptr, 0, 7, &dev, nullptr, nullptr);
  }).detach();
}

static void ensure_d2d() {
  if (d2d) return;
  warm_gpu();
  D2D1CreateFactory(D2D1_FACTORY_TYPE_SINGLE_THREADED, &d2d);
  DWriteCreateFactory(DWRITE_FACTORY_TYPE_SHARED, __uuidof(IDWriteFactory), (IUnknown **)&dwf);
  if (has_family(L"Segoe UI Variable Text")) sans = L"Segoe UI Variable Text";
  if (has_family(L"Cascadia Mono")) mono = L"Cascadia Mono";
  if (has_family(L"Segoe Fluent Icons")) icons = L"Segoe Fluent Icons";
}

// The weight a browser draws for a weight asked for, of the faces the
// system lists (Segoe UI Variable's and Cascadia Mono's named instances: 200
// (mono), 300, 350, 400, 600, 700): the nearest, the heavier of two as near
// (DirectWrite's matching, as Chromium's on Windows: 620 is 600, 650 is 700)
static int css_weight(int w, bool mono) {
  static const int sans_w[] = {300, 350, 400, 600, 700}, mono_w[] = {200, 300, 350, 400, 600, 700};
  const int *ws = mono ? mono_w : sans_w;
  int n = mono ? 6 : 5, best = ws[0];
  for (int i = 0; i < n; i++) if (abs(ws[i] - w) <= abs(best - w)) best = ws[i];
  return best;
}

// font 0 sans, 1 sans bold, 2 mono, 3 mono bold; 4 the icon font; from
// 1000: 1000 + weight * 4 + 2 if italic + 1 if monospace (olr's font_id)
static IDWriteTextFormat *format(int font, int size100) {
  auto key = std::make_pair(font, size100);
  auto it = formats.find(key);
  if (it != formats.end()) return it->second;
  IDWriteTextFormat *f = nullptr;
  bool icon = font == 4, ital = false, mon;
  int wt;
  if (font >= 1000) {
    int v = font - 1000;
    mon = (v & 1) != 0;
    ital = (v & 2) != 0;
    wt = v >> 2;
  } else {
    mon = font == 2 || font == 3;
    wt = (font == 1 || font == 3) ? 600 : 400;
  }
  const wchar_t *fam = icon ? icons.c_str() : mon ? mono.c_str() : sans.c_str();
  if (!icon) wt = css_weight(wt, mon);
  // the weight exactly (a variable font's weight axis: Segoe UI Variable,
  // Cascadia Mono), as a browser draws it; italic as the font's own style
  if (!icon && !ital) {
    IDWriteFactory6 *f6 = nullptr;
    if (SUCCEEDED(dwf->QueryInterface(__uuidof(IDWriteFactory6), (void **)&f6)) && f6) {
      DWRITE_FONT_AXIS_VALUE ax[1] = {{DWRITE_FONT_AXIS_TAG_WEIGHT, (FLOAT)wt}};
      IDWriteTextFormat3 *f3 = nullptr;
      if (SUCCEEDED(f6->CreateTextFormat(fam, nullptr, ax, 1, size100 / 100.0f, L"en-us", &f3)) && f3) f = f3;
      f6->Release();
    }
  }
  if (!f)
    dwf->CreateTextFormat(fam, nullptr, (DWRITE_FONT_WEIGHT)wt, ital ? DWRITE_FONT_STYLE_ITALIC : DWRITE_FONT_STYLE_NORMAL,
                          DWRITE_FONT_STRETCH_NORMAL, size100 / 100.0f, L"en-us", &f);
  if (f) {
    f->SetWordWrapping(DWRITE_WORD_WRAPPING_NO_WRAP);
    f->SetParagraphAlignment(DWRITE_PARAGRAPH_ALIGNMENT_CENTER);
  }
  formats[key] = f;
  return f;
}

static std::wstring wide_of(const std::string &s) {
  if (s.empty()) return std::wstring();
  int n = MultiByteToWideChar(CP_UTF8, 0, s.data(), (int)s.size(), nullptr, 0);
  std::wstring w(n, L'\0');
  MultiByteToWideChar(CP_UTF8, 0, s.data(), (int)s.size(), &w[0], n);
  return w;
}

static std::string utf8_of(const wchar_t *w, int n) {
  int m = WideCharToMultiByte(CP_UTF8, 0, w, n, nullptr, 0, nullptr, nullptr);
  std::string s(m, '\0');
  WideCharToMultiByte(CP_UTF8, 0, w, n, &s[0], m, nullptr, nullptr);
  return s;
}

// a CSS escape glyph ("\E921") as its character; anything else as it is
static std::wstring decode_escapes(const std::string &s) {
  std::wstring out;
  std::wstring w = wide_of(s);
  for (size_t i = 0; i < w.size(); i++) {
    if (w[i] == L'\\' && i + 1 < w.size() && iswxdigit(w[i + 1])) {
      unsigned cp = 0;
      size_t j = i + 1;
      while (j < w.size() && j < i + 7 && iswxdigit(w[j])) cp = cp * 16 + (iswdigit(w[j]) ? w[j] - L'0' : (towlower(w[j]) - L'a' + 10)), j++;
      if (j < w.size() && w[j] == L' ') j++;
      if (cp >= 0x10000) {
        cp -= 0x10000;
        out += (wchar_t)(0xD800 + (cp >> 10));
        out += (wchar_t)(0xDC00 + (cp & 0x3FF));
      } else
        out += (wchar_t)cp;
      i = j - 1;
    } else
      out += w[i];
  }
  return out;
}

static bool private_use(const std::wstring &w) { return !w.empty() && w[0] >= 0xE000 && w[0] <= 0xF8FF; }

// a glyph's advance in a font, in 1/1000 em
extern "C" value ol_nw_measure(value font, value glyph) {
  ensure_d2d();
  std::wstring w = decode_escapes(std::string(String_val(glyph), caml_string_length(glyph)));
  int f = private_use(w) ? 4 : Int_val(font);
  IDWriteTextFormat *fmt = format(f, 100000); // 1000 px: an em is 1000
  int adv = 500;
  IDWriteTextLayout *lay = nullptr;
  if (fmt && SUCCEEDED(dwf->CreateTextLayout(w.c_str(), (UINT32)w.size(), fmt, 1e6f, 2000.f, &lay)) && lay) {
    DWRITE_TEXT_METRICS m;
    if (SUCCEEDED(lay->GetMetrics(&m))) adv = (int)(m.widthIncludingTrailingWhitespace + 0.5f);
    lay->Release();
  }
  return Val_int(adv);
}

// ---------- the display list ----------
//
// One operation per line, numbers in 1/100 px (colors as alpha * 2^24 +
// rgb), already in paint order:
//   F x y w h color radius cx0 cy0 cx1 cy1          fill a rectangle
//   S x y w h width color radius cx0 cy0 cx1 cy1    outline one
//   T x y lh font size color esc cx0 cy0 cx1 cy1 n:text   a run of text, n bytes
//   U x y lh font size color esc cx0 cy0 cx1 cy1 ls gray n:text   the same, letters ls apart, grayscale
//   D x y w h width color radius style cx0 cy0 cx1 cy1  outline one, dashed (1) or dotted (2)
//   I x y w h color cx0 cy0 cx1 cy1 n:src                an icon: an SVG data URL in one color
//   B x y w h radius blur color cx0 cy0 cx1 cy1          a shadow: the rectangle, its edge blurred
//   K x y w h radius blur cx0 cy0 cx1 cy1                what is drawn there so far, blurred
//   G x y w h radius kind a gx gy opacity cx0 cy0 cx1 cy1 n:stops   fill with a gradient
//     (kind 0 linear, a its angle in 1/100 degree; 1 radial at (gx, gy), in
//     1/100 % of the box, a 1 for a circle; stops "pos:color;", pos in 1/100 %
//     or -1, opacity in %)

struct rd {
  const std::string &s;
  size_t i = 0;
  explicit rd(const std::string &s) : s(s) {}
  bool more() { while (i < s.size() && (s[i] == ' ' || s[i] == '\n')) i++; return i < s.size(); }
  long long num() {
    while (i < s.size() && s[i] == ' ') i++;
    bool neg = false;
    if (i < s.size() && s[i] == '-') neg = true, i++;
    long long v = 0;
    while (i < s.size() && s[i] >= '0' && s[i] <= '9') v = v * 10 + (s[i++] - '0');
    return neg ? -v : v;
  }
  char op() { while (i < s.size() && (s[i] == ' ' || s[i] == '\n')) i++; return i < s.size() ? s[i++] : 0; }
  std::string text() {
    long long n = num();
    if (i < s.size() && s[i] == ':') i++;
    std::string t = s.substr(i, (size_t)n);
    i += (size_t)n;
    return t;
  }
};

static D2D1_COLOR_F color_of(long long c) {
  return D2D1::ColorF(((c >> 16) & 255) / 255.f, ((c >> 8) & 255) / 255.f, (c & 255) / 255.f, ((c >> 24) & 255) / 255.f);
}

// a run's layout in a box as wide as it needs and lh high (as DrawText lays it)
static IDWriteTextLayout *text_layout(IDWriteTextFormat *fmt, float lh, const std::wstring &wt, int ls100 = 0) {
  auto key = std::make_tuple(fmt, (int)(lh * 100.f + 0.5f) * 4096 + ls100, wt);
  auto it = layouts.find(key);
  if (it != layouts.end()) return it->second;
  if (layouts.size() >= layouts_max) {
    for (auto &e : layouts)
      if (e.second) e.second->Release();
    layouts.clear();
  }
  IDWriteTextLayout *lay = nullptr;
  if (FAILED(dwf->CreateTextLayout(wt.c_str(), (UINT32)wt.size(), fmt, 100000.f, lh, &lay))) lay = nullptr;
  // letter spacing: after each character, as olr laid the run out
  IDWriteTextLayout1 *l1 = nullptr;
  if (lay && ls100 != 0 && SUCCEEDED(lay->QueryInterface(__uuidof(IDWriteTextLayout1), (void **)&l1)) && l1) {
    DWRITE_TEXT_RANGE all = {0, (UINT32)wt.size()};
    l1->SetCharacterSpacing(0.f, ls100 / 100.f, 0.f, all);
    l1->Release();
  }
  layouts[key] = lay;
  return lay;
}

// a gradient's brush for the box (x, y, w, h): its stops ("pos:color;", pos
// in 1/100 % or -1: spread evenly between the stops around it, as CSS does)
static ID2D1Brush *gradient_brush(ID2D1RenderTarget *rt, const std::string &st, int kind, long long a, long long gx,
                                  long long gy, long long op, float x, float y, float w, float h) {
  std::vector<std::pair<float, long long>> stops;
  rd sr(st);
  while (sr.more()) {
    long long pos = sr.num();
    if (sr.i < st.size() && st[sr.i] == ':') sr.i++;
    long long c = sr.num();
    if (sr.i < st.size() && st[sr.i] == ';') sr.i++;
    stops.push_back(std::make_pair(pos < 0 ? -1.f : pos / 10000.f, c));
  }
  size_t n = stops.size();
  if (n < 2) return nullptr;
  if (stops[0].first < 0) stops[0].first = 0;
  if (stops[n - 1].first < 0) stops[n - 1].first = 1;
  for (size_t i = 1; i + 1 < n; i++)
    if (stops[i].first < 0) {
      size_t j = i;
      while (stops[j].first < 0) j++;
      float p0 = stops[i - 1].first, p1 = stops[j].first;
      for (size_t k = i; k < j; k++) stops[k].first = p0 + (p1 - p0) * (float)(k - i + 1) / (float)(j - i + 1);
    }
  std::vector<D2D1_GRADIENT_STOP> gs;
  float last = 0;
  for (auto &s : stops) {
    D2D1_COLOR_F c = color_of(s.second);
    c.a *= op / 100.f;
    // (transparent is transparent black: premultiplied, as a browser blends it,
    // it takes the color of its neighbour)
    last = s.first < last ? last : s.first;
    gs.push_back(D2D1::GradientStop(last, c));
  }
  for (size_t i = 0; i < gs.size(); i++)
    if (gs[i].color.a == 0) {
      const D2D1_GRADIENT_STOP *nb = i > 0 ? &gs[i - 1] : (i + 1 < gs.size() ? &gs[i + 1] : nullptr);
      if (nb) { gs[i].color.r = nb->color.r; gs[i].color.g = nb->color.g; gs[i].color.b = nb->color.b; }
    }
  ID2D1GradientStopCollection *col = nullptr;
  if (FAILED(rt->CreateGradientStopCollection(gs.data(), (UINT32)gs.size(), &col)) || !col) return nullptr;
  ID2D1Brush *b = nullptr;
  if (kind == 0) {
    // CSS: the gradient line through the center at the angle, as long as the
    // box's extent along it
    float t = a / 100.f * 3.14159265f / 180.f;
    float dx = sinf(t), dy = -cosf(t);
    float len = fabsf(w * dx) + fabsf(h * dy);
    float cx = x + w / 2, cy = y + h / 2;
    ID2D1LinearGradientBrush *lb = nullptr;
    rt->CreateLinearGradientBrush(
        D2D1::LinearGradientBrushProperties(D2D1::Point2F(cx - dx * len / 2, cy - dy * len / 2), D2D1::Point2F(cx + dx * len / 2, cy + dy * len / 2)),
        col, &lb);
    b = lb;
  } else {
    // to the farthest corner: a circle's radius is its distance; an
    // ellipse keeps the box's sides' ratio (sqrt 2 times the farthest sides)
    float cx = x + w * gx / 10000.f, cy = y + h * gy / 10000.f;
    float fx = fmaxf(fabsf(cx - x), fabsf(x + w - cx)), fy = fmaxf(fabsf(cy - y), fabsf(y + h - cy));
    float rx, ry;
    if (a == 1) rx = ry = sqrtf(fx * fx + fy * fy);
    else rx = fx * 1.41421356f, ry = fy * 1.41421356f;
    ID2D1RadialGradientBrush *rb = nullptr;
    rt->CreateRadialGradientBrush(D2D1::RadialGradientBrushProperties(D2D1::Point2F(cx, cy), D2D1::Point2F(0, 0), rx, ry), col, &rb);
    b = rb;
  }
  col->Release();
  return b;
}

// ---------- icons: SVG images, as masks ----------
//
// The images pages use as masks (CSS mask: url("data:image/svg+xml,...")):
// line drawings in one color. What is drawn of one: its shapes (path, rect,
// circle, ellipse, line, polyline, polygon, in g groups), filled and stroked
// as their attributes or their parents' say (fill, stroke, stroke-width,
// stroke-linecap, stroke-linejoin), in the mask's color, scaled to fit the
// box (its viewBox, "contain", centered). Each image is parsed once.

struct svg_shape {
  ID2D1Geometry *g;
  bool fill, stroke;
  float width;
  ID2D1StrokeStyle *style;
};

struct svg_image {
  float vx = 0, vy = 0, vw = 24, vh = 24;
  std::vector<svg_shape> shapes;
};

static std::map<std::string, svg_image *> svg_images;

// %XX escapes undone (a data URL's text)
static std::string url_decode(const std::string &s) {
  std::string o;
  for (size_t i = 0; i < s.size(); i++) {
    if (s[i] == '%' && i + 2 < s.size() && isxdigit((unsigned char)s[i + 1]) && isxdigit((unsigned char)s[i + 2])) {
      o += (char)strtol(s.substr(i + 1, 2).c_str(), nullptr, 16);
      i += 2;
    } else
      o += s[i];
  }
  return o;
}

// numbers in SVG syntax: "1.4-1.4", ".5.5", "1e-3"
struct svg_nums {
  const std::string &s;
  size_t i;
  svg_nums(const std::string &s, size_t i = 0) : s(s), i(i) {}
  void skip() { while (i < s.size() && (isspace((unsigned char)s[i]) || s[i] == ',')) i++; }
  bool more() { skip(); return i < s.size() && (isdigit((unsigned char)s[i]) || s[i] == '-' || s[i] == '+' || s[i] == '.'); }
  float num() {
    skip();
    size_t j = i;
    if (j < s.size() && (s[j] == '-' || s[j] == '+')) j++;
    bool dot = false;
    while (j < s.size() && (isdigit((unsigned char)s[j]) || (s[j] == '.' && !dot))) { if (s[j] == '.') dot = true; j++; }
    if (j < s.size() && (s[j] == 'e' || s[j] == 'E')) {
      size_t k = j + 1;
      if (k < s.size() && (s[k] == '-' || s[k] == '+')) k++;
      if (k < s.size() && isdigit((unsigned char)s[k])) { j = k; while (j < s.size() && isdigit((unsigned char)s[j])) j++; }
    }
    float v = j > i ? strtof(s.substr(i, j - i).c_str(), nullptr) : 0.f;
    i = j;
    return v;
  }
  // an arc's flag: one digit, which may run into what follows ("011")
  bool flag() { skip(); bool f = i < s.size() && s[i] == '1'; if (i < s.size()) i++; return f; }
};

// a path's d as a geometry
static ID2D1Geometry *svg_path(const std::string &d) {
  ID2D1PathGeometry *pg = nullptr;
  if (FAILED(d2d->CreatePathGeometry(&pg)) || !pg) return nullptr;
  ID2D1GeometrySink *sk = nullptr;
  if (FAILED(pg->Open(&sk)) || !sk) { pg->Release(); return nullptr; }
  svg_nums n(d);
  float cx = 0, cy = 0, sx = 0, sy = 0, lcx = 0, lcy = 0; // current, subpath start, last control
  bool open = false;
  char cmd = 0, prev = 0;
  auto start = [&](float x, float y) {
    if (open) sk->EndFigure(D2D1_FIGURE_END_OPEN);
    sk->BeginFigure(D2D1::Point2F(x, y), D2D1_FIGURE_BEGIN_FILLED);
    open = true;
    cx = sx = x, cy = sy = y;
  };
  auto ensure = [&]() { if (!open) start(cx, cy); };
  while (true) {
    n.skip();
    if (n.i >= d.size()) break;
    char c = d[n.i];
    if (isalpha((unsigned char)c)) { cmd = c; n.i++; }
    else if (!n.more()) { n.i++; continue; }
    else if (cmd == 'M') cmd = 'L';
    else if (cmd == 'm') cmd = 'l';
    bool rel = islower((unsigned char)cmd) != 0;
    float ox = rel ? cx : 0, oy = rel ? cy : 0;
    switch (toupper((unsigned char)cmd)) {
    case 'M': { float x = n.num() + ox, y = n.num() + oy; start(x, y); break; }
    case 'L': { float x = n.num() + ox, y = n.num() + oy; ensure(); sk->AddLine(D2D1::Point2F(x, y)); cx = x, cy = y; break; }
    case 'H': { float x = n.num() + ox; ensure(); sk->AddLine(D2D1::Point2F(x, cy)); cx = x; break; }
    case 'V': { float y = n.num() + oy; ensure(); sk->AddLine(D2D1::Point2F(cx, y)); cy = y; break; }
    case 'C': {
      float x1 = n.num() + ox, y1 = n.num() + oy, x2 = n.num() + ox, y2 = n.num() + oy, x = n.num() + ox, y = n.num() + oy;
      ensure();
      sk->AddBezier(D2D1::BezierSegment(D2D1::Point2F(x1, y1), D2D1::Point2F(x2, y2), D2D1::Point2F(x, y)));
      lcx = x2, lcy = y2, cx = x, cy = y;
      break;
    }
    case 'S': {
      bool after = strchr("CcSs", prev) != nullptr;
      float x1 = after ? 2 * cx - lcx : cx, y1 = after ? 2 * cy - lcy : cy;
      float x2 = n.num() + ox, y2 = n.num() + oy, x = n.num() + ox, y = n.num() + oy;
      ensure();
      sk->AddBezier(D2D1::BezierSegment(D2D1::Point2F(x1, y1), D2D1::Point2F(x2, y2), D2D1::Point2F(x, y)));
      lcx = x2, lcy = y2, cx = x, cy = y;
      break;
    }
    case 'Q': {
      float x1 = n.num() + ox, y1 = n.num() + oy, x = n.num() + ox, y = n.num() + oy;
      ensure();
      sk->AddQuadraticBezier(D2D1::QuadraticBezierSegment(D2D1::Point2F(x1, y1), D2D1::Point2F(x, y)));
      lcx = x1, lcy = y1, cx = x, cy = y;
      break;
    }
    case 'T': {
      bool after = strchr("QqTt", prev) != nullptr;
      float x1 = after ? 2 * cx - lcx : cx, y1 = after ? 2 * cy - lcy : cy;
      float x = n.num() + ox, y = n.num() + oy;
      ensure();
      sk->AddQuadraticBezier(D2D1::QuadraticBezierSegment(D2D1::Point2F(x1, y1), D2D1::Point2F(x, y)));
      lcx = x1, lcy = y1, cx = x, cy = y;
      break;
    }
    case 'A': {
      float rx = fabsf(n.num()), ry = fabsf(n.num()), rot = n.num();
      bool large = n.flag(), sweep = n.flag();
      float x = n.num() + ox, y = n.num() + oy;
      ensure();
      if (rx == 0 || ry == 0) sk->AddLine(D2D1::Point2F(x, y));
      else
        sk->AddArc(D2D1::ArcSegment(D2D1::Point2F(x, y), D2D1::SizeF(rx, ry), rot,
                                    sweep ? D2D1_SWEEP_DIRECTION_CLOCKWISE : D2D1_SWEEP_DIRECTION_COUNTER_CLOCKWISE,
                                    large ? D2D1_ARC_SIZE_LARGE : D2D1_ARC_SIZE_SMALL));
      cx = x, cy = y;
      break;
    }
    case 'Z':
      if (open) sk->EndFigure(D2D1_FIGURE_END_CLOSED);
      open = false;
      cx = sx, cy = sy;
      break;
    default: n.i++; break;
    }
    prev = cmd;
    if (toupper((unsigned char)cmd) == 'Z') cmd = 0;
  }
  if (open) sk->EndFigure(D2D1_FIGURE_END_OPEN);
  sk->Close();
  sk->Release();
  return pg;
}

// an element's attribute (name='v' or name="v"), or d
static std::string svg_attr(const std::string &tag, const char *name, const std::string &d) {
  std::string key = std::string(" ") + name + "=";
  size_t p = 0;
  while ((p = tag.find(key, p)) != std::string::npos) {
    size_t q = p + key.size();
    if (q < tag.size() && (tag[q] == '"' || tag[q] == '\'')) {
      size_t e = tag.find(tag[q], q + 1);
      if (e != std::string::npos) return tag.substr(q + 1, e - q - 1);
    }
    p = q;
  }
  return d;
}

static float svg_f(const std::string &tag, const char *name, float d) {
  std::string v = svg_attr(tag, name, "");
  return v.empty() ? d : strtof(v.c_str(), nullptr);
}

struct svg_paint {
  std::string fill = "black", stroke = "none", cap = "butt", join = "miter";
  float width = 1;
};

static svg_paint svg_inherit(const svg_paint &p, const std::string &tag) {
  svg_paint q = p;
  q.fill = svg_attr(tag, "fill", q.fill);
  q.stroke = svg_attr(tag, "stroke", q.stroke);
  q.cap = svg_attr(tag, "stroke-linecap", q.cap);
  q.join = svg_attr(tag, "stroke-linejoin", q.join);
  q.width = svg_f(tag, "stroke-width", q.width);
  return q;
}

static ID2D1StrokeStyle *svg_style(const std::string &cap, const std::string &join) {
  static std::map<std::string, ID2D1StrokeStyle *> styles;
  std::string key = cap + "/" + join;
  auto it = styles.find(key);
  if (it != styles.end()) return it->second;
  D2D1_CAP_STYLE c = cap == "round" ? D2D1_CAP_STYLE_ROUND : cap == "square" ? D2D1_CAP_STYLE_SQUARE : D2D1_CAP_STYLE_FLAT;
  D2D1_LINE_JOIN j = join == "round" ? D2D1_LINE_JOIN_ROUND : join == "bevel" ? D2D1_LINE_JOIN_BEVEL : D2D1_LINE_JOIN_MITER_OR_BEVEL;
  ID2D1StrokeStyle *s = nullptr;
  d2d->CreateStrokeStyle(D2D1::StrokeStyleProperties(c, c, c, j, 4.f, D2D1_DASH_STYLE_SOLID, 0.f), nullptr, 0, &s);
  styles[key] = s;
  return s;
}

static ID2D1Geometry *svg_points(const std::string &pts, bool close) {
  svg_nums n(pts);
  std::string d;
  bool first = true;
  while (n.more()) {
    float x = n.num(), y = n.num();
    d += (first ? "M" : "L") + std::to_string(x) + " " + std::to_string(y) + " ";
    first = false;
  }
  if (close) d += "Z";
  return d.empty() ? nullptr : svg_path(d);
}

static svg_image *svg_parse(const std::string &src) {
  auto it = svg_images.find(src);
  if (it != svg_images.end()) return it->second;
  svg_image *im = new svg_image();
  svg_images[src] = im;
  size_t comma = src.find(',');
  if (comma == std::string::npos || src.find(";base64") < comma) return im;
  std::string x = url_decode(src.substr(comma + 1));
  std::vector<svg_paint> stack;
  svg_paint cur;
  size_t p = 0;
  while ((p = x.find('<', p)) != std::string::npos) {
    size_t e = x.find('>', p);
    if (e == std::string::npos) break;
    std::string tag = x.substr(p + 1, e - p - 1);
    p = e + 1;
    if (tag.empty() || tag[0] == '?' || tag[0] == '!') continue;
    if (tag[0] == '/') {
      if (!stack.empty()) { cur = stack.back(); stack.pop_back(); }
      continue;
    }
    bool self_closing = tag.back() == '/';
    if (self_closing) tag.pop_back();
    for (auto &ch : tag) if (ch == '\n' || ch == '\t' || ch == '\r') ch = ' ';
    std::string name = tag.substr(0, tag.find(' '));
    tag = " " + tag.substr(name.size()) + " ";
    svg_paint here = svg_inherit(cur, tag);
    if (name == "svg") {
      std::string vb = svg_attr(tag, "viewBox", "");
      if (!vb.empty()) {
        svg_nums n(vb);
        im->vx = n.num(), im->vy = n.num(), im->vw = n.num(), im->vh = n.num();
      } else {
        im->vw = svg_f(tag, "width", 24), im->vh = svg_f(tag, "height", 24);
      }
    }
    ID2D1Geometry *g = nullptr;
    if (name == "path") g = svg_path(svg_attr(tag, "d", ""));
    else if (name == "rect") {
      float rx = svg_f(tag, "rx", -1), ry = svg_f(tag, "ry", -1);
      if (rx < 0) rx = ry < 0 ? 0 : ry;
      if (ry < 0) ry = rx;
      D2D1_RECT_F r = D2D1::RectF(svg_f(tag, "x", 0), svg_f(tag, "y", 0), svg_f(tag, "x", 0) + svg_f(tag, "width", 0),
                                  svg_f(tag, "y", 0) + svg_f(tag, "height", 0));
      ID2D1RoundedRectangleGeometry *rg = nullptr;
      d2d->CreateRoundedRectangleGeometry(D2D1::RoundedRect(r, rx, ry), &rg);
      g = rg;
    } else if (name == "circle" || name == "ellipse") {
      float r = svg_f(tag, "r", 0);
      ID2D1EllipseGeometry *eg = nullptr;
      d2d->CreateEllipseGeometry(D2D1::Ellipse(D2D1::Point2F(svg_f(tag, "cx", 0), svg_f(tag, "cy", 0)),
                                               name == "circle" ? r : svg_f(tag, "rx", 0), name == "circle" ? r : svg_f(tag, "ry", 0)),
                                 &eg);
      g = eg;
    } else if (name == "line") {
      g = svg_path("M" + std::to_string(svg_f(tag, "x1", 0)) + " " + std::to_string(svg_f(tag, "y1", 0)) + "L" +
                   std::to_string(svg_f(tag, "x2", 0)) + " " + std::to_string(svg_f(tag, "y2", 0)));
    } else if (name == "polyline" || name == "polygon")
      g = svg_points(svg_attr(tag, "points", ""), name == "polygon");
    if (g) {
      // a line has nothing to fill
      bool fill = here.fill != "none" && name != "line" && name != "polyline";
      bool stroke = here.stroke != "none" && here.width > 0;
      im->shapes.push_back({g, fill, stroke, here.width, svg_style(here.cap, here.join)});
    }
    if (!self_closing && name != "path" && name != "rect" && name != "circle" && name != "ellipse" && name != "line" &&
        name != "polyline" && name != "polygon") {
      stack.push_back(cur);
      cur = here;
    } else if (!self_closing) {
      stack.push_back(cur);
    }
  }
  return im;
}

// an icon: the image in color c, fit in (x, y, w, h)
static void draw_icon(ID2D1RenderTarget *rt, ID2D1SolidColorBrush *br, const std::string &src, float x, float y, float w,
                      float h, long long c) {
  svg_image *im = svg_parse(src);
  if (im->shapes.empty() || im->vw <= 0 || im->vh <= 0) return;
  float s = fminf(w / im->vw, h / im->vh);
  float ox = x + (w - im->vw * s) / 2 - im->vx * s, oy = y + (h - im->vh * s) / 2 - im->vy * s;
  D2D1_MATRIX_3X2_F old;
  rt->GetTransform(&old);
  rt->SetTransform(D2D1::Matrix3x2F::Scale(s, s) * D2D1::Matrix3x2F::Translation(ox, oy) * old);
  br->SetColor(color_of(c));
  for (auto &sh : im->shapes) {
    if (sh.fill) rt->FillGeometry(sh.g, br);
    if (sh.stroke) rt->DrawGeometry(sh.g, br, sh.width, sh.style);
  }
  rt->SetTransform(old);
}

// text's gamma, contrast and ClearType level (OLR_TEXT=g,c,l to try others)
static IDWriteRenderingParams *text_params() {
  static IDWriteRenderingParams *tp = nullptr;
  static bool made = false;
  if (!made) {
    made = true;
    const char *e = getenv("OLR_TEXT");
    float g = 1.8f, c = 0.5f, l = 1.0f;
    int m = (int)DWRITE_RENDERING_MODE_NATURAL_SYMMETRIC;
    if (e) sscanf(e, "%f,%f,%f,%d", &g, &c, &l, &m);
    if (e) dwf->CreateCustomRenderingParams(g, c, l, DWRITE_PIXEL_GEOMETRY_RGB, (DWRITE_RENDERING_MODE)m, &tp);
  }
  return tp;
}

// A box's edges at whole device pixels, as a browser paints boxes (its
// layout's fractions would blur them): each edge rounded on its own
static void snap(ID2D1RenderTarget *rt, float &x, float &y, float &w, float &h) {
  float dx, dy;
  rt->GetDpi(&dx, &dy);
  float sx = dx / 96.f, sy = dy / 96.f;
  float x0 = roundf(x * sx) / sx, y0 = roundf(y * sy) / sy;
  float x1 = roundf((x + w) * sx) / sx, y1 = roundf((y + h) * sy) / sy;
  x = x0, y = y0, w = x1 - x0, h = y1 - y0;
}

// ---------- damage: where a display list differs from the last ----------

// an op of a display list: where its text is, and what of the window it can
// paint (its shape, a little grown for snapping, blur and glyphs past their
// line, within its clip)
struct opspan {
  size_t a, b;
  D2D1_RECT_F r;
};

static D2D1_RECT_F meet(D2D1_RECT_F a, D2D1_RECT_F b) {
  return D2D1::RectF(fmaxf(a.left, b.left), fmaxf(a.top, b.top), fminf(a.right, b.right), fminf(a.bottom, b.bottom));
}
static bool empty_rect(D2D1_RECT_F a) { return a.right <= a.left || a.bottom <= a.top; }
static D2D1_RECT_F join_rect(D2D1_RECT_F a, D2D1_RECT_F b) {
  if (empty_rect(a)) return b;
  if (empty_rect(b)) return a;
  return D2D1::RectF(fminf(a.left, b.left), fminf(a.top, b.top), fmaxf(a.right, b.right), fmaxf(a.bottom, b.bottom));
}

// the ops of a display list (false: one it does not know)
static bool scan_ops(const std::string &ops, std::vector<opspan> &out) {
  rd r(ops);
  while (r.more()) {
    size_t a = r.i;
    char k = r.op();
    float x = 0, y = 0, w = 0, h = 0, grow = 2;
    auto clip = [&]() {
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      return D2D1::RectF(c0, c1, c2, c3);
    };
    auto box = [&]() { x = r.num() / 100.f, y = r.num() / 100.f, w = r.num() / 100.f, h = r.num() / 100.f; };
    D2D1_RECT_F c;
    if (k == 'F' || k == 'S') {
      box();
      if (k == 'S') r.num();
      r.num(), r.num();
      c = clip();
    } else if (k == 'D') {
      box();
      r.num(), r.num(), r.num(), r.num();
      c = clip();
    } else if (k == 'K') {
      box();
      r.num(), r.num();
      c = clip();
    } else if (k == 'B') {
      box();
      r.num();
      grow += r.num() / 100.f;
      r.num();
      c = clip();
    } else if (k == 'I') {
      box();
      r.num();
      c = clip();
      r.text();
    } else if (k == 'G') {
      box();
      r.num(), r.num(), r.num(), r.num(), r.num(), r.num();
      c = clip();
      r.text();
    } else if (k == 'T' || k == 'U') {
      x = r.num() / 100.f, y = r.num() / 100.f;
      float lh = r.num() / 100.f;
      r.num(), r.num(), r.num(), r.num();
      c = clip();
      if (k == 'U') r.num(), r.num();
      r.text();
      // (as wide as its clip lets it be; glyphs may pass their line)
      w = c.right - x, h = lh;
      grow = lh / 2 + 2;
    } else
      return false;
    out.push_back({a, r.i, meet(D2D1::RectF(x - grow, y - grow, x + w + grow, y + h + grow), c)});
  }
  return true;
}

// where the new list paints otherwise than the old: the ops of each that the
// other does not have in the same order (passed over by matching them in
// order, looking a little ahead in each where they part), and a backdrop blur
// any of them touches (an empty rect: nowhere)
static void damage_of(const std::string &olds, const std::vector<opspan> &o, const std::string &news,
                      const std::vector<opspan> &n, D2D1_RECT_F &d) {
  auto same = [&](const opspan &a, const opspan &b) {
    return a.b - a.a == b.b - b.a && olds.compare(a.a, a.b - a.a, news, b.a, b.b - b.a) == 0;
  };
  d = D2D1::RectF(0, 0, 0, 0);
  auto lost = [&](const opspan &s) { d = join_rect(d, s.r); };
  const size_t ahead = 64;
  size_t i = 0, j = 0;
  while (i < o.size() && j < n.size()) {
    if (same(o[i], n[j])) {
      i++, j++;
      continue;
    }
    size_t k = 1;
    for (; k <= ahead; k++) {
      if (j + k < n.size() && same(o[i], n[j + k])) {
        for (size_t m = j; m < j + k; m++) lost(n[m]);
        j += k;
        break;
      }
      if (i + k < o.size() && same(o[i + k], n[j])) {
        for (size_t m = i; m < i + k; m++) lost(o[m]);
        i += k;
        break;
      }
    }
    if (k > ahead) {
      lost(o[i++]);
      lost(n[j++]);
    }
  }
  for (; i < o.size(); i++) lost(o[i]);
  for (; j < n.size(); j++) lost(n[j]);
  // a backdrop blur reads what is under it: drawn again whole, if at all
  for (const opspan &s : n)
    if (news[s.a] == 'K' && !empty_rect(meet(s.r, d))) d = join_rect(d, s.r);
}

static HRESULT draw_ops(ID2D1RenderTarget *rt, const std::string &ops, const D2D1_RECT_F *dmg = nullptr,
                        const std::vector<opspan> *spans = nullptr) {
  rt->BeginDraw();
  if (IDWriteRenderingParams *tp = text_params()) rt->SetTextRenderingParams(tp);
  rt->SetTransform(D2D1::Matrix3x2F::Identity());
  // (only the damage: the target keeps the rest)
  if (dmg) rt->PushAxisAlignedClip(*dmg, D2D1_ANTIALIAS_MODE_ALIASED);
  rt->Clear(D2D1::ColorF(1, 1, 1, 1));
  ID2D1SolidColorBrush *br = nullptr;
  rt->CreateSolidColorBrush(D2D1::ColorF(0, 0, 0, 1), &br);
  rd r(ops);
  size_t at = 0;
  while (br && r.more()) {
    if (dmg && spans) {
      // an op outside the damage is passed over
      while (at < spans->size() && (*spans)[at].a < r.i) at++;
      if (at < spans->size() && (*spans)[at].a == r.i && empty_rect(meet((*spans)[at].r, *dmg))) {
        r.i = (*spans)[at].b;
        continue;
      }
    }
    char k = r.op();
    if (k == 'F' || k == 'S') {
      float x = r.num() / 100.f, y = r.num() / 100.f, ww = r.num() / 100.f, hh = r.num() / 100.f;
      snap(rt, x, y, ww, hh);
      float sw = k == 'S' ? r.num() / 100.f : 0;
      long long c = r.num();
      float rad = r.num() / 100.f;
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      rt->PushAxisAlignedClip(D2D1::RectF(c0, c1, c2, c3), D2D1_ANTIALIAS_MODE_ALIASED);
      br->SetColor(color_of(c));
      if (k == 'F') {
        D2D1_RECT_F rc = D2D1::RectF(x, y, x + ww, y + hh);
        if (rad > 0) rt->FillRoundedRectangle(D2D1::RoundedRect(rc, rad, rad), br);
        else rt->FillRectangle(rc, br);
      } else {
        D2D1_RECT_F rc = D2D1::RectF(x + sw / 2, y + sw / 2, x + ww - sw / 2, y + hh - sw / 2);
        float rr = rad > sw / 2 ? rad - sw / 2 : 0;
        rt->DrawRoundedRectangle(D2D1::RoundedRect(rc, rr, rr), br, sw);
      }
      rt->PopAxisAlignedClip();
    } else if (k == 'D') {
      float x = r.num() / 100.f, y = r.num() / 100.f, ww = r.num() / 100.f, hh = r.num() / 100.f;
      snap(rt, x, y, ww, hh);
      float sw = r.num() / 100.f;
      long long c = r.num();
      float rad = r.num() / 100.f;
      int style = (int)r.num();
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      // dashes as a browser draws them: three widths long with gaps of two
      // (from three px wide: two and one), the gaps evened out so whole
      // dashes go round the box; dots round
      D2D1_RECT_F rc = D2D1::RectF(x + sw / 2, y + sw / 2, x + ww - sw / 2, y + hh - sw / 2);
      float rr = rad > sw / 2 ? rad - sw / 2 : 0;
      float dash = style == 2 ? 0.f : sw >= 3 ? 2.f : 3.f, gap = style == 2 ? 2.f : sw >= 3 ? 1.f : 2.f;
      if (style != 2 && sw > 0) {
        float around = 2 * (rc.right - rc.left + rc.bottom - rc.top) - (8 - 2 * 3.14159265f) * rr;
        float n = fmaxf(1.f, roundf(around / ((dash + gap) * sw)));
        gap = fmaxf(0.5f, around / n / sw - dash);
      }
      static std::map<int, ID2D1StrokeStyle *> styles;
      int key = style * 1000000 + (int)(dash * 1000) * 1000 + (int)(gap * 100);
      ID2D1StrokeStyle *&ss = styles[key];
      if (!ss) {
        float pat[2] = {dash, gap};
        D2D1_CAP_STYLE cap = style == 2 ? D2D1_CAP_STYLE_ROUND : D2D1_CAP_STYLE_FLAT;
        d2d->CreateStrokeStyle(D2D1::StrokeStyleProperties(cap, cap, cap, D2D1_LINE_JOIN_MITER, 10.f, D2D1_DASH_STYLE_CUSTOM, 0.f),
                               pat, 2, &ss);
      }
      rt->PushAxisAlignedClip(D2D1::RectF(c0, c1, c2, c3), D2D1_ANTIALIAS_MODE_ALIASED);
      br->SetColor(color_of(c));
      rt->DrawRoundedRectangle(D2D1::RoundedRect(rc, rr, rr), br, sw, ss);
      rt->PopAxisAlignedClip();
    } else if (k == 'K') {
      float x = r.num() / 100.f, y = r.num() / 100.f, ww = r.num() / 100.f, hh = r.num() / 100.f;
      float rad = r.num() / 100.f, blur = r.num() / 100.f;
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      (void)rad;
      // (a device context's Gaussian blur on a copy of the target's pixels there)
      ID2D1DeviceContext *dc = nullptr;
      if (blur > 0 && SUCCEEDED(rt->QueryInterface(__uuidof(ID2D1DeviceContext), (void **)&dc)) && dc) {
        float dpx, dpy;
        rt->GetDpi(&dpx, &dpy);
        float sx = dpx / 96.f, sy = dpy / 96.f;
        D2D1_SIZE_U ps = rt->GetPixelSize();
        float lx = fmaxf(x, c0), ly = fmaxf(y, c1), rx2 = fminf(x + ww, c2), ry2 = fminf(y + hh, c3);
        UINT32 px0 = (UINT32)fmaxf(0, lx * sx), py0 = (UINT32)fmaxf(0, ly * sy);
        UINT32 px1 = (UINT32)fminf((float)ps.width, rx2 * sx), py1 = (UINT32)fminf((float)ps.height, ry2 * sy);
        if (px1 > px0 && py1 > py0) {
          ID2D1Bitmap *bm = nullptr;
          D2D1_BITMAP_PROPERTIES bp = D2D1::BitmapProperties(rt->GetPixelFormat(), dpx, dpy);
          if (SUCCEEDED(rt->CreateBitmap(D2D1::SizeU(px1 - px0, py1 - py0), bp, &bm)) && bm) {
            D2D1_POINT_2U at = D2D1::Point2U(0, 0);
            D2D1_RECT_U src = D2D1::RectU(px0, py0, px1, py1);
            if (SUCCEEDED(bm->CopyFromRenderTarget(&at, rt, &src))) {
              ID2D1Effect *fx = nullptr;
              if (SUCCEEDED(dc->CreateEffect(CLSID_D2D1GaussianBlur, &fx)) && fx) {
                fx->SetInput(0, bm);
                fx->SetValue(D2D1_GAUSSIANBLUR_PROP_STANDARD_DEVIATION, blur);
                fx->SetValue(D2D1_GAUSSIANBLUR_PROP_BORDER_MODE, D2D1_BORDER_MODE_HARD);
                rt->PushAxisAlignedClip(D2D1::RectF(lx, ly, rx2, ry2), D2D1_ANTIALIAS_MODE_ALIASED);
                dc->DrawImage(fx, D2D1::Point2F(px0 / sx, py0 / sy));
                rt->PopAxisAlignedClip();
                fx->Release();
              }
            }
            bm->Release();
          }
        }
        dc->Release();
      }
    } else if (k == 'B') {
      float x = r.num() / 100.f, y = r.num() / 100.f, ww = r.num() / 100.f, hh = r.num() / 100.f;
      snap(rt, x, y, ww, hh);
      float rad = r.num() / 100.f, blur = r.num() / 100.f;
      long long c = r.num();
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      rt->PushAxisAlignedClip(D2D1::RectF(c0, c1, c2, c3), D2D1_ANTIALIAS_MODE_ALIASED);
      D2D1_COLOR_F col = color_of(c);
      if (blur <= 0) {
        br->SetColor(col);
        rt->FillRoundedRectangle(D2D1::RoundedRect(D2D1::RectF(x, y, x + ww, y + hh), rad, rad), br);
      } else {
        // a browser's blur is a Gaussian of sigma blur / 2 across the edge:
        // rounded rectangles grown to the 16 quantiles of its spread, each as
        // faint as makes the 16 together the shadow's alpha
        static const float q[16] = {-1.863f, -1.318f, -1.010f, -0.776f, -0.579f, -0.402f, -0.237f, -0.078f,
                                    0.078f,  0.237f,  0.402f,  0.579f,  0.776f,  1.010f,  1.318f,  1.863f};
        float a1 = 1.f - powf(1.f - col.a, 1.f / 16.f);
        D2D1_COLOR_F one = col;
        one.a = a1;
        br->SetColor(one);
        for (int i = 0; i < 16; i++) {
          float e = q[i] * blur / 2;
          if (ww + 2 * e <= 0 || hh + 2 * e <= 0) continue;
          float rr = rad + e > 0 ? rad + e : 0;
          rt->FillRoundedRectangle(D2D1::RoundedRect(D2D1::RectF(x - e, y - e, x + ww + e, y + hh + e), rr, rr), br);
        }
      }
      rt->PopAxisAlignedClip();
    } else if (k == 'I') {
      float x = r.num() / 100.f, y = r.num() / 100.f, ww = r.num() / 100.f, hh = r.num() / 100.f;
      long long c = r.num();
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      std::string src = r.text();
      snap(rt, x, y, ww, hh);
      rt->PushAxisAlignedClip(D2D1::RectF(c0, c1, c2, c3), D2D1_ANTIALIAS_MODE_ALIASED);
      draw_icon(rt, br, src, x, y, ww, hh, c);
      rt->PopAxisAlignedClip();
    } else if (k == 'G') {
      float x = r.num() / 100.f, y = r.num() / 100.f, ww = r.num() / 100.f, hh = r.num() / 100.f;
      float rad = r.num() / 100.f;
      int kind = (int)r.num();
      // (a tile smaller than its box, kind + 10, as a browser draws an image:
      // from a whole pixel, as large as it is; a box's edges at whole pixels)
      if (kind >= 10) {
        kind -= 10;
        float dx, dy;
        rt->GetDpi(&dx, &dy);
        x = roundf(x * dx / 96.f) * 96.f / dx, y = roundf(y * dy / 96.f) * 96.f / dy;
      } else
        snap(rt, x, y, ww, hh);
      long long a = r.num(), gx = r.num(), gy = r.num(), op = r.num();
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      std::string st = r.text();
      ID2D1Brush *gb = gradient_brush(rt, st, kind, a, gx, gy, op, x, y, ww, hh);
      if (gb) {
        rt->PushAxisAlignedClip(D2D1::RectF(c0, c1, c2, c3), D2D1_ANTIALIAS_MODE_ALIASED);
        D2D1_RECT_F rc = D2D1::RectF(x, y, x + ww, y + hh);
        if (rad > 0) rt->FillRoundedRectangle(D2D1::RoundedRect(rc, rad, rad), gb);
        else rt->FillRectangle(rc, gb);
        rt->PopAxisAlignedClip();
        gb->Release();
      }
    } else if (k == 'T' || k == 'U') {
      float x = r.num() / 100.f, y = r.num() / 100.f, lh = r.num() / 100.f;
      int font = (int)r.num(), size = (int)r.num();
      long long c = r.num();
      bool esc = r.num() != 0;
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      int ls = k == 'U' ? (int)r.num() : 0;
      bool gray = k == 'U' && r.num() != 0;
      std::string t = r.text();
      std::wstring wt = esc ? decode_escapes(t) : wide_of(t);
      IDWriteTextFormat *fmt = format(private_use(wt) ? 4 : font, size);
      if (!fmt) continue;
      rt->PushAxisAlignedClip(D2D1::RectF(c0, c1, c2, c3), D2D1_ANTIALIAS_MODE_ALIASED);
      br->SetColor(color_of(c));
      IDWriteTextLayout *lay = text_layout(fmt, lh, wt, ls);
      if (lay) {
        // the baseline where a browser puts it: the font's ascent and descent
        // rounded to pixels, half the line height they leave above (rounded
        // down), then the ascent (DirectWrite centers the unrounded line)
        DWRITE_LINE_METRICS lm;
        UINT32 nl = 0;
        float dy = 0;
        if (SUCCEEDED(lay->GetLineMetrics(&lm, 1, &nl)) && nl >= 1) {
          float asc = roundf(lm.baseline), desc = roundf(lm.height - lm.baseline);
          float css = floorf((lh - (asc + desc)) / 2) + asc;
          float dw = (lh - lm.height) / 2 + lm.baseline;
          dy = css - dw;
        }
        // (color glyphs, as emoji, in their colors)
        if (gray) rt->SetTextAntialiasMode(D2D1_TEXT_ANTIALIAS_MODE_GRAYSCALE);
        rt->DrawTextLayout(D2D1::Point2F(x, y + dy), lay, br, D2D1_DRAW_TEXT_OPTIONS_ENABLE_COLOR_FONT);
        if (gray) rt->SetTextAntialiasMode(D2D1_TEXT_ANTIALIAS_MODE_CLEARTYPE);
      }
      rt->PopAxisAlignedClip();
    } else
      break;
  }
  if (br) br->Release();
  if (dmg) rt->PopAxisAlignedClip();
  static const bool trace = getenv("OL_NATIVE_TRACE") != nullptr;
  if (trace && dmg)
    fprintf(stdout, "  damage %.0f,%.0f %.0fx%.0f\n", dmg->left, dmg->top, dmg->right - dmg->left, dmg->bottom - dmg->top), fflush(stdout);
  return rt->EndDraw();
}

// whole: the window's target is to be drawn whole (it was uncovered or resized)
static void draw(nwin *w, bool whole = true) {
  if (!w->rt) return;
  static const bool no_damage = getenv("OLR_NO_DAMAGE") != nullptr;
  HRESULT hr;
  std::vector<opspan> o, n;
  D2D1_RECT_F d;
  if (!whole && !no_damage && !w->shown.empty() && scan_ops(w->shown, o) && scan_ops(w->ops, n)) {
    damage_of(w->shown, o, w->ops, n, d);
    if (empty_rect(d)) {
      w->shown = w->ops;
      return;
    }
    // the damage at whole device pixels
    float dx, dy;
    w->rt->GetDpi(&dx, &dy);
    float sx = dx / 96.f, sy = dy / 96.f;
    d = D2D1::RectF(floorf(d.left * sx) / sx, floorf(d.top * sy) / sy, ceilf(d.right * sx) / sx, ceilf(d.bottom * sy) / sy);
    hr = draw_ops(w->rt, w->ops, &d, &n);
  } else
    hr = draw_ops(w->rt, w->ops);
  w->shown = w->ops;
  if (hr == (HRESULT)D2DERR_RECREATE_TARGET) {
    w->rt->Release();
    w->rt = nullptr;
    w->shown.clear();
  }
}

static void ensure_target(nwin *w) {
  if (w->rt) return;
  RECT rc;
  GetClientRect(w->hwnd, &rc);
  UINT dpi = GetDpiForWindow(w->hwnd);
  D2D1_RENDER_TARGET_PROPERTIES p = D2D1::RenderTargetProperties();
  p.dpiX = p.dpiY = (float)dpi;
  // presented at once: the compositor takes the frame (waiting for vsync here
  // would hold up the next event behind every frame)
  d2d->CreateHwndRenderTarget(p, D2D1::HwndRenderTargetProperties(w->hwnd, D2D1::SizeU(rc.right, rc.bottom),
                                                                  D2D1_PRESENT_OPTIONS_IMMEDIATELY |
                                                                      D2D1_PRESENT_OPTIONS_RETAIN_CONTENTS),
                              &w->rt);
  // text as a browser draws it on Windows: ClearType
  if (w->rt) w->rt->SetTextAntialiasMode(D2D1_TEXT_ANTIALIAS_MODE_CLEARTYPE);
}

// ---------- events, to OCaml ----------

static const int NW_MOVE = 1, NW_PRESS = 2, NW_RELEASE = 3, NW_WHEEL = 4, NW_LEAVE = 5, NW_TYPED = 6, NW_KEY = 7,
                 NW_SIZE = 8, NW_DOUBLE = 9, NW_DWELL = 10, NW_SIZING = 11, NW_SIZED = 12, NW_ANIM = 13,
                 NW_PICK = 14, NW_PASTE = 15;
static const UINT_PTR DWELL_TIMER = 11; // the pointer rested: a tooltip
static const UINT_PTR ANIM_TIMER = 12;  // an animation's next frame (ol_nw_anim)

static void nw_event(intnat wid, int kind, int a, int b, int c, const std::string &s) {
  with_runtime([&] {
    static const value *cb = nullptr;
    if (!cb) cb = caml_named_value("ol_nw_event");
    if (!cb) return;
    CAMLparam0();
    CAMLlocalN(args, 6);
    args[0] = Val_long(wid);
    args[1] = Val_int(kind);
    args[2] = Val_int(a);
    args[3] = Val_int(b);
    args[4] = Val_int(c);
    args[5] = caml_copy_string(s.c_str());
    value r = caml_callbackN_exn(*cb, 6, args);
    if (Is_exception_result(r)) fprintf(stderr, "ol-desktop: handling a window event raised an exception\n");
    CAMLdrop;
  });
}

static int dip(HWND h, int v) { return MulDiv(v, 96, (int)GetDpiForWindow(h)); }

static std::string key_name(WPARAM vk) {
  switch (vk) {
  case VK_RETURN: return "enter";
  case VK_BACK: return "backspace";
  case VK_ESCAPE: return "escape";
  case VK_TAB: return "tab";
  case VK_DELETE: return "delete";
  case VK_LEFT: return "arrowleft";
  case VK_RIGHT: return "arrowright";
  case VK_UP: return "arrowup";
  case VK_DOWN: return "arrowdown";
  case VK_HOME: return "home";
  case VK_END: return "end";
  case VK_PRIOR: return "pageup";
  case VK_NEXT: return "pagedown";
  case VK_F2: return "f2";
  case VK_F5: return "f5";
  }
  if ((vk >= 'A' && vk <= 'Z') || (vk >= '0' && vk <= '9')) return std::string(1, (char)tolower((int)vk));
  if (vk == VK_OEM_5) return "\\";
  if (vk == VK_OEM_COMMA) return ",";
  if (vk == VK_OEM_PERIOD) return ".";
  return "";
}

static LRESULT CALLBACK nw_proc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
  nwin *w = nwin_by_hwnd(h);
  if (!w) return DefWindowProcW(h, m, wp, lp);
  switch (m) {
  case WM_NCCALCSIZE:
    if (wp && frameless) {
      NCCALCSIZE_PARAMS *pr = (NCCALCSIZE_PARAMS *)lp;
      LONG top = pr->rgrc[0].top;
      LRESULT r = DefWindowProcW(h, m, wp, lp);
      pr->rgrc[0].top = top;
      if (IsZoomed(h)) pr->rgrc[0].top += GetSystemMetrics(SM_CYFRAME) + GetSystemMetrics(SM_CXPADDEDBORDER);
      return r;
    }
    break;
  case WM_NCHITTEST: {
    LRESULT r = DefWindowProcW(h, m, wp, lp);
    if (r != HTCLIENT) return r;
    POINT p = {GET_X_LPARAM(lp), GET_Y_LPARAM(lp)};
    ScreenToClient(h, &p);
    if (frameless && !IsZoomed(h) && p.y < 5) return HTTOP;
    // the page's title bar: the system moves the window (and snaps it, and
    // maximizes it on a double press) without a tick of the page's
    LONG x = dip(h, p.x) * 100, y = dip(h, p.y) * 100;
    auto in = [&](const RECT &q) { return x >= q.left && x < q.right && y >= q.top && y < q.bottom; };
    for (const RECT &d : w->drag)
      if (in(d)) {
        for (const RECT &n : w->nodrag)
          if (in(n)) return HTCLIENT;
        return HTCAPTION;
      }
    return HTCLIENT;
  }
  case WM_ENTERSIZEMOVE:
    nw_event(w->wid, NW_SIZING, 0, 0, 0, "");
    return 0;
  case WM_EXITSIZEMOVE:
    nw_event(w->wid, NW_SIZED, 0, 0, 0, "");
    return 0;
  case WM_PAINT: {
    PAINTSTRUCT ps;
    BeginPaint(h, &ps);
    ensure_target(w);
    draw(w);
    EndPaint(h, &ps);
    return 0;
  }
  case WM_ERASEBKGND:
    return 1;
  case WM_SIZE: {
    if (w->rt) w->rt->Resize(D2D1::SizeU(LOWORD(lp), HIWORD(lp)));
    w->shown.clear();
    bool maxd = wp == SIZE_MAXIMIZED;
    if (wp != SIZE_MINIMIZED) nw_event(w->wid, NW_SIZE, dip(h, LOWORD(lp)), dip(h, HIWORD(lp)), maxd ? 1 : 0, "");
    return 0;
  }
  case WM_DPICHANGED: {
    RECT *r = (RECT *)lp;
    if (w->rt) { w->rt->Release(); w->rt = nullptr; }
    SetWindowPos(h, nullptr, r->left, r->top, r->right - r->left, r->bottom - r->top, SWP_NOZORDER | SWP_NOACTIVATE);
    return 0;
  }
  case WM_SETCURSOR:
    if (LOWORD(lp) == HTCLIENT) {
      SetCursor(LoadCursorW(nullptr, w->cursor));
      return TRUE;
    }
    break;
  case WM_MOUSEMOVE:
    if (!w->tracking) {
      TRACKMOUSEEVENT t = {sizeof t, TME_LEAVE, h, 0};
      TrackMouseEvent(&t);
      w->tracking = true;
    }
    nw_event(w->wid, NW_MOVE, dip(h, GET_X_LPARAM(lp)), dip(h, GET_Y_LPARAM(lp)), 0, "");
    SetTimer(h, DWELL_TIMER, 600, nullptr);
    return 0;
  case OLR_POPUP: {
    // a select's options as a menu; the one picked goes back as "KIND\tKEY\tVALUE"
    std::string all = w->popup, head;
    w->popup.clear();
    std::vector<std::string> values;
    HMENU m = CreatePopupMenu();
    size_t i = 0;
    bool first = true;
    while (i < all.size()) {
      size_t e = all.find('\n', i);
      if (e == std::string::npos) e = all.size();
      std::string line = all.substr(i, e - i);
      i = e + 1;
      if (first) {
        head = line;
        first = false;
        continue;
      }
      if (line.size() < 2) continue;
      size_t t = line.find('\t', 2);
      std::string v = line.substr(2, t == std::string::npos ? std::string::npos : t - 2);
      std::string label = t == std::string::npos ? v : line.substr(t + 1);
      values.push_back(v);
      AppendMenuW(m, MF_STRING | (line[0] == '*' ? MF_CHECKED : 0), values.size(), wide_of(label).c_str());
    }
    UINT dpi = GetDpiForWindow(h);
    POINT p = {MulDiv(w->popup_x, dpi, 96), MulDiv(w->popup_y, dpi, 96)};
    ClientToScreen(h, &p);
    SetForegroundWindow(h);
    int id = TrackPopupMenu(m, TPM_RETURNCMD | TPM_NONOTIFY | TPM_LEFTALIGN | TPM_TOPALIGN, p.x, p.y, 0, h, nullptr);
    DestroyMenu(m);
    if (id > 0 && (size_t)id <= values.size()) nw_event(w->wid, NW_PICK, 0, 0, 0, head + "\t" + values[id - 1]);
    return 0;
  }
  case WM_TIMER:
    if (wp == DWELL_TIMER) {
      KillTimer(h, DWELL_TIMER);
      nw_event(w->wid, NW_DWELL, 0, 0, 0, "");
      return 0;
    }
    if (wp == ANIM_TIMER) {
      KillTimer(h, ANIM_TIMER);
      nw_event(w->wid, NW_ANIM, 0, 0, 0, "");
      return 0;
    }
    break;
  case WM_MOUSELEAVE:
    w->tracking = false;
    nw_event(w->wid, NW_LEAVE, 0, 0, 0, "");
    return 0;
  case WM_LBUTTONDOWN:
    SetCapture(h);
    nw_event(w->wid, NW_PRESS, dip(h, GET_X_LPARAM(lp)), dip(h, GET_Y_LPARAM(lp)), 0, "");
    return 0;
  case WM_LBUTTONDBLCLK:
    // a press too (its release comes as usual), then the double press
    SetCapture(h);
    nw_event(w->wid, NW_PRESS, dip(h, GET_X_LPARAM(lp)), dip(h, GET_Y_LPARAM(lp)), 0, "");
    nw_event(w->wid, NW_DOUBLE, dip(h, GET_X_LPARAM(lp)), dip(h, GET_Y_LPARAM(lp)), 0, "");
    return 0;
  case WM_LBUTTONUP:
    ReleaseCapture();
    nw_event(w->wid, NW_RELEASE, dip(h, GET_X_LPARAM(lp)), dip(h, GET_Y_LPARAM(lp)), 0, "");
    return 0;
  case WM_MOUSEWHEEL: {
    POINT p = {GET_X_LPARAM(lp), GET_Y_LPARAM(lp)};
    ScreenToClient(h, &p);
    int delta = GET_WHEEL_DELTA_WPARAM(wp);
    // the turns that came while the last one was handled, as one
    MSG more;
    while (PeekMessageW(&more, h, WM_MOUSEWHEEL, WM_MOUSEWHEEL, PM_REMOVE)) delta += GET_WHEEL_DELTA_WPARAM(more.wParam);
    int dy = -delta * 48 / WHEEL_DELTA; // a notch: 48 px
    if (dy == 0) return 0;
    nw_event(w->wid, NW_WHEEL, dip(h, p.x), dip(h, p.y), dy, "");
    return 0;
  }
  case WM_KEYDOWN:
  case WM_SYSKEYDOWN: {
    std::string k = key_name(wp);
    bool ctrl = GetKeyState(VK_CONTROL) & 0x8000, shift = GetKeyState(VK_SHIFT) & 0x8000,
         alt = GetKeyState(VK_MENU) & 0x8000;
    bool special = k.size() > 1;
    // Ctrl+V: what the clipboard holds, as if typed
    if (ctrl && !alt && !shift && wp == 'V') {
      std::string text;
      if (OpenClipboard(h)) {
        if (HANDLE d = GetClipboardData(CF_UNICODETEXT)) {
          if (const wchar_t *p = (const wchar_t *)GlobalLock(d)) {
            std::wstring ws(p);
            GlobalUnlock(d);
            std::wstring clean;
            for (wchar_t c : ws) if (c != L'\r') clean += c;
            text = utf8_of(clean.data(), (int)clean.size());
          }
        }
        CloseClipboard();
      }
      // Keep paste distinct so an OL terminal can apply bracketed-paste mode.
      if (!text.empty()) nw_event(w->wid, NW_PASTE, 0, 0, 0, text);
      return 0;
    }
    if (!k.empty() && (special || ctrl || alt)) {
      std::string combo = std::string(ctrl ? "mod+" : "") + (alt ? "alt+" : "") + (shift ? "shift+" : "") + k;
      nw_event(w->wid, NW_KEY, 0, 0, 0, combo);
      if (m == WM_SYSKEYDOWN && wp != VK_F4) return 0;
    }
    break;
  }
  case WM_CHAR:
    if (wp >= 32 && wp != 127) {
      wchar_t c = (wchar_t)wp;
      static wchar_t high = 0;
      if (c >= 0xD800 && c <= 0xDBFF) { high = c; return 0; }
      wchar_t buf[2] = {high ? high : c, c};
      std::string s = high ? utf8_of(buf, 2) : utf8_of(&c, 1);
      high = 0;
      nw_event(w->wid, NW_TYPED, 0, 0, 0, s);
    }
    return 0;
  case OLR_PAINT:
    InvalidateRect(h, nullptr, FALSE);
    return 0;
  case WM_CLOSE:
    if (nwins.size() > 1) {
      nwins.erase(w->wid);
      push_closed(w->wid);
      if (w->rt) w->rt->Release();
      DestroyWindow(h);
      delete w;
      return 0;
    }
    PostQuitMessage(0);
    return 0;
  }
  return DefWindowProcW(h, m, wp, lp);
}

// the pages' clock: a page in the web view ticks every second (ol-dom.js);
// drawn natively, the host does
static void native_clock() {
  with_runtime([] {
    static const value *cb = nullptr;
    if (!cb) cb = caml_named_value("ol_nw_clock");
    if (!cb) return;
    value r = caml_callback_exn(*cb, Val_unit);
    if (Is_exception_result(r)) fprintf(stderr, "ol-desktop: the clock tick raised an exception\n");
  });
}

extern "C" value ol_nw_create(value vwid, value title, value at_mouse) {
  CAMLparam3(vwid, title, at_mouse);
  ensure_msg_window();
  ensure_d2d();
  static bool clock = false;
  if (!clock) {
    SetTimer(msg_hwnd, CLOCK_TIMER, 1000, nullptr);
    clock = true;
  }
  static bool registered = false;
  if (!registered) {
    WNDCLASSEXW wc{};
    wc.cbSize = sizeof wc;
    wc.style = CS_DBLCLKS;
    wc.hInstance = GetModuleHandleW(nullptr);
    wc.lpszClassName = L"ol_desktop_native";
    wc.lpfnWndProc = nw_proc;
    wc.hCursor = LoadCursorW(nullptr, MAKEINTRESOURCEW(32512));
    RegisterClassExW(&wc);
    registered = true;
  }
  nwin *w = new nwin();
  w->wid = Long_val(vwid);
  nwins[w->wid] = w;
  HWND before = GetForegroundWindow();
  std::wstring t = wide_of(String_val(title));
  UINT dpi = GetDpiForSystem();
  w->hwnd = CreateWindowExW(0, L"ol_desktop_native", t.c_str(), WS_OVERLAPPEDWINDOW, CW_USEDEFAULT, CW_USEDEFAULT,
                            MulDiv(Bool_val(at_mouse) ? 1100 : 1280, dpi, 96), MulDiv(Bool_val(at_mouse) ? 720 : 800, dpi, 96),
                            nullptr, nullptr, GetModuleHandleW(nullptr), nullptr);
  if (frameless) SetWindowPos(w->hwnd, nullptr, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_FRAMECHANGED);
  if (HICON big = icon_of(256)) SendMessageW(w->hwnd, WM_SETICON, ICON_BIG, (LPARAM)big);
  if (HICON small = icon_of(GetSystemMetrics(SM_CXSMICON))) SendMessageW(w->hwnd, WM_SETICON, ICON_SMALL, (LPARAM)small);
  if (getenv("OL_DESKTOP_BACKGROUND")) {
    ShowWindow(w->hwnd, SW_SHOWNOACTIVATE);
    SetWindowPos(w->hwnd, HWND_BOTTOM, -3000, 40, 0, 0, SWP_NOSIZE | SWP_NOACTIVATE);
    if (before) SetForegroundWindow(before);
  } else if (Bool_val(at_mouse)) {
    // a window torn off: at the mouse, following it while the button is down
    // (as the web view's windows do)
    POINT p;
    GetCursorPos(&p);
    SetWindowPos(w->hwnd, HWND_TOP, p.x - FOLLOW_DX, p.y - FOLLOW_DY, 0, 0, SWP_NOSIZE);
    ShowWindow(w->hwnd, SW_SHOWNORMAL);
    if (GetAsyncKeyState(GetSystemMetrics(SM_SWAPBUTTON) ? VK_RBUTTON : VK_LBUTTON) & 0x8000) {
      follow_hwnd = w->hwnd;
      SetTimer(msg_hwnd, FOLLOW_TIMER, 10, nullptr);
    }
  } else
    ShowWindow(w->hwnd, SW_SHOWNORMAL);
  CAMLreturn(Val_unit);
}

// the window's size in DIPs
extern "C" value ol_nw_size(value vwid) {
  CAMLparam1(vwid);
  CAMLlocal1(r);
  int ww = 1280, hh = 800;
  if (nwin *w = nwin_of(Long_val(vwid))) {
    RECT rc;
    GetClientRect(w->hwnd, &rc);
    ww = dip(w->hwnd, rc.right);
    hh = dip(w->hwnd, rc.bottom);
  }
  r = caml_alloc_tuple(2);
  Store_field(r, 0, Val_int(ww));
  Store_field(r, 1, Val_int(hh));
  CAMLreturn(r);
}

extern "C" value ol_nw_paint(value vwid, value ops) {
  if (nwin *w = nwin_of(Long_val(vwid))) {
    // drawn now (WM_PAINT waits for an empty queue, which a stream of
    // wheel turns or mouse moves never leaves)
    w->ops.assign(String_val(ops), caml_string_length(ops));
    static const bool trace = getenv("OL_NATIVE_TRACE") != nullptr;
    LARGE_INTEGER f, t0, t1, t2;
    QueryPerformanceFrequency(&f);
    QueryPerformanceCounter(&t0);
    ensure_target(w);
    QueryPerformanceCounter(&t1);
    draw(w, false);
    QueryPerformanceCounter(&t2);
    if (trace && (t2.QuadPart - t0.QuadPart) * 1000 / f.QuadPart >= 20)
      fprintf(stdout, "  (target %.1f ms, draw %.1f ms)\n", (t1.QuadPart - t0.QuadPart) * 1000.0 / f.QuadPart,
              (t2.QuadPart - t1.QuadPart) * 1000.0 / f.QuadPart), fflush(stdout);
    ValidateRect(w->hwnd, nullptr);
  }
  return Val_unit;
}

// show a select's menu at (x, y), DIP, once the event being handled is done
extern "C" value ol_nw_popup(value vwid, value x, value y, value items) {
  if (nwin *w = nwin_of(Long_val(vwid))) {
    w->popup.assign(String_val(items), caml_string_length(items));
    w->popup_x = Long_val(x), w->popup_y = Long_val(y);
    PostMessageW(w->hwnd, OLR_POPUP, 0, 0);
  }
  return Val_unit;
}

// draw a window again in ms (an animation's next frame); negative: not
extern "C" value ol_nw_anim(value vwid, value ms) {
  if (nwin *w = nwin_of(Long_val(vwid))) {
    long d = Long_val(ms);
    if (d < 0) KillTimer(w->hwnd, ANIM_TIMER);
    else SetTimer(w->hwnd, ANIM_TIMER, (UINT)(d < 10 ? 10 : d), nullptr);
  }
  return Val_unit;
}

extern "C" value ol_nw_cursor(value vwid, value name) {
  if (nwin *w = nwin_of(Long_val(vwid))) {
    std::string n = String_val(name);
    LPCWSTR c = MAKEINTRESOURCEW(32512);
    if (n == "pointer") c = MAKEINTRESOURCEW(32649);
    else if (n == "text") c = MAKEINTRESOURCEW(32513);
    else if (n == "grab" || n == "grabbing" || n == "move") c = MAKEINTRESOURCEW(32646);
    else if (n == "not-allowed") c = MAKEINTRESOURCEW(32648);
    else if (n == "wait" || n == "progress") c = MAKEINTRESOURCEW(32514);
    else if (n == "ew-resize" || n == "col-resize") c = MAKEINTRESOURCEW(32644);
    else if (n == "ns-resize" || n == "row-resize") c = MAKEINTRESOURCEW(32645);
    if (c != w->cursor) {
      w->cursor = c;
      POINT p;
      GetCursorPos(&p);
      if (WindowFromPoint(p) == w->hwnd) SetCursor(LoadCursorW(nullptr, c));
    }
  }
  return Val_unit;
}

extern "C" value ol_nw_set_title(value vwid, value title) {
  if (nwin *w = nwin_of(Long_val(vwid))) SetWindowTextW(w->hwnd, wide_of(String_val(title)).c_str());
  return Val_unit;
}

// closed by the app (never the last window)
extern "C" value ol_nw_close(value vwid) {
  nwin *w = nwin_of(Long_val(vwid));
  if (!w || nwins.size() <= 1) return Val_unit;
  nwins.erase(w->wid);
  if (w->rt) w->rt->Release();
  DestroyWindow(w->hwnd);
  delete w;
  return Val_unit;
}

extern "C" value ol_nw_raise(value vwid) {
  if (nwin *w = nwin_of(Long_val(vwid))) raise_hwnd(w->hwnd);
  return Val_unit;
}

// what the page's title bar asks: "min", "max", "close" or "drag"
extern "C" value ol_nw_window(value vwid, value action) {
  nwin *w = nwin_of(Long_val(vwid));
  if (!w) return Val_unit;
  std::string a = String_val(action);
  HWND h = w->hwnd;
  if (a == "min") ShowWindow(h, SW_MINIMIZE);
  else if (a == "max") ShowWindow(h, IsZoomed(h) ? SW_RESTORE : SW_MAXIMIZE);
  else if (a == "close") PostMessageW(h, WM_CLOSE, 0, 0);
  else if (a == "drag") {
    ReleaseCapture();
    PostMessageW(h, WM_NCLBUTTONDOWN, HTCAPTION, 0);
  }
  return Val_unit;
}

// the page's title bar, as "D x y w h" (where a press moves the window) and
// "N x y w h" (where it does not after all) lines, in 1/100 DIP
extern "C" value ol_nw_regions(value vwid, value spec) {
  if (nwin *w = nwin_of(Long_val(vwid))) {
    w->drag.clear();
    w->nodrag.clear();
    rd r(std::string(String_val(spec), caml_string_length(spec)));
    while (r.more()) {
      char k = r.op();
      long long x = r.num(), y = r.num(), ww = r.num(), hh = r.num();
      RECT q = {(LONG)x, (LONG)y, (LONG)(x + ww), (LONG)(y + hh)};
      if (k == 'D') w->drag.push_back(q);
      else if (k == 'N') w->nodrag.push_back(q);
      else break;
    }
  }
  return Val_unit;
}

// text on the clipboard (a terminal's selection, copied)
extern "C" value ol_nw_set_clipboard(value text) {
  std::wstring w = wide_of(std::string(String_val(text), caml_string_length(text)));
  HWND owner = nwins.empty() ? msg_hwnd : nwins.begin()->second->hwnd;
  if (OpenClipboard(owner)) {
    EmptyClipboard();
    HGLOBAL g = GlobalAlloc(GMEM_MOVEABLE, (w.size() + 1) * sizeof(wchar_t));
    if (g) {
      wchar_t *p = (wchar_t *)GlobalLock(g);
      memcpy(p, w.c_str(), (w.size() + 1) * sizeof(wchar_t));
      GlobalUnlock(g);
      if (!SetClipboardData(CF_UNICODETEXT, g)) GlobalFree(g);
    }
    CloseClipboard();
  }
  return Val_unit;
}

extern "C" value ol_nw_quit(value unit) {
  PostQuitMessage(0);
  return unit;
}

// ---------- web pages inside a window (a <Web> element) ----------
//
// A page drawn here has no web view. A <Web> element is the exception: the
// system's web view as a child of the window, in the element's box, made
// when the element first appears and closed when it goes. It lies over what
// the window draws there (it is a window of its own), so the page hides it
// (a box of no size) while a dialog is up.

struct nweb {
  HWND box = nullptr;
  webview_t wv = nullptr;
  std::string url;
};
static std::map<std::pair<intnat, std::string>, nweb *> nwebs;

// ol_nw_web wid key "x y w h" url: the page at url in that box of the window
// (DIPs); a box of no size hides it
extern "C" value ol_nw_web(value vwid, value vkey, value vgeo, value vurl) {
  CAMLparam4(vwid, vkey, vgeo, vurl);
  nwin *w = nwin_of(Long_val(vwid));
  if (!w) CAMLreturn(Val_unit);
  std::string key = String_val(vkey), geo = String_val(vgeo), url = String_val(vurl);
  int x = 0, y = 0, ww = 0, hh = 0;
  sscanf(geo.c_str(), "%d %d %d %d", &x, &y, &ww, &hh);
  UINT dpi = GetDpiForWindow(w->hwnd);
  x = MulDiv(x, dpi, 96), y = MulDiv(y, dpi, 96), ww = MulDiv(ww, dpi, 96), hh = MulDiv(hh, dpi, 96);
  auto id = std::make_pair(w->wid, key);
  nweb *n = nwebs.count(id) ? nwebs[id] : nullptr;
  if (!n) {
    if (ww <= 0 || hh <= 0) CAMLreturn(Val_unit);
    // (the window's own drawing leaves its child windows alone)
    SetWindowLongPtrW(w->hwnd, GWL_STYLE, GetWindowLongPtrW(w->hwnd, GWL_STYLE) | WS_CLIPCHILDREN);
    n = new nweb();
    n->box = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | WS_VISIBLE | WS_CLIPCHILDREN, x, y, ww, hh, w->hwnd, nullptr,
                             GetModuleHandleW(nullptr), nullptr);
    n->wv = n->box ? webview_create(0, n->box) : nullptr;
    if (!n->wv) {
      if (n->box) DestroyWindow(n->box);
      delete n;
      CAMLreturn(Val_unit);
    }
    nwebs[id] = n;
  }
  HWND inner = n->wv ? (HWND)webview_get_native_handle(n->wv, WEBVIEW_NATIVE_HANDLE_KIND_UI_WIDGET) : nullptr;
  if (ww <= 0 || hh <= 0) {
    ShowWindow(n->box, SW_HIDE);
    CAMLreturn(Val_unit);
  }
  RECT now{};
  GetWindowRect(n->box, &now);
  MapWindowPoints(nullptr, w->hwnd, (POINT *)&now, 2);
  if (now.left != x || now.top != y || now.right - now.left != ww || now.bottom - now.top != hh) {
    MoveWindow(n->box, x, y, ww, hh, TRUE);
  }
  // (the view fills its box: also when it was just made)
  if (inner) {
    RECT ir{};
    GetClientRect(inner, &ir);
    if (ir.right != ww || ir.bottom != hh) MoveWindow(inner, 0, 0, ww, hh, TRUE);
  }
  if (!IsWindowVisible(n->box)) ShowWindow(n->box, SW_SHOWNOACTIVATE);
  if (url != n->url) {
    n->url = url;
    webview_navigate(n->wv, url.c_str());
  }
  CAMLreturn(Val_unit);
}

// ol_nw_web_keep wid keys: the window's web pages whose keys are not among
// keys (one a line) are closed
extern "C" value ol_nw_web_keep(value vwid, value vkeys) {
  CAMLparam2(vwid, vkeys);
  intnat wid = Long_val(vwid);
  std::string keys = "\n" + std::string(String_val(vkeys)) + "\n";
  for (auto it = nwebs.begin(); it != nwebs.end();) {
    if (it->first.first == wid && keys.find("\n" + it->first.second + "\n") == std::string::npos) {
      nweb *n = it->second;
      if (n->wv) webview_destroy(n->wv);
      if (n->box) DestroyWindow(n->box);
      delete n;
      it = nwebs.erase(it);
    } else
      ++it;
  }
  CAMLreturn(Val_unit);
}

// headless: the display list drawn into a PNG of w x h DIPs (tests)
#include <wincodec.h>
extern "C" value ol_nw_screenshot(value ops, value vw, value vh, value path) {
  CAMLparam4(ops, vw, vh, path);
  ensure_d2d();
  int ww = Int_val(vw), hh = Int_val(vh);
  IWICImagingFactory *wic = nullptr;
  CoInitializeEx(nullptr, COINIT_APARTMENTTHREADED);
  CoCreateInstance(CLSID_WICImagingFactory, nullptr, CLSCTX_INPROC_SERVER, IID_PPV_ARGS(&wic));
  IWICBitmap *bmp = nullptr;
  // (opaque, as a window is: ClearType text needs a target without alpha)
  if (wic) wic->CreateBitmap(ww, hh, GUID_WICPixelFormat32bppBGR, WICBitmapCacheOnLoad, &bmp);
  ID2D1RenderTarget *rt = nullptr;
  if (bmp)
    d2d->CreateWicBitmapRenderTarget(bmp, D2D1::RenderTargetProperties(D2D1_RENDER_TARGET_TYPE_DEFAULT,
                                                                      D2D1::PixelFormat(DXGI_FORMAT_B8G8R8A8_UNORM, D2D1_ALPHA_MODE_IGNORE)),
                                     &rt);
  if (rt) rt->SetTextAntialiasMode(D2D1_TEXT_ANTIALIAS_MODE_CLEARTYPE);
  bool ok = false;
  if (rt) {
    draw_ops(rt, std::string(String_val(ops), caml_string_length(ops)));
    IWICStream *st = nullptr;
    IWICBitmapEncoder *enc = nullptr;
    IWICBitmapFrameEncode *fr = nullptr;
    std::wstring p = wide_of(String_val(path));
    if (SUCCEEDED(wic->CreateStream(&st)) && SUCCEEDED(st->InitializeFromFilename(p.c_str(), GENERIC_WRITE)) &&
        SUCCEEDED(wic->CreateEncoder(GUID_ContainerFormatPng, nullptr, &enc)) &&
        SUCCEEDED(enc->Initialize(st, WICBitmapEncoderNoCache)) && SUCCEEDED(enc->CreateNewFrame(&fr, nullptr)) &&
        SUCCEEDED(fr->Initialize(nullptr))) {
      fr->SetSize(ww, hh);
      WICPixelFormatGUID fmt = GUID_WICPixelFormat32bppBGR;
      fr->SetPixelFormat(&fmt);
      fr->WriteSource(bmp, nullptr);
      fr->Commit();
      enc->Commit();
      ok = true;
    }
    if (fr) fr->Release();
    if (enc) enc->Release();
    if (st) st->Release();
    rt->Release();
  }
  if (bmp) bmp->Release();
  if (wic) wic->Release();
  CAMLreturn(Val_bool(ok));
}
