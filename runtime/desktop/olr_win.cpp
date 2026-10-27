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
//   - the width of a glyph in one of four fonts (sans-serif and monospace,
//     regular and bold), with DirectWrite, which falls back to another font
//     for a character the font lacks.
//
// Coordinates are DIPs (CSS pixels): the render target takes the window's
// DPI, and mouse positions are scaled back to DIPs.

#include <d2d1.h>
#include <dwrite.h>
#include <windowsx.h>
#include <map>
#include <thread>
#include <tuple>
#include <vector>

static const UINT OLR_PAINT = WM_APP + 21;

struct nwin {
  intnat wid;
  HWND hwnd = nullptr;
  ID2D1HwndRenderTarget *rt = nullptr;
  std::string ops;         // the display list it shows
  LPCWSTR cursor = MAKEINTRESOURCEW(32512);
  bool tracking = false;    // asked to hear when the mouse leaves
  bool maximized = false;
  std::vector<RECT> drag, nodrag; // the page's title bar, 1/100 DIP: where a press moves the window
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

// font 0 sans, 1 sans bold, 2 mono, 3 mono bold; 4 the icon font
static IDWriteTextFormat *format(int font, int size100) {
  auto key = std::make_pair(font, size100);
  auto it = formats.find(key);
  if (it != formats.end()) return it->second;
  IDWriteTextFormat *f = nullptr;
  const wchar_t *fam = font == 4 ? icons.c_str() : font >= 2 ? mono.c_str() : sans.c_str();
  DWRITE_FONT_WEIGHT wt = (font == 1 || font == 3) ? DWRITE_FONT_WEIGHT_SEMI_BOLD : DWRITE_FONT_WEIGHT_NORMAL;
  dwf->CreateTextFormat(fam, nullptr, wt, DWRITE_FONT_STYLE_NORMAL, DWRITE_FONT_STRETCH_NORMAL,
                        size100 / 100.0f, L"en-us", &f);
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
static IDWriteTextLayout *text_layout(IDWriteTextFormat *fmt, float lh, const std::wstring &wt) {
  auto key = std::make_tuple(fmt, (int)(lh * 100.f + 0.5f), wt);
  auto it = layouts.find(key);
  if (it != layouts.end()) return it->second;
  if (layouts.size() >= layouts_max) {
    for (auto &e : layouts)
      if (e.second) e.second->Release();
    layouts.clear();
  }
  IDWriteTextLayout *lay = nullptr;
  if (FAILED(dwf->CreateTextLayout(wt.c_str(), (UINT32)wt.size(), fmt, 100000.f, lh, &lay))) lay = nullptr;
  layouts[key] = lay;
  return lay;
}

static HRESULT draw_ops(ID2D1RenderTarget *rt, const std::string &ops) {
  rt->BeginDraw();
  rt->SetTransform(D2D1::Matrix3x2F::Identity());
  rt->Clear(D2D1::ColorF(1, 1, 1, 1));
  ID2D1SolidColorBrush *br = nullptr;
  rt->CreateSolidColorBrush(D2D1::ColorF(0, 0, 0, 1), &br);
  rd r(ops);
  while (br && r.more()) {
    char k = r.op();
    if (k == 'F' || k == 'S') {
      float x = r.num() / 100.f, y = r.num() / 100.f, ww = r.num() / 100.f, hh = r.num() / 100.f;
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
    } else if (k == 'T') {
      float x = r.num() / 100.f, y = r.num() / 100.f, lh = r.num() / 100.f;
      int font = (int)r.num(), size = (int)r.num();
      long long c = r.num();
      bool esc = r.num() != 0;
      float c0 = r.num() / 100.f, c1 = r.num() / 100.f, c2 = r.num() / 100.f, c3 = r.num() / 100.f;
      std::string t = r.text();
      std::wstring wt = esc ? decode_escapes(t) : wide_of(t);
      IDWriteTextFormat *fmt = format(private_use(wt) ? 4 : font, size);
      if (!fmt) continue;
      rt->PushAxisAlignedClip(D2D1::RectF(c0, c1, c2, c3), D2D1_ANTIALIAS_MODE_ALIASED);
      br->SetColor(color_of(c));
      IDWriteTextLayout *lay = text_layout(fmt, lh, wt);
      if (lay) rt->DrawTextLayout(D2D1::Point2F(x, y), lay, br, D2D1_DRAW_TEXT_OPTIONS_NONE);
      rt->PopAxisAlignedClip();
    } else
      break;
  }
  if (br) br->Release();
  return rt->EndDraw();
}

static void draw(nwin *w) {
  if (!w->rt) return;
  if (draw_ops(w->rt, w->ops) == (HRESULT)D2DERR_RECREATE_TARGET) {
    w->rt->Release();
    w->rt = nullptr;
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
                                                                  D2D1_PRESENT_OPTIONS_IMMEDIATELY),
                              &w->rt);
}

// ---------- events, to OCaml ----------

static const int NW_MOVE = 1, NW_PRESS = 2, NW_RELEASE = 3, NW_WHEEL = 4, NW_LEAVE = 5, NW_TYPED = 6, NW_KEY = 7,
                 NW_SIZE = 8, NW_DOUBLE = 9, NW_DWELL = 10, NW_SIZING = 11, NW_SIZED = 12;
static const UINT_PTR DWELL_TIMER = 11; // the pointer rested: a tooltip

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
  case WM_TIMER:
    if (wp == DWELL_TIMER) {
      KillTimer(h, DWELL_TIMER);
      nw_event(w->wid, NW_DWELL, 0, 0, 0, "");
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
      if (!text.empty()) nw_event(w->wid, NW_TYPED, 0, 0, 0, text);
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
    draw(w);
    QueryPerformanceCounter(&t2);
    if (trace && (t2.QuadPart - t0.QuadPart) * 1000 / f.QuadPart >= 20)
      fprintf(stdout, "  (target %.1f ms, draw %.1f ms)\n", (t1.QuadPart - t0.QuadPart) * 1000.0 / f.QuadPart,
              (t2.QuadPart - t1.QuadPart) * 1000.0 / f.QuadPart), fflush(stdout);
    ValidateRect(w->hwnd, nullptr);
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
  if (wic) wic->CreateBitmap(ww, hh, GUID_WICPixelFormat32bppPBGRA, WICBitmapCacheOnLoad, &bmp);
  ID2D1RenderTarget *rt = nullptr;
  if (bmp)
    d2d->CreateWicBitmapRenderTarget(bmp, D2D1::RenderTargetProperties(D2D1_RENDER_TARGET_TYPE_DEFAULT,
                                                                      D2D1::PixelFormat(DXGI_FORMAT_B8G8R8A8_UNORM, D2D1_ALPHA_MODE_PREMULTIPLIED)),
                                     &rt);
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
      WICPixelFormatGUID fmt = GUID_WICPixelFormat32bppPBGRA;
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
