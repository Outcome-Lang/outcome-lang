// The synthetic cases of term_conform, written as cases/NAME.case (see
// xterm_dump.js for the format). Each case is a list of chunks, each fed
// as one write (and to std/term.ol as one tick).
//
//   node gen_cases.js        (then: node xterm_dump.js cases/*.case)

const fs = require('fs');
const path = require('path');

const E = '\x1b';
const C = E + '[';
const lines = (n, w) => Array.from({ length: n }, (_, i) => String.fromCharCode(65 + (i % 26)).repeat(w)).join('\r\n');
const fill = (rows, cols) => C + 'H' + lines(rows, cols).replace(/\r\n/g, '\r\n');
// a screen of distinct characters to see what moves where
const grid = (rows, cols) =>
  C + 'H' + Array.from({ length: rows }, (_, y) => Array.from({ length: cols }, (_, x) => String.fromCharCode(97 + ((x + y * 3) % 26))).join('')).join('\r\n');

const cases = {};
const add = (name, cols, rows, ...chunks) => { cases[name] = { cols, rows, chunks }; };

// ---- text, CR, LF, BS ----
add('text_basic', 20, 6, 'hello\r\nworld');
add('crlf_edges', 20, 6, 'abc\rX\n\nY\r\r\nZ\n\rW');
add('lf_keeps_column', 20, 6, 'abc\ndef\nghi');
add('bs_edges', 20, 6, 'abc\b\bX\r\n\b\b\bY\r\n' + 'Q'.repeat(20) + '\bZ');
add('bs_at_col0', 20, 6, '\r\nab\b\b\b\bc');
add('vt_ff', 20, 6, 'ab\x0bcd\x0cef');
add('nul_ignored', 20, 6, 'a\x00b\x00\x00c');
add('bell', 20, 6, 'a\x07b\x07');

// ---- cursor movement ----
add('cuu_cud', 20, 6, C + '4;5H' + 'x' + C + 'Ay' + C + '2Az' + C + '9Aw' + C + 'Bq' + C + '3Br' + C + '99Bs');
add('cuf_cub', 20, 6, C + '2;1H' + C + 'Ca' + C + '3Cb' + C + '99Cc' + C + 'Dd' + C + '5De' + C + '99Df');
add('cursor_zero_params', 20, 6, C + '3;3Hx' + C + '0Ay' + C + '0Bz' + C + '0Cw' + C + '0Dv');
add('cup_hvp', 20, 6, C + '3;5H*' + C + 'H+' + C + ';7H-' + C + '4H=' + C + '99;99H@' + C + '2;3f#' + C + '0;0H!');
add('cha_vpa', 20, 6, C + '5Ga' + C + '3db' + C + '99Gc' + C + '99dd' + C + '0Ge' + C + '2`f');
add('cnl_cpl', 20, 6, C + '3;5Hx' + C + 'Ey' + C + '2Fz' + C + '9Ew' + C + '9Fv');
add('hpr_vpr', 20, 6, C + '2;2H' + C + '3ax' + C + '2ey');
add('cup_leading_zeros', 20, 6, C + '003;004Hx' + C + '1;;H' + 'y');

// ---- erasing ----
for (const p of ['', '0', '1', '2']) add('ed_' + (p || 'none'), 10, 5, grid(5, 10) + C + '3;5H' + C + p + 'J' + 'Z');
add('ed_3', 10, 5, lines(9, 4) + '\r\n' + C + '3J' + 'Z');
for (const p of ['', '0', '1', '2']) add('el_' + (p || 'none'), 10, 5, grid(5, 10) + C + '3;5H' + C + p + 'K' + 'Z');
add('erase_bce', 10, 5, grid(5, 10) + C + '44m' + C + '2;3H' + C + 'K' + C + '4;1H' + C + '1J' + C + '0m' + 'z');
add('erase_bce_attrs', 10, 5, grid(5, 10) + C + '1;4;31;42m' + C + '2;3H' + C + 'K' + C + '3;1H' + C + '3X' + C + '0m');
add('el_pending_wrap', 10, 5, '0123456789' + C + 'K');
add('ed_keeps_cursor', 10, 5, grid(5, 10) + C + '3;4H' + C + '2J' + 'X');

// ---- inserting and deleting ----
add('ich', 10, 5, grid(5, 10) + C + '1;3H' + C + '@' + C + '2;3H' + C + '3@' + C + '3;3H' + C + '99@' + C + '4;10H' + C + '2@');
add('dch', 10, 5, grid(5, 10) + C + '1;3H' + C + 'P' + C + '2;3H' + C + '3P' + C + '3;3H' + C + '99P' + C + '4;10H' + C + '2P');
add('ech', 10, 5, grid(5, 10) + C + '1;3H' + C + 'X' + C + '2;3H' + C + '3X' + C + '3;3H' + C + '99X' + C + '4;1H' + C + '0X');
add('il_dl', 10, 6, grid(6, 10) + C + '2;3H' + C + 'L' + C + '5;1H' + C + '2M');
add('il_many', 10, 6, grid(6, 10) + C + '3;3H' + C + '99L');
add('dl_many', 10, 6, grid(6, 10) + C + '3;3H' + C + '99M');
add('ich_bce', 10, 5, grid(5, 10) + C + '41m' + C + '1;3H' + C + '2@' + C + '2;3H' + C + '2P' + C + 'm');
add('il_bce', 10, 5, grid(5, 10) + C + '42m' + C + '2;3H' + C + 'L' + C + '4;1H' + C + 'M' + C + 'm');
add('rep', 20, 6, 'ab' + C + '3b' + '\r\n' + '-' + C + '25b');

// ---- scroll regions ----
add('stbm_lf', 10, 6, grid(6, 10) + C + '2;4r' + C + '4;1H' + '\n1\n2\n3');
add('stbm_ri', 10, 6, grid(6, 10) + C + '2;4r' + C + '2;1H' + E + 'M' + 'x' + E + 'M' + 'y');
add('stbm_ind_nel', 10, 6, grid(6, 10) + C + '3;5r' + C + '5;3H' + E + 'Da' + E + 'Eb');
add('stbm_homes', 10, 6, C + '3;5H' + 'x' + C + '2;4r' + 'y');
add('stbm_outside_lf', 10, 6, grid(6, 10) + C + '2;3r' + C + '6;1H' + '\nX\nY');
add('stbm_above_lf', 10, 6, grid(6, 10) + C + '3;5r' + C + '1;1H' + '\nX\nY\nZ\nW\nV');
add('stbm_wrap_text', 10, 6, grid(6, 10) + C + '2;4r' + C + '4;1H' + 'abcdefghijklmnopqrstuvwxyz');
add('stbm_cuu_cud', 10, 6, C + '2;4r' + C + '3;3H' + C + '9Aa' + C + '9Bb' + C + '6;1H' + C + '9Ac' + C + '1;1H' + C + '9Bd');
add('stbm_il_dl', 10, 6, grid(6, 10) + C + '2;4r' + C + '3;1H' + C + 'L' + C + '2;1H' + C + '2M' + C + '6;1H' + C + 'L');
add('stbm_su_sd', 10, 6, grid(6, 10) + C + '2;5r' + C + '2S' + C + 'T');
add('su_sd_full', 10, 6, grid(6, 10) + C + 'S' + C + '2T');
add('stbm_invalid', 10, 6, grid(6, 10) + C + '4;2r' + C + '6;1H' + '\nX' + C + '5;5r' + C + '6;1H' + '\nY');
add('stbm_reset', 10, 6, C + '2;3r' + C + 'r' + C + '6;1H' + '\nX');
add('stbm_scrollback', 10, 5, lines(4, 3) + C + '2;5r' + C + '5;1H' + '\n\n\nE');
add('stbm_top_scrollback', 10, 5, lines(5, 3) + C + '1;3r' + C + '3;1H' + '\nX\nY');

// ---- autowrap ----
add('wrap_exact_cr', 10, 4, '0123456789\rX');
add('wrap_exact_lf', 10, 4, '0123456789\nX');
add('wrap_over', 10, 4, '0123456789ab');
add('wrap_pending_cup', 10, 4, '0123456789' + C + '3;3HX');
add('wrap_pending_bs', 10, 4, '0123456789\bX');
add('wrap_pending_cuf', 10, 4, '0123456789' + C + 'CX');
add('wrap_pending_cub', 10, 4, '0123456789' + C + 'DX');
add('wrap_pending_text', 10, 4, '0123456789' + C + '31mX');
add('wrap_pending_scroll', 10, 3, '\n\n0123456789X');
add('wrap_long', 10, 4, 'abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJ');
add('wrap_off', 10, 4, C + '?7l' + '0123456789abc\r\n' + 'xy' + C + '?7h' + C + '3;1H0123456789abc');
add('wrap_pending_decsc', 10, 4, '0123456789' + E + '7' + C + 'H' + E + '8' + 'X');
add('wrap_pending_cr_lf_chunks', 10, 4, '0123456789', '\r\n', 'X');
add('wrap_insert_mode', 10, 4, 'abcdefgh' + C + '4h' + C + '1;3H' + 'XYZ');

// ---- tabs ----
add('tab_basic', 30, 4, 'a\tb\tc\r\n\t\tx');
add('tab_end', 20, 4, '\t\t\t\t\tX' + '\r\n' + 'abcdefghijklmnopqrs\tY');
add('tab_set_clear', 30, 4, C + '5G' + E + 'H' + C + '1G' + '\tA' + C + 'g' + C + '1G\tB' + '\r\n' + C + '3g' + '\tC');
add('tab_cht_cbt', 30, 4, C + '2I' + 'a' + C + 'Z' + 'b' + C + '3Z' + 'c' + C + '9Ix');
add('tab_pending_wrap', 10, 4, '0123456789\tX');

// ---- SGR ----
add('sgr_basic', 40, 4,
  C + '1mB' + C + '2mD' + C + '3mI' + C + '4mU' + C + '5mK' + C + '7mR' + C + '8mH' + C + '9mS' + C + '0mN' +
  '\r\n' + C + '1;2;3;4;5;7;8;9mA' + C + '22mb' + C + '23mc' + C + '24md' + C + '25me' + C + '27mf' + C + '28mg' + C + '29mh');
add('sgr_colors16', 40, 4,
  [30, 31, 32, 33, 34, 35, 36, 37].map((c) => C + c + 'm' + 'x').join('') + C + '39m' + 'd' +
  [40, 41, 42, 43, 44, 45, 46, 47].map((c) => C + c + 'm' + 'y').join('') + C + '49m' + 'e' + '\r\n' +
  [90, 91, 92, 93, 94, 95, 96, 97].map((c) => C + c + 'm' + 'z').join('') +
  [100, 101, 102, 103, 104, 105, 106, 107].map((c) => C + c + 'm' + 'w').join('') + C + 'm' + 'n');
add('sgr_256', 30, 4, C + '38;5;0ma' + C + '38;5;15mb' + C + '38;5;16mc' + C + '38;5;196md' + C + '38;5;255me' +
  C + '48;5;1mf' + C + '48;5;232mg' + C + '38;5;9;48;5;10mh' + C + 'mi');
add('sgr_truecolor', 30, 4, C + '38;2;255;128;0ma' + C + '48;2;1;2;3mb' + C + '38;2;0;0;0mc' + C + '39;49md' +
  C + '1;38;2;10;20;30;4me' + C + 'mf');
add('sgr_colon', 30, 4, C + '38:2::255:0:0ma' + C + '38:5:33mb' + C + '48:5:200mc' + C + '4:3md' + C + '4:0me' + C + 'mf' +
  C + '38:2:1:2:3mg' + C + 'mh');
add('sgr_reset_forms', 30, 4, C + '1;31mA' + C + 'mB' + C + '1;31mC' + C + ';mD' + C + '1;31mE' + C + '0;32mF' + C + '1;mG' + C + 'mH');
add('sgr_unknown', 30, 4, C + '1;31;6;26;50;73mA' + C + '0mB' + C + '38;5mC' + C + '0mD');
add('sgr_21_double', 30, 4, C + '21mA' + C + '24mB' + C + '1m' + C + '21mC' + C + 'm');
add('sgr_bold_dim_22', 30, 4, C + '1;2mA' + C + '22mB' + C + '2mC' + C + '1mD' + C + 'm');
add('sgr_private_ignored', 30, 4, C + '>4;2m' + 'A' + C + '?1m' + 'B');
add('sgr_inverse_erase', 20, 4, C + '7m' + C + 'K' + 'ab' + C + 'm');

// ---- save and restore ----
add('decsc_decrc', 20, 6, C + '3;4H' + C + '1;31m' + E + '7' + C + 'H' + C + '0mx' + E + '8' + 'y');
add('csi_s_u', 20, 6, C + '3;4H' + C + '4m' + C + 's' + C + 'H' + C + '0mx' + C + 'u' + 'y');
add('decrc_without_decsc', 20, 6, C + '3;4H' + E + '8' + 'x');
add('decsc_origin', 20, 6, C + '2;5r' + C + '?6h' + E + '7' + C + '?6l' + C + 'H' + E + '8' + C + 'Hx');

// ---- alternate screens ----
add('alt_1049', 20, 6, 'main1\r\nmain2' + C + '?1049h' + 'alt' + C + '3;3H' + 'here', C + '?1049l' + 'back');
add('alt_1049_shown', 20, 6, 'main1\r\nmain2' + C + '?1049h' + C + '31m' + 'alt' + C + '2;2Hhere');
add('alt_47', 20, 6, 'main' + C + '?47h' + 'alt' + C + '?47l' + 'back');
add('alt_1047', 20, 6, 'main' + C + '?1047h' + 'alt' + C + '?1047l' + 'back');
add('alt_twice', 20, 6, 'main' + C + '?1049h' + 'one' + C + '?1049h' + 'two' + C + '?1049l' + 'back');
add('alt_scroll_no_sb', 10, 4, 'm1\r\nm2' + C + '?1049h' + lines(8, 3) + C + '?1049l');
add('alt_cursor_restore', 20, 6, C + '4;7H' + C + '?1049h' + C + 'H' + 'x' + C + '?1049l' + 'y');
add('alt_off_when_main', 20, 6, 'abc' + C + '?1049l' + 'd');

// ---- origin and insert ----
add('origin_mode', 10, 6, C + '2;4r' + C + '?6h' + C + 'Ha' + C + '2;2Hb' + C + '9;1Hc' + C + '?6l' + C + 'Hd');
add('origin_dsr', 10, 6, C + '2;4r' + C + '?6h' + C + '2;3H' + C + '6n');
add('insert_mode', 20, 4, 'abcdef' + C + '1;3H' + C + '4h' + 'XY' + C + '4l' + 'Z');
add('insert_mode_overflow', 10, 4, '0123456789' + C + '1;5H' + C + '4h' + 'ABC');

// ---- wide and combining characters ----
add('wide_cjk', 20, 4, 'a日本b\r\n中文字');
add('wide_last_column', 10, 4, '012345678日' + '\r\n' + '01234567日x');
add('wide_emoji', 20, 4, 'x\u{1F600}y\u{1F680}z\r\n✅ok \u{1F44D}');
add('wide_overwrite_half', 20, 4, '日本語' + C + '1;2H' + 'x' + C + '2;1H' + '日本' + C + '2;1H' + 'y');
add('wide_dch', 20, 4, 'a日本b' + C + '1;2H' + C + 'P');
add('wide_wrap_long', 10, 4, '日本語日本語日本語');
add('combining', 20, 4, 'éx\r\näḅc\r\n日́z');
add('combining_at_wrap', 10, 4, '012345678éx');
add('zwj_emoji', 20, 4, 'a\u{1F468}‍\u{1F469}b');
add('vs16', 20, 4, 'a❤️b☺️c');
add('utf8_split', 20, 4, '\xe6', '\x97\xa5\xe6\x9c', '\xac', 'b');
add('box_drawing', 20, 4, '┌─┐\r\n│x│\r\n└─┘ ✓ é');

// ---- character sets ----
add('dec_graphics', 20, 4, E + '(0' + 'lqqk\r\nx  x\r\nmqqj' + E + '(B' + 'lqk');
add('dec_graphics_g1', 20, 4, E + ')0' + '\x0e' + 'lqk' + '\x0f' + 'lqk');

// ---- sequences cut across chunks ----
add('split_csi', 20, 4, 'a' + C + '3', '1mb' + C, '0mc');
add('split_esc', 20, 4, 'a' + E, '[1mb');
add('split_osc', 20, 4, E + ']0;ti', 'tle\x07x');
add('split_osc_st', 20, 4, E + ']2;abc' + E, '\\y');

// ---- replies ----
add('dsr_cpr', 20, 6, C + '3;7H' + C + '6n' + C + '5n');
add('dsr_cpr_pending_wrap', 10, 4, '0123456789' + C + '6n');
add('da1', 20, 4, C + 'c' + C + '0c');

// ---- titles, modes, reset ----
add('osc_title', 20, 4, E + ']0;first\x07' + E + ']2;second' + E + '\\' + E + ']1;icon\x07x');
add('osc_unknown', 20, 4, E + ']8;;http://x\x07link' + E + ']8;;\x07 ' + E + ']133;A\x07z');
add('modes_private', 20, 4, C + '?1h' + C + '?2004h' + C + '?1000h' + C + '?1006h' + C + '?1004h' + C + '?25l' + E + '=' + 'x');
add('modes_off', 20, 4, C + '?1h' + C + '?2004h' + C + '?1000h' + C + '?1006h' + C + '?1004h' + C + '?25l' + E + '=' +
  C + '?1l' + C + '?2004l' + C + '?1000l' + C + '?1006l' + C + '?1004l' + C + '?25h' + E + '>');
add('modes_multi', 20, 4, C + '?1;2004;25l' + C + '?1;2004h');
add('ris', 20, 4, 'abc' + C + '31m' + C + '2;3r' + C + '?1h' + E + 'c' + 'x');
add('decaln', 10, 4, E + '#8' + C + '2;2H' + 'x');
add('decstr', 20, 4, 'abc' + C + '31m' + C + '4h' + C + '!p' + 'x');
add('cursor_style_ignored', 20, 4, 'a' + C + '2 q' + 'b' + C + '?12h' + 'c');
add('csi_intermediate_ignored', 20, 4, 'a' + C + '1"q' + 'b' + C + "0'~" + 'c');
add('scrollback_many', 10, 4, lines(15, 5));
add('scrollback_styles', 10, 3, C + '31m' + 'r1\r\n' + C + '42m' + 'r2' + C + 'K' + '\r\nr3\r\nr4\r\n' + C + 'm' + 'r5');
add('wide_last_column_over', 10, 4, 'ABCDEFGHIJ\r' + '012345678日');
add('wide_insert_mode', 10, 4, 'a日本bcdef' + C + '4h' + C + '1;1H' + 'xy');
add('wide_ich_end', 10, 4, '01234567日' + C + '1;1H' + C + '@');
add('wide_erase_half', 10, 4, 'a日本b' + C + '1;3H' + C + 'K' + '\r\n' + 'a日本b' + C + '2;3H' + C + '1K');
add('rep_after_ctl', 20, 4, 'a\r' + C + '3b' + '\r\n' + 'b' + C + '1m' + C + '2b' + '\r\n' + 'c' + C + 'H' + C + '2b');
add('rep_wide', 20, 4, '日' + C + '3b');
add('dec_graphics_all', 40, 4, E + '(0' + '_`abcdefghijklmnopqrstuvwxyz{|}~' + E + '(B' + '_`az');
add('dec_graphics_rep', 20, 4, E + '(0' + 'q' + C + '5b' + E + '(B' + 'x');
add('ctl_unknown', 20, 4, 'a\x01b\x02c\x0e\x0fd\x1ce\x7ff\x10g');
add('tab_utf8_mixed', 30, 4, 'é\tb日\tc\r\nx\t──\ty');
add('tab_after_resetstops', 30, 4, C + '3g' + E + 'H' + C + '10G' + E + 'H' + C + '1G' + '\tA\tB\tC');
add('ed3_keeps_screen', 10, 4, lines(6, 3) + C + '3J' + '\r\nX');
add('clear_cmd', 10, 4, lines(6, 3) + C + 'H' + C + '2J' + C + '3J' + 'X');
add('decom_home', 10, 6, C + '3;5r' + C + '4;4H' + C + '?6h' + 'a' + C + '?6l' + 'b');
add('vpa_origin', 10, 6, C + '2;4r' + C + '?6h' + C + '2dX' + C + '9dY');
add('alt_1049_saves_pen', 20, 4, C + '31m' + C + '?1049h' + C + '32m' + 'a' + C + '?1049l' + 'b');
add('alt_47_keeps_pen', 20, 4, C + '31m' + C + '?47h' + C + '32m' + 'a' + C + '?47l' + 'b');
add('dch_ich_pending_wrap', 10, 4, '0123456789' + C + 'P' + 'X');
add('cr_bs_in_one', 20, 4, 'abc\b\b\rx\r\n\ty\bz');
add('sgr_many_params', 30, 4, C + '1;2;3;4;5;7;9;31;42m' + 'a' + C + '22;23;24;25;27;29;39;49m' + 'b');
add('sgr_38_5_then_more', 30, 4, C + '38;5;100;1;48;2;1;2;3;4m' + 'a' + C + 'm');
add('cuf_between_words', 30, 4, C + '1m' + C + '3;2HAccessing' + C + '1Cworkspace:' + C + 'm');
add('cuf_plain', 30, 4, 'ab' + C + '1Ccd' + C + '2Ce');
add('cuf_slow_path', 30, 4, E + ']0;t\x07' + C + '1m' + C + '3;2HAccessing' + C + '1Cworkspace:' + 'x\ty');
add('index_bottom', 10, 4, C + '4;1H' + E + 'Dx' + E + 'Ey');
add('ri_top', 10, 4, 'abc\r\ndef' + C + 'H' + E + 'Mx');

const out = path.join(__dirname, 'cases');
fs.mkdirSync(out, { recursive: true });
for (const [name, c] of Object.entries(cases)) {
  // chunks given with \xNN for raw bytes are binary strings; the rest UTF-8
  const bufs = c.chunks.map((s) => (/^[\x00-\xff]*$/.test(s) && /[\x80-\xff]/.test(s) ? Buffer.from(s, 'latin1') : Buffer.from(s, 'utf8')));
  const parts = [Buffer.from(`${c.cols} ${c.rows}\n`)];
  for (const b of bufs) parts.push(Buffer.from(`${b.length}\n`), b);
  fs.writeFileSync(path.join(out, name + '.case'), Buffer.concat(parts));
}
console.log(Object.keys(cases).length + ' cases');
