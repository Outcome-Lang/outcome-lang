#!/usr/bin/env python3
# Records real programs for term_conform: each scenario runs a program in a
# pseudo-terminal of a given size (TERM=xterm-256color, UTF-8), types its
# keys with pauses, and writes what the program printed as cases/prog_NAME.case
# (a first line "COLS ROWS", then chunks: length, newline, bytes), stopping
# while the program still runs (its screen is what is compared).
#
# Run in a Linux container with the programs (Debian bookworm: vim-nox htop
# tmux less mc dialog python3), the term_conf directory mounted:
#   docker run --rm -v "$PWD":/c -w /c debian-with-programs python3 record.py [NAME...]
# then make the goldens: node xterm_dump.js cases/prog_*.case
import os
import pty
import select
import signal
import struct
import fcntl
import sys
import termios
import time

ESC = b'\x1b'


def record(name, cmd, cols, rows, keys, settle=0.6, env=None):
    pid, fd = pty.fork()
    if pid == 0:
        fcntl.ioctl(0, termios.TIOCSWINSZ, struct.pack('HHHH', rows, cols, 0, 0))
        e = dict(os.environ)
        e.update({'TERM': 'xterm-256color', 'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', 'HOME': '/tmp/home'})
        e.pop('COLUMNS', None)
        e.pop('LINES', None)
        if env:
            e.update(env)
        os.makedirs('/tmp/home', exist_ok=True)
        os.chdir('/tmp/work')
        os.execvpe(cmd[0], cmd, e)
    chunks = []

    def drain(t):
        end = time.time() + t
        while True:
            left = end - time.time()
            if left <= 0:
                return
            r, _, _ = select.select([fd], [], [], left)
            if fd in r:
                try:
                    b = os.read(fd, 65536)
                except OSError:
                    return
                if not b:
                    return
                chunks.append(b)

    for delay, k in keys:
        drain(delay)
        os.write(fd, k)
    drain(settle)
    os.kill(pid, signal.SIGKILL)
    os.waitpid(pid, 0)
    out = [f'{cols} {rows}\n'.encode()]
    for c in chunks:
        out.append(f'{len(c)}\n'.encode())
        out.append(c)
    with open(os.path.join('cases', f'prog_{name}.case'), 'wb') as f:
        f.write(b''.join(out))
    print(f'prog_{name}: {len(chunks)} chunks, {sum(map(len, chunks))} bytes')


def setup():
    os.makedirs('/tmp/work', exist_ok=True)
    with open('/tmp/work/long.txt', 'w') as f:
        for i in range(200):
            f.write(f'line {i:3d}: the quick brown fox jumps over the lazy dog {"x" * (i % 50)}\n')
    with open('/tmp/work/prog.c', 'w') as f:
        f.write('#include <stdio.h>\n\n/* a comment */\nint main(int argc, char **argv) {\n'
                + ''.join(f'    printf("%d: {"wide 日本語" if i % 7 == 0 else "hello"}\\n", {i});\n' for i in range(60))
                + '    return 0;\n}\n')
    with open('/tmp/work/menu.sh', 'w') as f:
        f.write('dialog --title "Pick" --menu "Choose one:" 15 40 4 a "First" b "Second" c "Third 日本" d "Fourth"\n')


S = 0.4  # a pause between keys
SCENARIOS = {
    # vim: scrolling (scroll regions, insert/delete lines), line numbers, colors
    'vim_scroll': (['vim', '-u', 'NONE', '-N', '+set nu', 'long.txt'], 80, 24,
                   [(1.0, b'\x06'), (S, b'\x06'), (S, b'\x02'), (S, b'15j'), (S, b'\x05\x05\x05'), (S, b'\x19\x19'),
                    (S, b'G'), (S, b'gg'), (S, b'/fox 1\r')]),
    'vim_edit': (['vim', '-u', 'NONE', '-N', 'long.txt'], 80, 24,
                 [(1.0, b'5G'), (S, b'onew line here \xe6\x97\xa5\xe6\x9c\xac\x1b'), (S, b'dd'), (S, b'3dd'), (S, b'p'),
                  (S, b'Oinserted above\x1b'), (S, b'10x'), (S, b'u'), (S, b':s/fox/FOX/\r')]),
    'vim_syntax': (['vim', '-u', 'NONE', '-N', '+syntax on', '+set t_Co=256', '+set ls=2', 'prog.c'], 100, 30,
                   [(1.0, b'\x04'), (S, b'\x04'), (S, b'\x15'), (S, b':vsplit\r'), (S, b'\x17l'), (S, b'40G'),
                    (S, b':split\r'), (S, b'\x17j'), (S, b'G')]),
    # less: pages, back, search (with the highlighted matches)
    'less': (['less', 'long.txt'], 80, 24, [(0.8, b' '), (S, b' '), (S, b'b'), (S, b'/fox\r'), (S, b'n'), (S, b'j' * 5),
                                           (S, b'k' * 2)]),
    # htop: a full-screen display of colors and bars
    'htop': (['htop'], 120, 35, [(2.5, b'')]),
    'htop_tree': (['htop'], 100, 30, [(1.5, b't'), (1.5, b'')]),
    # tmux: panes (scroll regions inside a pane, the status line)
    'tmux': (['tmux', '-f', '/dev/null', 'new-session'], 90, 28,
             [(1.5, b'seq 1 40\r'), (S, b'\x02%'), (1.0, b'printf "\\033[1;31mred\\033[0m \\xe6\\x97\\xa5\\n"; ls -la /\r'),
              (S, b'\x02"'), (1.0, b'seq 1 100\r'), (S, b'\x02o'), (S, b'echo back\r')], 1.0),
    # mc: two panels, the menu
    'mc': (['mc', '--nosubshell'], 100, 30, [(2.0, b''), (S, b'\x1b9'), (S, b'\x1b[B')]),
    # dialog: a menu
    'dialog': (['sh', 'menu.sh'], 60, 20, [(1.0, b'\x1b[B'), (S, b'\x1b[B')]),
    # bash: colored ls, a long command line wrapping, readline editing
    'bash': (['bash', '--norc', '-i'], 60, 15,
             [(0.5, b'ls --color=always -la /usr\r'), (S, b'echo ' + b'abcdefghij' * 9),
              (S, b'\x1b[D' * 20), (S, b'XYZ'), (S, b'\x01'), (S, b'# '), (S, b'\r'),
              (S, b'printf "\\t1\\t2\\t3\\n\\e[7minverse\\e[0m \\e[4munder\\e[0m \\e[38;5;208morange\\e[0m\\n"\r'),
              (S, b'clear\r'), (S, b'printf "after clear\\n"\r')]),
    # python's REPL (its own line editing)
    'python': (['python3', '-q'], 70, 12,
               [(0.8, b'for i in range(30): print(i, "\xe2\x94\x80" * i)\r'), (S, b'\r'), (1.0, b'"x" * 150\r'),
                (S, b'1 +'), (S, b'\x1b[D\x1b[D'), (S, b'2')]),
}

if __name__ == '__main__':
    setup()
    names = sys.argv[1:] or list(SCENARIOS)
    for n in names:
        sc = SCENARIOS[n]
        record(n, *sc)
