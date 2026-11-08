apt-get update -qq >/dev/null && apt-get install -y -qq gdb >/dev/null 2>&1
for spec in t41_app.ol:20 t29_app.ol:4 t25_app.ol:20; do
  f=${spec%%:*}; s=${spec##*:}
  rm -rf /tmp/w; mkdir -p /tmp/w && cp -r /work/std /tmp/w/ && cp /b/$f /tmp/w/app.ol && cd /tmp/w
  (ulimit -v 3000000; exec ol check app.ol >/tmp/o 2>&1) &
  p=$!
  sleep $s
  echo "== $f at ${s}s"
  gdb -p $p -batch -ex "bt 400" 2>/dev/null | grep -E '^#' | sed -E 's/ \(.*//; s/^#[0-9]+ +//; s/0x[0-9a-f]+ in //; s/caml//' | grep -v -E '^(_?[a-z_]+gc|.*minor|.*major|.*alloc|.*heap|.*stw|.*domains|pool_|oldify|scan_|find_frame|do_|poll|<signal)' | uniq -c | head -30
  kill $p 2>/dev/null; wait $p 2>/dev/null; cd /
done
