apt-get update -qq >/dev/null && apt-get install -y -qq gdb >/dev/null 2>&1
for f in t25_app.ol t29_app.ol t33_app.ol t41_app.ol t43_app.ol t47_app.ol t51_app.ol t55_app.ol t59_app.ol; do
  rm -rf /tmp/w; mkdir -p /tmp/w && cp -r /work/std /tmp/w/ && cp /b/$f /tmp/w/app.ol && cd /tmp/w
  (ulimit -v 3000000; exec ol check app.ol >/tmp/o 2>&1) &
  p=$!
  sleep 25
  if kill -0 $p 2>/dev/null; then
    echo "== $f running at 25s:" $(gdb -p $p -batch -ex "bt -14" 2>/dev/null | grep -E '^#' | sed -E 's/ \(.*//; s/^#[0-9]+ +//; s/0x[0-9a-f]+ in //; s/caml//' | grep -v -E 'Stdlib|startup|caml_main|^main|signal|program' | uniq | tr '\n' ' ')
    kill $p; wait $p 2>/dev/null
  else
    wait $p; echo "== $f finished in <25s, exit $?: $(tail -c 150 /tmp/o | tr '\n' ' ')"
  fi
  cd /
done
