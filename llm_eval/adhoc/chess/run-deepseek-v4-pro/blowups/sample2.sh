apt-get update -qq >/dev/null && apt-get install -y -qq gdb >/dev/null 2>&1
mkdir -p /tmp/w && cp -r /work/std /tmp/w/ && cp /b/v_a_nested_noif.ol /tmp/w/app.ol && cd /tmp/w
(ulimit -v 3000000; exec ol check app.ol) >/tmp/o 2>&1 &
p=$!
for t in 5 4; do
  sleep $t
  echo "=== sample"
  gdb -p $p -batch -ex "bt -45" 2>/dev/null | grep -E '^#' | sed -E 's/ \(.*//; s/0x[0-9a-f]+ in //' | uniq -c
done
kill $p
