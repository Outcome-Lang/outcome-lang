apt-get update -qq >/dev/null && apt-get install -y -qq gdb >/dev/null 2>&1
mkdir -p /tmp/w && cp -r /work/std /tmp/w/ && cp /b/v_a_nested_noif.ol /tmp/w/app.ol && cd /tmp/w
ol check app.ol >/tmp/o 2>&1 &
p=$!
for t in 15 20 25; do
  sleep $t
  echo "=== rssMB=$(( $(grep VmRSS /proc/$p/status | awk '{print $2}') / 1024 ))"
  gdb -p $p -batch -ex bt 2>/dev/null | grep -E '^#' | sed -E 's/ \(.*//; s/0x[0-9a-f]+ in //' | head -40
done
kill $p
