for f in t41_app.ol; do
  rm -rf /tmp/w; mkdir -p /tmp/w && cp -r /work/std /tmp/w/ && cp /b/$f /tmp/w/app.ol && cd /tmp/w
  s=$(date +%s); timeout 280 /olx check app.ol --strict --check-mb 150 >/tmp/o 2>&1; e=$?
  echo "== $f: exit $e secs $(( $(date +%s) - s ))"; grep -v "proved:" /tmp/o | grep -E -i "MB|gave up|stopped|error|cannot" | head -5 | cut -c1-400
  cd /
done
