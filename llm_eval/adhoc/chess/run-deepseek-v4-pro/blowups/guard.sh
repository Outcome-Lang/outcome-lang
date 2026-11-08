for lim in 3072 120 40; do
  rm -rf /tmp/w; mkdir -p /tmp/w && cp -r /work/std /tmp/w/ && cp /b/t51_app.ol /tmp/w/app.ol && cd /tmp/w
  s=$(date +%s); timeout 200 /olx check app.ol --strict --check-mb $lim >/tmp/o 2>&1; e=$?
  echo "== limit $lim: exit $e secs $(( $(date +%s) - s )) peakMB $(( $(cat /sys/fs/cgroup/memory.peak) / 1048576 ))"; grep -v "proved:" /tmp/o | head -6 | cut -c1-330
  cd /
done
