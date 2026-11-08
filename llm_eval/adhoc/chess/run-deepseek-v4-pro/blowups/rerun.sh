for f in v_a_nested_noif.ol t25_app.ol t29_app.ol t31_app.ol t33_app.ol t41_app.ol t43_app.ol t45_app.ol t47_app.ol t51_app.ol t55_app.ol t59_app.ol t68_app.ol t70_ok_app.ol; do
  rm -rf /tmp/w; mkdir -p /tmp/w && cp -r /work/std /tmp/w/ && cp /b/$f /tmp/w/app.ol && cd /tmp/w
  s=$(date +%s); (ulimit -v 3000000; timeout 120 /olx check app.ol --strict >/tmp/o 2>&1); e=$?
  echo "== $f exit $e secs $(( $(date +%s) - s )): $(grep -m1 -E 'error|cannot|^ok|line [0-9]+' /tmp/o | cut -c1-150)"
  cd /
done
