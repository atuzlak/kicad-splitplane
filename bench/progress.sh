#!/usr/bin/env bash
# Progress of the benchmark run:  watch -n 5 bash bench/progress.sh
cd "$(dirname "$0")/results" 2>/dev/null || { echo "no results yet"; exit 0; }
line() {  # name, log file
  if [ -f "$2" ]; then
    last=$(grep -aE '^(retry )?[0-9]+/[0-9]+' "$2" | tail -1)
    if grep -aq "instances (" "$2"; then echo "  $1: done   (${last:-finished})"; else echo "  $1: running   ${last:-starting}"; fi
  else
    echo "  $1: waiting"
  fi
}
echo "kicad-splitplane benchmark   $(date +%T)"
echo "1. Boards (count done / total, seconds so far)"
line "planted boards        " planted.log
line "random boards         " random.log
line "walled boards         " walled.log
echo "2. Failures again with stronger settings"
line "planted failures      " planted.retry.log
line "walled failures       " walled.retry.log
line "random failures       " random.retry.log
echo
if pgrep -f "splitbench.py (ru[n]|retr[y])" >/dev/null; then echo "status: RUNNING"; else echo "status: FINISHED (or stopped)"; fi
if [ -f real.log ]; then
  echo "3. Real open-source boards: $(grep -ac '^[0-9]*/[0-9]* ' real.log) done of $(grep -a -m1 -o '^[0-9]*/[0-9]*' real.log | cut -d/ -f2), solved so far: $(grep -ac ': solved' real.log)"
  pgrep -f "realboards.py ru[n]" >/dev/null && echo "   real boards: RUNNING" || echo "   real boards: finished"
fi
