"""Record today's total of plugin downloads in downloads.json.

    python3 download_stats.py stats/downloads.json COUNT

The file holds the total ("count", what the web page shows when GitHub
refuses to answer), when it was taken ("updated"), and one total per day
("days": {"2026-12-20": 1441, ...}): the total as recorded by the run early
that day (UTC), so the downloads up to the end of the day before. The web page
dates the milestones (1,000, 2,000, ... installs) from it.

GitHub only gives the total of now, so days cannot be filled in later. When
the file has no "days" yet, they are taken from the git history of the file
on the 'stats' branch (one commit a day since 2026-12-16; the checkout needs
the full history for that) and from EARLIER.
"""
import datetime, json, os, subprocess, sys

# Totals from before the daily record began, read off GitHub's release list
# by hand: on the evening of 2026-12-03 and of 2026-12-12, so filed under the
# day after.
EARLIER = {"2026-12-04": 822, "2026-12-13": 1200}


def from_history(path):
    """{day: total} from the commits of `path` in its git repository."""
    folder, name = os.path.split(os.path.abspath(path))
    try:
        log = subprocess.run(["git", "-C", folder, "log", "--reverse", "--format=%H %cs", "--", name],
                             capture_output=True, text=True, check=True).stdout.split("\n")
    except (OSError, subprocess.CalledProcessError):
        return {}
    days = {}
    for line in filter(None, log):
        sha, day = line.split()
        try:
            text = subprocess.run(["git", "-C", folder, "show", f"{sha}:./{name}"],
                                  capture_output=True, text=True, check=True).stdout
            days[day] = int(json.loads(text)["count"])
        except (subprocess.CalledProcessError, ValueError, KeyError, TypeError):
            continue
    return days


def main():
    path, count = sys.argv[1], int(sys.argv[2])
    old = {}
    if os.path.exists(path):
        with open(path) as f:
            old = json.load(f)
    days = old.get("days")
    if days is None:
        days = {**EARLIER, **from_history(path)}
    now = datetime.datetime.now(datetime.timezone.utc)
    # The first run of a day sets its total (the nightly one, early in the
    # day); a later run by hand updates only "count".
    days.setdefault(now.strftime("%Y-%m-%d"), count)
    out = {"count": count, "updated": now.strftime("%Y-%m-%dT%H:%M:%SZ"), "days": dict(sorted(days.items()))}
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
        f.write("\n")


if __name__ == "__main__":
    main()
