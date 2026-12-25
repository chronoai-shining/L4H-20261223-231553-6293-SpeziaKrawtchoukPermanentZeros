"""Build local Lean modules in import order and replay requested certificate modules."""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import os
import re
import subprocess

parser = ArgumentParser(description=__doc__)
parser.add_argument("--root", type=Path, required=True)
parser.add_argument("--jobs", type=int, default=4)
parser.add_argument("targets", nargs="+")
args = parser.parse_args()
root = args.root.resolve()
deps = {}


def collect(name):
    if name in deps:
        return
    source = root / f"{name}.lean"
    imports = re.findall(r"^import ([A-Za-z0-9.]+)$", source.read_text(), re.MULTILINE)
    deps[name] = [module for module in imports if (root / f"{module}.lean").is_file()]
    for dependency in deps[name]:
        collect(dependency)


def build(name):
    source = root / f"{name}.lean"
    dest = source.with_suffix(".olean")
    mtime = max((root / f"{dep}.olean").stat().st_mtime for dep in deps[name]) if deps[name] else 0
    if dest.is_file() and dest.stat().st_mtime >= max(source.stat().st_mtime, mtime):
        return name, True, True
    with source.with_suffix(".log").open("w") as log:
        result = subprocess.run(
            ["lean", "-j1", "-DwarningAsError=true", "-t0", f"--root={root}", "-o", str(dest), str(source)],
            stdout=log, stderr=subprocess.STDOUT, check=False,
        )
    return name, result.returncode == 0, False


for name in args.targets:
    collect(name)
todo = set(deps)
done = set()
reused = 0
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    active = {}
    while todo or active:
        ready = sorted(name for name in todo if all(dep in done for dep in deps[name]))
        for name in ready[:args.jobs-len(active)]:
            active[pool.submit(build, name)] = name
            todo.remove(name)
        if not active:
            raise SystemExit(f"Never triggered dependencies of {sorted(todo)}")
        ready_results, _ = wait(active, return_when=FIRST_COMPLETED)
        for job in ready_results:
            active.pop(job)
            name, okay, cached = job.result()
            if not okay:
                source_log = (root / f"{name}.log").read_text()
                raise SystemExit(f"Failed {name}\n{source_log[:8000]}")
            done.add(name)
            reused += cached
            if len(done) % 25 == 0 or name in args.targets:
                print(f"{len(done)}/{len(deps)} built, {reused} reused, latest {name}", flush=True)
for name in args.targets:
    with (root / f"{name}-leanchecker.log").open("w") as log:
        subprocess.run(["leanchecker", name], stdout=log, stderr=subprocess.STDOUT, check=True)
    print(f"Replayed {name}", flush=True)
