"""Run under 'lake env python ...' with the pinned mathlib already built."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import generate as g


def check(root, name, source, reject=None):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(source)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
    cmd = ["lean", "-o", str(Path(name).with_suffix(".olean")), name]
    run = subprocess.run(cmd, cwd=root, env=env, capture_output=True,
                         encoding="utf8", errors="replace")
    log = run.stdout + run.stderr
    if reject:
        # An import failure, crash, timeout or syntax error cannot pass this test.
        if run.returncode != 1 or not re.search(
                r"proved that the proposition[\s\S]*is false|[Tt]ype mismatch",
                log):
            raise AssertionError(f"{reject}: expected a proof rejection\n{log[:3000]}")
        print(f"  rejected {reject}", flush=True)
    elif run.returncode:
        raise AssertionError(f"{name}: {log[:3000]}")
    elif name == "Answer.lean":
        match = re.search(r"'Project42.answer' depends on axioms:\s*\[([^\]]*)\]", log)
        if not match or set(match[1].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise AssertionError(f"unexpected axioms\n{log[:3000]}")


def mutations(job, sources):
    def change(file, old, new, label):
        src = sources[file]
        if src.count(old) != 1:
            raise AssertionError(f"missing or ambiguous mutation for {label}")
        return src.replace(old, new), label

    for label, bad in [
        ("wrong result", replace(job, pair="43")),
        ("off by one", replace(job, n=94)),
        ("insufficient terms", replace(job, counts=(64, 22))),
        ("rounding interval crosses an integer", replace(job, guard=2)),
    ]:
        yield dict(g.project(bad))["Answer.lean"], label

    if job.mode == "expanded":
        for dest, label in [(b"Q5_B0.ok", "overlapping segments"), (b"Q5_B32.ok", "gap")]:
            yield change("Answer.lean", b"Q5_B16.ok", dest, label)
        file = "Answer/Q5_B0.lean"
        yield change(file, b"(join\n(leaf 0)\n(leaf 1))", b"(leaf 0)", "missing leaf")
        yield change(file, b"(leaf 1)", b"(leaf 0)", "repeated leaf")
        yield change(file, b"blockValue% 5 0 16", b"blockValue% 5 1 16", "wrong triple")
    else:
        for start, label in [(15, "overlapping segments"), (17, "gap")]:
            yield change("Answer.lean", b"binaryCert 5 4 16 16",
                         f"binaryCert 5 4 {start} 16".encode(), label)
        yield change("Answer.lean", b"binaryCert 5 4 0 16", b"binaryCert 5 3 0 16",
                     "insufficient recursion depth")


def exercise(job, negative=False):
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="p42-check-") as tmp, \
            patch.dict(os.environ, LEAN_NAT_MAX_SIZE=str(job.limit)):
        root = Path(tmp)
        lines = 0
        sources = {}
        for name, data in g.project(job):
            if name == "lean-toolchain":
                (root / name).write_bytes(data)
            elif name.endswith(".lean"):
                lines += data.count(b"\n")
                check(root, name, data)
                if negative:
                    sources[name] = data
        print(f"{job.mode} N={job.n} segments={job.info()['segments']} "
              f"answer={job.pair} lines={lines} time={time.monotonic()-start:.2f}s", flush=True)
        if negative:
            for src, label in mutations(job, sources):
                check(root, "Rejected.lean", src, reject=label)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", metavar="N", type=int,
                        help="time a positive example in each mode, without negative tests")
    args = parser.parse_args()
    for mode in ("expanded", "compact"):
        n = 93 if args.compare is None else args.compare
        job = g.get_job(argparse.Namespace(n=n, guard=12, mode=mode, block_size=8192,
                                           digits=None, reference=None))
        exercise(job)
        if args.compare is None:
            with patch.object(g, "SEGMENT_TERMS", 16):
                exercise(replace(job, block=16), negative=True)
            if mode == "compact":
                with patch.object(g, "SEGMENT_TERMS", 2):
                    # Match the 43 + 13 segment proof structure of the full instance.
                    exercise(g.Job(107, 12, 8192, "08", (86, 26), "compact"))


if __name__ == "__main__":
    main()
