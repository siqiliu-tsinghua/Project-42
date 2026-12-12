"""Emit a Lean project for digits N-1 and N of pi, i.e. floor(10^N * pi) mod 100.

    python generate.py 93 --verify
    python generate.py 93 --mode compact --verify
    python generate.py 999999911 --plan
    python generate.py 999999911 --preflight
    python generate.py 999999911 --stream-test
    python generate.py 999999911

Generation needs Python 3.10+ only. Verification needs Lean, Lake and mathlib.
The optional positions.txt.xz index supplies candidates for 42. It never enters the proof.
"""

from __future__ import annotations

import argparse
import hashlib
import inspect
import json
import lzma
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from decimal import Decimal, localcontext, ROUND_CEILING
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
POSITIONS = HERE / "positions.txt.xz"
TARGET = 999_999_911
FAN_IN = 16
# Keep each serialized triple small. The remaining layers are symbolic products.
CACHE_TERMS = 1 << 22
# At a billion decimals, M times an entire branch exceeds the size supported
# by some GMP builds. Bound the denominator before applying the scale M.
SEGMENT_TERMS = 1 << 24
DEFAULT_LIMIT = 128 << 20


def terms(q: int, precision: int) -> int:
    """Select an even cutoff. The generated theorem checks the exact inequality."""
    with localcontext() as ctx:
        ctx.prec = 50
        t = (Decimal(precision) / Decimal(q).log10() - 1) / 4
        n = 2 * int(t.to_integral_value(rounding=ROUND_CEILING))
    return max(2, n)


def reference_pair(path: Path, n: int) -> str:
    with path.open("rb") as f:
        if f.read(2) != b"3.":
            raise ValueError(f"{path} must start with ASCII '3.'")
        # Two bytes for "3.", followed by n-2 digits before the pair.
        f.seek(n)
        s = f.read(2)
    if len(s) != 2 or not s.isdigit():
        raise ValueError(f"{path} has no digit pair ending at {n}")
    return s.decode("ascii")


def listed(n: int) -> bool:
    """Search the sorted index without extracting it to disk."""
    plain = POSITIONS.with_suffix("")
    if plain.is_file():
        return listed_in_text(plain, n)
    if not POSITIONS.is_file():
        return False
    try:
        with lzma.open(POSITIONS, "rb", format=lzma.FORMAT_XZ) as f:
            while chunk := f.read(64 * 1024):
                # Finish the last line so that every chunk starts at a record.
                if not chunk.endswith(b"\n"):
                    chunk += f.readline()
                last = chunk.rstrip().rsplit(b"\n", 1)[-1]
                if n <= int(last):
                    return str(n).encode("ascii") in chunk.splitlines()
    except (lzma.LZMAError, EOFError) as exc:
        raise ValueError(f"cannot decompress {POSITIONS.name}: {exc}") from exc
    return False


def listed_in_text(path: Path, n: int) -> bool:
    """Binary search a local positions.txt if the user has unpacked it."""
    with path.open("rb") as f:
        lo, hi = 0, f.seek(0, os.SEEK_END)
        while lo < hi:
            mid = (lo + hi) // 2
            f.seek(mid)
            if mid > lo:
                f.readline()
            if f.tell() >= hi:
                # The midpoint falls on the last record. Scan from its start.
                f.seek(lo)
                while f.tell() < hi:
                    if int(f.readline()) == n:
                        return True
                return False
            start = f.tell()
            value = int(f.readline())
            if value == n:
                return True
            if value < n:
                lo = f.tell()
            else:
                hi = start
    return False


def split(q: int, a: int, b: int, meter=None) -> tuple[int, int, int]:
    """Optional reference-free guess, independent of the Lean certificate."""
    if b == a + 1:
        m = 2 * a + 1
        return q, -m, m * q * q
    c = (a + b) // 2
    t, p, h = split(q, a, c, meter)
    u, r, k = split(q, c, b, meter)
    if meter and b - a >= 4096:
        meter.check()
    return t * k + p * u, p * r, h * k


def calculate(d: int, guard: int, counts: tuple[int, int], meter=None) -> str:
    g = 10**guard
    m = 10**d * g
    values = []
    for q, n in zip((5, 239), counts):
        y = 0
        for start, size in reversed(list(segments(n))):
            t, p, h = split(q, start, start + size, meter)
            y = (m * t + p * y) // h
        values.append(y)
    err = 3 if max(counts) > SEGMENT_TERMS else 2
    low = 16 * values[0] - 4 * (values[1] + err)
    z, rem = divmod(low, g)
    if rem + 20 * err > g:
        raise ValueError("interval touches a boundary; increase --guard")
    return f"{z % 100:02d}"


@dataclass(frozen=True)
class Job:
    n: int
    guard: int
    block: int
    pair: str
    counts: tuple[int, int]
    mode: str = "expanded"

    @property
    def segmented(self) -> bool:
        return max(self.counts) > SEGMENT_TERMS

    @property
    def denominator_bits(self) -> int:
        return max(min(n, SEGMENT_TERMS) * ((2*n - 1) * q*q).bit_length()
                   for q, n in zip((5, 239), self.counts))

    @property
    def numerator_bits(self) -> int:
        # 10^3 < 2^10. Allow one extra bit for M*T + P*y.
        return self.denominator_bits + 10 * ((self.n + self.guard + 2) // 3) + 1

    @property
    def limit(self) -> int:
        # Conservative byte bounds for kernel Nat.pow and for the product M*T.
        # H <= ((2*n-1)*q^2)^n. Both |P| and |T| are <= H.
        sizes = [DEFAULT_LIMIT, 8 * self.n, (self.numerator_bits + 7) // 8 + 128,
                 8 * (2*max(self.counts) + 1)]
        return 1 << (max(sizes) - 1).bit_length()

    def info(self) -> dict:
        sizes = [[size for _, size in segments(n)] for n in self.counts]
        expanded = self.mode == "expanded"
        return dict(first=self.n-1, second=self.n, candidate=self.pair, mode=self.mode,
                    guard=self.guard, terms_5=self.counts[0], terms_239=self.counts[1],
                    nodes=2*sum(self.counts)-sum(map(len, sizes)),
                    block_size=self.block if expanded else None,
                    blocks=sum((size+self.block-1)//self.block for branch in sizes
                               for size in branch) if expanded else 0,
                    segments=list(map(len, sizes)),
                    max_numerator_bits=self.numerator_bits,
                    LEAN_NAT_MAX_SIZE=self.limit)


def get_job(args, meter=None) -> Job:
    n, guard = args.n, args.guard
    if n < 2:
        raise ValueError("N must be at least 2 to select decimal places N-1 and N")
    if not 2 <= guard <= 1000:
        raise ValueError("--guard must be in [2, 1000]")
    if not 1 <= args.block_size <= 65536:
        raise ValueError("--block-size must be in [1, 65536]")
    counts = (terms(5, n + guard), terms(239, n + guard))
    if max(n, 2*max(counts)+1) >= 2**32:
        raise ValueError("a Nat.pow exponent exceeds the Lean 4.35 kernel limit")
    if args.digits is not None:
        pair = args.digits
        if len(pair) != 2 or not pair.isascii() or not pair.isdigit():
            raise ValueError("--digits expects two ASCII digits, including any leading zero")
    elif args.reference is not None:
        pair = reference_pair(args.reference, n)
    elif n == TARGET or listed(n):
        pair = "42"
    elif n > 100_000 and (getattr(args, "plan", False) or getattr(args, "preflight", False)):
        pair = "unknown"  # Neither planning nor arithmetic probes need candidate digits.
    else:
        pair = calculate(n, guard, counts, meter)
    return Job(n, guard, args.block_size, pair, counts, getattr(args, "mode", "expanded"))


@lru_cache(maxsize=512)
def skeleton(n: int) -> bytes:
    if n == 1:
        return b"(leaf %d)"
    return b"(join\n" + skeleton(n//2) + b"\n" + skeleton(n-n//2) + b")"


@dataclass(frozen=True)
class Part:
    name: str
    start: int
    size: int
    module: str


HEADER = """module
public import Project42.Witness
"""
BODY = """open Project42 Tree
set_option maxHeartbeats 60000000
namespace Project42
"""


def leaf_file(q: int, p: Part) -> bytes:
    chunks = [(HEADER + BODY + f"namespace {p.name}\n").encode()]

    def build(a, n):
        if n <= 256:
            key = f"s{a}".encode()
            chunks.append(b"noncomputable def " + key + b" : Tree :=\n")
            chunks.append(skeleton(n) % tuple(range(a, a+n)) + b"\n")
            return key
        m = n // 2
        return b"(join\n" + build(a, m) + b"\n" + build(a+m, n-m) + b")"

    tr = build(p.start, p.size)
    chunks.append(b"noncomputable def tr : Tree :=\n" + tr + b"\n")
    spec = f"{q} {p.start} {p.size}"
    chunks.append(f"""@[expose] public noncomputable def v : Value := blockValue% {spec}
public theorem ok : Cert {spec} v := by
  apply Tree.certify tr <;> decide +kernel
end {p.name}
end Project42
""".encode())
    return b"".join(chunks)


def combine_file(q: int, children: list[Part], name: str) -> tuple[Part, bytes]:
    module = "Answer." + name
    lines = [HEADER, *(f"public import {c.module}\n" for c in children), BODY]

    def merge(parts, key):
        if len(parts) == 1:
            return parts[0]
        m = len(parts) // 2
        a = merge(parts[:m], key+"L")
        b = merge(parts[m:], key+"R")
        if a.start + a.size != b.start:
            raise ValueError("non-contiguous generated intervals")
        p = Part(key, a.start, a.size + b.size, module)
        if p.size <= CACHE_TERMS:
            val = f"mergeValue% {a.name}.v {b.name}.v"
            proof = f"Cert.merge {a.name}.ok {b.name}.ok (by decide +kernel)"
        else:
            val = f"combine {a.name}.v {b.name}.v"
            proof = f"Cert.append {a.name}.ok {b.name}.ok"
        lines.append(f"""namespace {key}
@[expose] public noncomputable def v : Value := {val}
public theorem ok : Cert {q} {p.start} {p.size} v :=
  {proof}
end {key}
""")
        return p

    root = merge(children, name)
    lines.append("end Project42\n")
    return root, "".join(lines).encode()


def segments(n: int):
    for a in range(0, n, SEGMENT_TERMS):
        yield a, min(SEGMENT_TERMS, n-a)


def branch(q: int, n: int, block: int, start: int = 0):
    parts = []
    for a in range(start, start+n, block):
        key = f"Q{q}_B{a}"
        p = Part(key, a, min(block, start+n-a), "Answer." + key)
        yield f"Answer/{key}.lean", leaf_file(q, p)
        parts.append(p)
    depth = 0
    while len(parts) > 1:
        depth += 1
        parents = []
        for i in range(0, len(parts), FAN_IN):
            group = parts[i:i+FAN_IN]
            if len(group) == 1:
                parents.append(group[0])
                continue
            key = f"Q{q}_D{depth}_{group[0].start}"
            p, data = combine_file(q, group, key)
            yield f"Answer/{key}.lean", data
            parents.append(p)
        parts = parents
    return parts[0]


def section_proof(parts: list[Part]) -> str:
    # Right-to-left fixed-point evaluation. Each link covers an even span.
    steps = [f"(Steps.cons (k := {p.size//2 - 1}) {p.name}" for p in parts]
    return "\n      ".join(steps + [f"(Steps.nil {parts[-1].start + parts[-1].size})"
                                   + ")" * len(parts)])


COMPACT = r'''/-- Evaluate the balanced sum directly, without constructing a Tree. -/
def binarySum (q : Nat) : Nat → Nat → Nat → Value
  | 0, a, _ => term q a
  | depth+1, a, n =>
    if n ≤ 1 then term q a else
      let m := n / 2
      combine (binarySum q depth a m) (binarySum q depth (a+m) (n-m))

/-- The depth bound ensures that every leaf covers exactly one term. -/
theorem binaryCert (q depth a n : Nat) (lo : 0 < n) (hi : n ≤ 2^depth) :
    Cert q a n (binarySum q depth a n) := by
  induction depth generalizing a n with
  | zero =>
    simp at hi
    obtain rfl : n = 1 := by omega
    exact Cert.one a
  | succ d ih =>
    rw [Nat.pow_succ] at hi
    rw [binarySum]
    split
    · obtain rfl : n = 1 := by omega
      exact Cert.one a
    · have c := Cert.append (ih a (n/2) (by omega) (by omega))
        (ih (a+n/2) (n-n/2) (by omega) (by omega))
      rwa [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at c

'''


def project(job: Job):
    compact = job.mode == "compact"
    for filename, body in TEMPLATES.items():
        if compact:
            if filename == "Project42/Witness.lean":
                continue
            if filename == "Project42/Certificate.lean":
                body = body[:body.index("inductive Tree")] + COMPACT + body[body.index("def scaled"):]
        if job.segmented and filename == "Project42.lean":
            body += STEP + SEGMENT_PROOF
        yield filename, body.encode()
    branches = []
    for q, count in zip((5, 239), job.counts):
        parts = []
        for start, size in segments(count):
            if compact:
                depth = (size - 1).bit_length()
                proof = f"(binaryCert {q} {depth} {start} {size} (by decide +kernel) (by decide +kernel))"
                part = Part(proof, start, size, "")
            else:
                root = yield from branch(q, size, job.block, start)
                part = Part(root.name + ".ok", root.start, root.size, root.module)
            if part.start != start or part.size != size or size % 2:
                raise ValueError("invalid generated segment")
            parts.append(part)
        branches.append(parts)
    imports = "\n".join(f"public import {p.module}" for parts in branches for p in parts if p.module)
    if job.segmented:
        theorem, checker = "sectionDigits", "sectionCheck"
        proofs = "\n    ".join(map(section_proof, branches))
    else:
        theorem, checker = "digits", "check"
        proofs = " ".join(parts[0].name for parts in branches)
    d, pair = job.n, int(job.pair)
    yield "Answer.lean", f"""module
public import Project42
{imports}
set_option maxHeartbeats 0
namespace Project42

/-- Decimal places {d-1} and {d}, counting from one. -/
public theorem answer : ⌊Real.pi * (10 : ℝ) ^ ({d} : ℕ)⌋ % 100 = {pair} := by
  exact {theorem} (i := {job.counts[0]//2}) (j := {job.counts[1]//2}) {d} {10**job.guard} {pair}
    {proofs} (by unfold {checker}; decide +kernel)

#print axioms answer
end Project42
""".encode()
    yield "verify.py", verifier(job.limit)


def runtime_flags(parser):
    parser.add_argument("--resume", action="store_true", help="resume using checked files and Lake's build cache")
    parser.add_argument("--jobs", type=int, help="set LEAN_NUM_THREADS for Lean and Lake")
    parser.add_argument("--monitor", action="store_true", help="sample RSS and project size (requires psutil)")
    parser.add_argument("--max-memory-gib", type=float, help="stop above this sampled RSS (requires psutil)")
    parser.add_argument("--max-disk-gib", type=float,
                        help="stop above this project size, including .lake (builds need psutil)")


def write_state(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


def folder_bytes(root):
    """Logical file sizes. Do not follow symlinks or Windows directory junctions."""
    if not root.exists():
        return 0
    total = 0
    pending = [root]
    while pending:
        try:
            entries = os.scandir(pending.pop())
        except FileNotFoundError:
            continue
        with entries:
            for item in entries:
                if item.path == str(root / ".project42"):
                    continue
                try:
                    stat = item.stat(follow_symlinks=False)
                    if item.is_symlink() or getattr(stat, "st_file_attributes", 0) & 0x400:
                        continue
                    if item.is_dir(follow_symlinks=False):
                        pending.append(item.path)
                    else:
                        total += stat.st_size
                except FileNotFoundError:  # Lake removed a temporary file.
                    continue
    return total


class Monitor:
    """Sampled limits. A process may exceed a limit between samples."""
    def __init__(self, args, root, build=False):
        for value in (args.max_disk_gib, args.max_memory_gib, args.jobs):
            if value is not None and (not math.isfinite(value) or value <= 0):
                raise ValueError("budgets and --jobs must be positive and finite")
        self.root = root
        self.build = build
        self.mem_limit = args.max_memory_gib
        self.disk_limit = args.max_disk_gib
        self.measure_disk = args.monitor or self.disk_limit is not None
        self.process = None
        if args.monitor or self.mem_limit or (build and self.disk_limit):
            try:
                import psutil
            except ImportError:
                raise ValueError("install monitoring support with: python -m pip install psutil") from None
            self.process = psutil.Process()
            self.psutil = psutil
        self.start = time.monotonic()
        self.next_mem = self.next_disk = self.next_log = 0
        self.disk = self.peak_mem = self.peak_disk = 0
        self.verbose = args.monitor

    def stats(self):
        return dict(elapsed_s=round(time.monotonic() - self.start, 2),
                    peak_rss_bytes=self.peak_mem if self.process else None,
                    peak_disk_bytes=self.peak_disk if self.measure_disk else None)

    def check(self, force=False, adding=0):
        now = time.monotonic()
        if self.process and (force or now >= self.next_mem):
            rss = 0
            for proc in [self.process, *self.process.children(recursive=True)]:
                try:
                    rss += proc.memory_info().rss
                except self.psutil.NoSuchProcess:
                    pass
            self.peak_mem = max(self.peak_mem, rss)
            if self.mem_limit and rss > self.mem_limit * 2**30:
                raise ValueError(f"memory budget exceeded ({rss} bytes RSS)")
            self.next_mem = now + 0.25
        if self.measure_disk:
            if force or (self.build and now >= self.next_disk) or self.next_disk == 0:
                self.disk = folder_bytes(self.root)
                self.next_disk = time.monotonic() + 5
            self.peak_disk = max(self.peak_disk, self.disk)
            if self.disk_limit and self.disk + adding > self.disk_limit * 2**30:
                raise ValueError(f"disk budget exceeded ({self.disk + adding} bytes required)")
            self.disk += adding
        if self.verbose and now >= self.next_log:
            print(json.dumps(self.stats()), file=sys.stderr, flush=True)
            self.next_log = now + 15

    def run(self, command, env):
        self.check(force=True)
        if not self.process:
            subprocess.run(command, cwd=self.root, env=env, check=True)
            return
        p = subprocess.Popen(command, cwd=self.root, env=env)
        try:
            while p.poll() is None:
                self.check()
                time.sleep(0.25)
            self.check(force=True)
            if p.returncode:
                raise subprocess.CalledProcessError(p.returncode, command)
        except BaseException:
            if p.poll() is None:
                # Only stop the build process and its own descendants.
                try:
                    parent = self.psutil.Process(p.pid)
                    children = parent.children(recursive=True)
                    for proc in [parent, *children]:
                        try:
                            proc.kill()
                        except self.psutil.NoSuchProcess:
                            pass
                    self.psutil.wait_procs(children, timeout=3)
                except self.psutil.NoSuchProcess:
                    pass
                p.wait()
            raise


def verify_main(limit):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="also replay the kernel checks")
    runtime_flags(parser)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    state = root / ".project42" / "build.json"
    env = dict(os.environ, LEAN_NAT_MAX_SIZE=str(limit))
    try:
        meter = Monitor(args, root, build=True)
        if args.jobs:
            env["LEAN_NUM_THREADS"] = str(args.jobs)
        if args.resume and state.exists():
            prev = json.loads(state.read_text(encoding="utf-8"))
            args.fresh |= prev["fresh"]
            print(f"Resuming from {prev['phase']} using Lake's dependency checks.", flush=True)
        stages = [("build", ["lake", "build", "+Answer"])]
        if args.fresh:
            stages.append(("replay", ["lake", "env", "leanchecker", "--fresh", "Answer"]))
        for phase, cmd in stages:
            data = dict(phase=phase, fresh=args.fresh, status="running", jobs=args.jobs)
            write_state(state, data)
            try:
                meter.run(cmd, env)
            except BaseException:
                write_state(state, dict(data, status="stopped", **meter.stats()))
                raise
        write_state(state, dict(data, status="complete", **meter.stats()))
        print(json.dumps(meter.stats()), flush=True)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode)


@lru_cache(maxsize=8)
def verifier(limit):
    # Bundle the same monitoring code so a generated directory stands alone.
    imports = '''"""Build this certificate from source. Use --fresh for a kernel replay."""
import argparse
import json
import math
import os
import subprocess
import sys
import time
from pathlib import Path

'''
    helpers = (runtime_flags, write_state, folder_bytes, Monitor, verify_main)
    code = "\n\n".join(inspect.getsource(fn) for fn in helpers)
    return (imports + "\n" + code + f'\n\nif __name__ == "__main__":\n    verify_main({limit})\n').encode()


STEP = r'''
namespace Project42

@[expose] public def step (M : Nat) (v : Value) (y : Int) : Int :=
  ((M : Int) * v.t + v.p * y) / v.h

end Project42
'''


def probes(job: Job):
    """Use the same kernel, powers, scale and step as the generated project."""
    n, m = job.counts
    scale = f"10^{job.n} * {10**job.guard}"
    yield "Powers", f"""set_option maxHeartbeats 0
theorem powers :
    let M : Nat := {scale}
    M ≤ 5^{2*n+1} ∧ M ≤ 239^{2*m+1} := by
  decide +kernel
#print axioms powers
"""
    # H = 6*t-1, P = t-1; if M = 5*y then M*t + P*y = H*y.
    bits = job.denominator_bits - 3
    yield "Arithmetic", TEMPLATES["Project42/Certificate.lean"] + "\nend\n" + STEP + f"""
set_option maxHeartbeats 0
namespace Project42
theorem arithmetic :
    let M : Nat := {scale}
    let t : Int := ↑(Nat.shiftLeft 1 {bits} - 1)
    let y := (M : Int) / 5
    step M ⟨t, t-1, 6*t-1⟩ y = y := by
  decide +kernel
#print axioms arithmetic
end Project42
"""


def preflight(job: Job):
    env = dict(os.environ, LEAN_NAT_MAX_SIZE=str(job.limit))
    with tempfile.TemporaryDirectory(prefix="project42-") as tmp:
        work = Path(tmp)
        (work / "lean-toolchain").write_text(TEMPLATES["lean-toolchain"], encoding="utf-8")
        subprocess.run(["lean", "--version"], cwd=work, env=env, check=True)
        for name, source in probes(job):
            print(f"Checking {name} with the Lean kernel...", flush=True)
            start = time.monotonic()
            file = work / (name + ".lean")
            file.write_bytes(source.encode())
            result = subprocess.run(["lean", file.name], cwd=work, env=env)
            if result.returncode:
                raise ValueError(f"{name} preflight failed (Lean exit {result.returncode}). "
                                 "Check the toolchain, integer limits and available memory.")
            print(f"{name} passed in {time.monotonic()-start:.2f}s", flush=True)
    print("Arithmetic preflight passed. The complete proof still requires a build.")


def emit(job: Job, output: Path | None, *, resume=False, meter=None) -> dict:
    digest = hashlib.sha256()
    stats = {"files": 0, "bytes": 0, "lean_lines": 0, "largest_file_bytes": 0}
    state = output / ".project42" / "generate.json" if output is not None else None
    reused = 0
    if state and state.exists():
        prev = json.loads(state.read_text(encoding="utf8"))
        if prev["job"] != job.info():
            raise ValueError("output belongs to a different job; select another -o directory")
        if prev["status"] != "complete" and not resume:
            raise ValueError("unfinished output; use --resume with the same parameters")
    if output is not None and (output / "Answer.lean").is_file():
        old = (output / "Answer.lean").read_text(encoding="utf-8")
        if f"Decimal places {job.n-1} and {job.n}," not in old:
            raise ValueError(f"another answer exists in {output}; select another -o directory")

    def checkpoint(status):
        if state:
            write_state(state, dict(job=job.info(), status=status, reused=reused, **stats,
                                    sha256=digest.hexdigest(), **(meter.stats() if meter else {})))

    checkpoint("running")
    try:
        for name, data in project(job):
            if output is not None:
                f = output / name
                if f.exists():
                    if f.read_bytes() != data:
                        raise ValueError(f"refusing to replace {f}; select another -o directory")
                    reused += 1
                else:
                    if meter:
                        meter.check(adding=len(data))
                    if stats["files"] % 512 == 0 and shutil.disk_usage(output).free < len(data):
                        raise ValueError("insufficient free disk space; make space before resuming")
                    f.parent.mkdir(parents=True, exist_ok=True)
                    # A crash cannot leave a partial Lean file at its final path.
                    tmp = state.with_name("writing.tmp")
                    tmp.write_bytes(data)
                    tmp.replace(f)
            digest.update(name.encode() + b"\0" + len(data).to_bytes(8, "big"))
            digest.update(data)
            stats["files"] += 1
            stats["bytes"] += len(data)
            stats["largest_file_bytes"] = max(stats["largest_file_bytes"], len(data))
            if name.endswith(".lean"):
                stats["lean_lines"] += data.count(b"\n")
            if stats["files"] % 512 == 0:
                if meter:
                    meter.check()
                checkpoint("running")
        if meter:
            meter.check(force=True)
    except BaseException:
        checkpoint("stopped")
        raise
    checkpoint("complete")
    return dict(**stats, sha256=digest.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("n", type=int, metavar="N", help="last decimal position, selecting digits N-1 and N (N >= 2)")
    parser.add_argument("-o", "--output", type=Path, help="project directory (default: generated/N<position>)")
    parser.add_argument("--mode", choices=("expanded", "compact"), default="expanded",
                        help="emit explicit trees or evaluate the same sums by Lean recursion")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--digits", help="proposed pair, e.g. 04 or 42")
    source.add_argument("--reference", type=Path, help="read the candidate from a 3.xxx ASCII file")
    parser.add_argument("--guard", type=int, default=12, help="guard digits (default: 12)")
    parser.add_argument("--block-size", type=int, default=8192, help="terms per bottom module")
    runtime_flags(parser)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="describe the instance only")
    mode.add_argument("--preflight", action="store_true", help="test target powers and synthetic large arithmetic in Lean")
    mode.add_argument("--stream-test", action="store_true", help="generate and hash all sources without writing them")
    mode.add_argument("--verify", action="store_true", help="also run the generated Lean build")
    args = parser.parse_args()
    try:
        suffix = "-compact" if args.mode == "compact" else ""
        dest = args.output or Path("generated") / f"N{args.n}{suffix}"
        if args.jobs is not None and not args.verify:
            parser.error("--jobs applies to --verify or to the generated verify.py")
        if (args.plan or args.preflight or args.stream_test) and (
                args.resume or args.monitor or args.max_disk_gib is not None or args.max_memory_gib is not None):
            parser.error("resource budgets and --resume apply to writing and building a project")
        if args.mode == "compact" and args.block_size != 8192:
            parser.error("--block-size applies to expanded trees only")
        meter = Monitor(args, dest)
        meter.check(force=True)
        job = get_job(args, meter)
        info = job.info()
        print(json.dumps(info, indent=2), flush=True)
        if args.plan:
            return
        if args.preflight:
            preflight(job)
            return
        start = time.monotonic()
        stats = emit(job, None if args.stream_test else dest, resume=args.resume, meter=meter)
        if args.monitor:
            stats.update(meter.stats())
        print(json.dumps(stats, indent=2), flush=True)
        print(f"Generated in {time.monotonic()-start:.2f}s", flush=True)
        if args.stream_test:
            print("Stream test only. No files written or Lean checks performed.")
        else:
            print(f"Project: {dest.resolve()}", flush=True)
            if args.verify:
                cmd = [sys.executable, str(dest / "verify.py")]
                for key in ("jobs", "max_memory_gib", "max_disk_gib", "monitor", "resume"):
                    value = getattr(args, key)
                    if value:
                        cmd.append("--" + key.replace("_", "-"))
                        if value is not True:
                            cmd.append(str(value))
                subprocess.run(cmd, check=True)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode)


# These are plain Lean sources. They are emitted verbatim, with no data imports.
TEMPLATES = {
    "lean-toolchain": r'''leanprover/lean4:v4.35.0
''',
    "lakefile.toml": r'''name = "project42"
version = "0.1.0"
defaultTargets = ["Answer"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"

[[lean_lib]]
name = "Project42"

[[lean_lib]]
name = "Answer"
''',
    "Project42/Certificate.lean": r'''module

/-! The certificate language uses only Lean's integer arithmetic. -/
@[expose] public section
namespace Project42

structure Value where
  t : Int
  p : Int
  h : Int
  deriving DecidableEq

def term (q k : Nat) : Value :=
  let m : Int := (2 * k + 1 : Nat)
  let x : Int := q
  ⟨x, -m, m * x * x⟩

def combine (l r : Value) : Value :=
  ⟨l.t * r.h + l.p * r.t, l.p * r.p, l.h * r.h⟩

/-- Exactly the terms with indices in [a, a+n), in order. -/
inductive Cert (q : Nat) : Nat → Nat → Value → Prop
  | one (a : Nat) : Cert q a 1 (term q a)
  | append {a n m : Nat} {l r : Value} :
      Cert q a n l → Cert q (a+n) m r → Cert q a (n+m) (combine l r)

inductive Tree
  | leaf (k : Nat)
  | join (l r : Tree)

namespace Tree

def size : Tree → Nat
  | leaf _ => 1
  | join l r => l.size + r.size

def aligned : Tree → Nat → Bool
  | leaf k, a => k == a
  | join l r, a => l.aligned a && r.aligned (a+l.size)

def value : Tree → Nat → Value
  | leaf k, q => term q k
  | join l r, q => combine (l.value q) (r.value q)

theorem sound (tr : Tree) (q a : Nat) (ha : tr.aligned a = true) :
    Cert q a tr.size (tr.value q) := by
  induction tr generalizing a with
  | leaf k =>
    simp [aligned] at ha
    subst a
    exact Cert.one k
  | join l r hl hr =>
    simp only [aligned, Bool.and_eq_true] at ha
    exact Cert.append (hl a ha.1) (hr _ ha.2)

theorem certify {q a n : Nat} {v : Value} (tr : Tree)
    (ha : tr.aligned a = true) (hn : tr.size = n) (hv : tr.value q = v) :
    Cert q a n v := hn ▸ hv ▸ tr.sound q a ha

end Tree

theorem Cert.merge {q a n m : Nat} {l r v : Value}
    (left : Cert q a n l) (right : Cert q (a+n) m r) (hv : combine l r = v) :
    Cert q a (n+m) v := hv ▸ Cert.append left right

def scaled (M : Nat) (v : Value) : Int := ((M : Int) * v.t) / v.h

def lower (M : Nat) (v w : Value) : Int :=
  16 * scaled M v - 4 * (scaled M w + 2)

/-- d is the index of the second digit. G is a positive integer scale. -/
def check (d G n m answer : Nat) (v w : Value) : Prop :=
  let M := 10^d * G
  let L := lower M v w
  let z := L / (G : Int)
  0 < G ∧ M ≤ 5^(2*n+1) ∧ M ≤ 239^(2*m+1) ∧
    L + 40 ≤ (z + 1) * G ∧ z % 100 = (answer : Int)

end Project42
''',
    "Project42/Witness.lean": r'''module
public import Project42.Certificate
public meta import Project42.Certificate
public meta import Lean.Elab.Term

/-! Construct small shared witnesses during elaboration. No proof is created here.
Every witness is checked against the actual tree or its two certified children. -/
namespace Project42
open Lean Elab Term

private meta def compute (q : Nat) : Nat → Nat → Nat → Value
  | 0, a, _ => term q a
  | fuel+1, a, n =>
    if n ≤ 1 then term q a else
      let m := n / 2
      combine (compute q fuel a m) (compute q fuel (a+m) (n-m))

private meta def intExpr : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private meta def valExpr (v : Value) : Expr :=
  mkApp3 (mkConst ``Value.mk) (intExpr v.t) (intExpr v.p) (intExpr v.h)

private meta def readInt (e : Expr) : TermElabM Int := do
  let some n := e.appArg!.rawNatLit? | throwError "expected a natural numeral"
  if e.isAppOf ``Int.ofNat then return .ofNat n
  if e.isAppOf ``Int.negSucc then return .negSucc n
  throwError "expected a signed integer"

private meta def readValue (id : Syntax) : TermElabM Value := do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let some e := (← getConstInfo name).value? | throwErrorAt id "expected an exposed witness"
  unless e.isAppOfArity ``Value.mk 3 do throwErrorAt id "expected a literal triple"
  let args := e.getAppArgs
  return ⟨← readInt args[0]!, ← readInt args[1]!, ← readInt args[2]!⟩

elab "blockValue% " q:num a:num n:num : term => do
  return valExpr (compute q.getNat n.getNat a.getNat n.getNat)

elab "mergeValue% " l:ident r:ident : term => do
  return valExpr (combine (← readValue l) (← readValue r))
end Project42
''',
    "Project42.lean": r'''module
public import Project42.Certificate
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A soundness proof shared by all positions and all certificate shapes. -/
namespace Project42
open Finset

private noncomputable def ratio (q : ℕ) : ℝ := -((q : ℝ)⁻¹ ^ 2)

private noncomputable def spanSum (q a n : ℕ) : ℝ :=
  ∑ i ∈ range n, ratio q ^ i * (q : ℝ)⁻¹ / ↑(2 * (a + i) + 1)

private theorem span_add (q a n m : ℕ) :
    spanSum q a (n+m) = spanSum q a n + ratio q ^ n * spanSum q (a+n) m := by
  unfold spanSum
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add, Nat.add_assoc a n i, mul_assoc, mul_div_assoc]

private theorem interpret {q a n : ℕ} {v : Value} (hq : 1 < q) (c : Cert q a n v) :
    0 < v.h ∧ (v.t : ℝ) / v.h = spanSum q a n ∧
    (v.p : ℝ) / v.h = ratio q ^ n := by
  induction c with
  | one a =>
    have hq' : 0 < (q : ℝ) := by positivity
    have hq'' : 0 < (q : ℤ) := by positivity
    simp only [term, spanSum, sum_range_one, Nat.add_zero, pow_zero, one_mul,
      pow_one, ratio]
    refine ⟨by positivity, ?_, ?_⟩ <;> push_cast <;> field_simp
  | @append a n m l r _ _ il ir =>
    have hl : 0 < (l.h : ℝ) := by exact_mod_cast il.1
    have hr : 0 < (r.h : ℝ) := by exact_mod_cast ir.1
    simp only [combine, Int.cast_add, Int.cast_mul]
    refine ⟨mul_pos il.1 ir.1, ?_, ?_⟩
    · rw [span_add, ← il.2.1, ← il.2.2, ← ir.2.1]
      field_simp
    · rw [pow_add, ← il.2.2, ← ir.2.2, div_mul_div_comm]

private noncomputable def amp (q i : ℕ) : ℝ :=
  (q : ℝ)⁻¹ ^ (2*i+1) / ↑(2*i+1)

private theorem at_zero (q n : ℕ) :
    spanSum q 0 n = ∑ i ∈ range n, (-1 : ℝ)^i * amp q i := by
  apply sum_congr rfl
  intro i _
  unfold ratio amp
  rw [Nat.zero_add, ← neg_one_mul ((q : ℝ)⁻¹ ^ 2), mul_pow, pow_succ _ (2*i),
    pow_mul, mul_assoc, mul_div_assoc]

private theorem sandwich (q k : ℕ) (hq : 1 < q) :
    spanSum q 0 (2*k) ≤ Real.arctan (q : ℝ)⁻¹ ∧
    Real.arctan (q : ℝ)⁻¹ ≤ spanSum q 0 (2*k) + amp q (2*k) := by
  have hx : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)
  have hx0 : 0 ≤ (q : ℝ)⁻¹ := by positivity
  have mono : Antitone (amp q) := by
    intro i j hij
    unfold amp
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx0 hx.le (by omega)
    · exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have hs : HasSum (fun i : ℕ => (-1 : ℝ)^i * amp q i) (Real.arctan (q : ℝ)⁻¹) := by
    simpa only [amp, mul_assoc, mul_div_assoc] using
      (Real.hasSum_arctan (x := (q : ℝ)⁻¹) (by rwa [Real.norm_eq_abs, abs_of_nonneg hx0]))
  rw [at_zero]
  refine ⟨mono.alternating_series_le_tendsto hs.tendsto_sum_nat k, ?_⟩
  simpa only [sum_range_succ, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul]
    using mono.tendsto_le_alternating_series hs.tendsto_sum_nat k

private theorem tail {M q n : ℕ} (hq : 1 < q) (hp : M ≤ q^(2*n+1)) :
    (M : ℝ) * amp q n ≤ 1 := by
  have h : (M : ℝ) ≤ (q : ℝ)^(2*n+1) := by exact_mod_cast hp
  unfold amp
  rw [inv_pow]
  calc
    _ ≤ (M : ℝ) * ((q : ℝ)^(2*n+1))⁻¹ :=
      mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by norm_cast; omega)) (by positivity)
    _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]; exact h

private theorem window {M q k : ℕ} {v : Value} (hq : 1 < q)
    (c : Cert q 0 (2*k) v) (hp : M ≤ q^(2*(2*k)+1)) :
    (scaled M v : ℝ) ≤ M * Real.arctan (q : ℝ)⁻¹ ∧
    (M : ℝ) * Real.arctan (q : ℝ)⁻¹ < (scaled M v : ℝ) + 2 := by
  obtain ⟨vh, vs, _⟩ := interpret hq c
  obtain ⟨low, high⟩ := sandwich q k hq
  have hr : 0 < (v.h : ℝ) := by exact_mod_cast vh
  have lo : (scaled M v : ℝ) ≤ M * spanSum q 0 (2*k) := by
    rw [← vs, ← mul_div_assoc, le_div_iff₀ hr]
    exact_mod_cast (Int.ediv_mul_le ((M : ℤ) * v.t) vh.ne')
  have hi : (M : ℝ) * spanSum q 0 (2*k) < (scaled M v : ℝ) + 1 := by
    rw [← vs, ← mul_div_assoc, div_lt_iff₀ hr]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self ((M : ℤ) * v.t) vh)
  refine ⟨lo.trans (mul_le_mul_of_nonneg_left low (by positivity)), ?_⟩
  have hh := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) M)
  rw [mul_add] at hh
  linarith only [hi, hh, tail hq hp]

private theorem pi_window {M i j : ℕ} {v w : Value}
    (cv : Cert 5 0 (2*i) v) (cw : Cert 239 0 (2*j) w)
    (hp : M ≤ 5^(2*(2*i)+1)) (hr : M ≤ 239^(2*(2*j)+1)) :
    (lower M v w : ℝ) ≤ Real.pi * M ∧ Real.pi * M < (lower M v w : ℝ) + 40 := by
  obtain ⟨l, h⟩ := window (by decide : 1 < 5) cv hp
  obtain ⟨l', h'⟩ := window (by decide : 1 < 239) cw hr
  norm_num only [Nat.cast_ofNat] at l h l' h'
  have mach := congrArg (fun x : ℝ => (M : ℝ) * x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  unfold lower
  push_cast
  constructor <;> linarith only [mach, l, h, l', h']

public theorem digits {i j : ℕ} {v w : Value} (d G answer : ℕ)
    (cv : Cert 5 0 (2*i) v) (cw : Cert 239 0 (2*j) w)
    (hc : check d G (2*i) (2*j) answer v w) :
    ⌊Real.pi * (10 : ℝ)^d⌋ % 100 = (answer : ℤ) := by
  obtain ⟨hg, hp, hr, bound, final⟩ := hc
  obtain ⟨lo, hi⟩ := pi_window cv cw hp hr
  let L := lower (10^d * G) v w
  let z := L / (G : ℤ)
  have hg' : 0 < (G : ℝ) := by exact_mod_cast hg
  have hg'' : 0 < (G : ℤ) := by exact_mod_cast hg
  have low : (z : ℝ) * (G : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Int.ediv_mul_le L hg''.ne'
  have high : (L : ℝ) + 40 ≤ ((z : ℝ) + 1) * (G : ℝ) := by
    exact_mod_cast (show L + 40 ≤ (z+1) * (G : ℤ) from bound)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc] at lo hi
  have hz : ⌊Real.pi * (10 : ℝ)^d⌋ = z :=
    Int.floor_eq_iff.mpr ⟨(mul_le_mul_iff_left₀ hg').mp (low.trans lo),
      (mul_lt_mul_iff_left₀ hg').mp (hi.trans_le high)⟩
  rw [hz]
  exact final

end Project42
''',
}


SEGMENT_PROOF = r'''
/-! For long sums, round after each even segment. The multiplier passed to
the next segment is nonnegative and at most 1/2, so the error stays below
two units, regardless of the number of segments. -/
namespace Project42

public inductive Steps (q M : ℕ) : ℕ → ℕ → ℤ → Prop
  | nil (a : ℕ) : Steps q M a 0 0
  | cons {a k m : ℕ} {v : Value} {y : ℤ} :
      Cert q a (2*(k+1)) v → Steps q M (a+2*(k+1)) m y →
      Steps q M a (2*(k+1)+m) (step M v y)

private theorem contraction {q : ℕ} (hq : 1 < q) (k : ℕ) :
    0 ≤ ratio q ^ (2*(k+1)) ∧ ratio q ^ (2*(k+1)) ≤ 1/2 := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hi : (q : ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hz : 0 ≤ (q : ℝ)⁻¹ := by positivity
  unfold ratio
  rw [Even.neg_pow (even_two.mul_right (k+1)), ← pow_mul]
  refine ⟨by positivity, ?_⟩
  exact (pow_le_pow_of_le_one hz (by linarith) (show 1 ≤ 2*(2*(k+1)) by omega)).trans
    (by simpa using hi)

private theorem stepsBound {q M a n : ℕ} {x : ℤ}
    (hq : 1 < q) (cert : Steps q M a n x) :
    (x : ℝ) ≤ M * spanSum q a n ∧ (M : ℝ) * spanSum q a n < (x : ℝ) + 2 := by
  induction cert with
  | nil => simp [spanSum]
  | @cons a k m v y c _ ih =>
    obtain ⟨vh, vt, vp⟩ := interpret hq c
    obtain ⟨r0, r1⟩ := contraction hq k
    have hpos : 0 < (v.h : ℝ) := by exact_mod_cast vh
    let b := (M : ℤ) * v.t + v.p * y
    have lo : (step M v y : ℝ) * v.h ≤ (b : ℝ) := by
      exact_mod_cast Int.ediv_mul_le b vh.ne'
    have hi : (b : ℝ) < ((step M v y : ℝ) + 1) * v.h := by
      exact_mod_cast Int.lt_ediv_add_one_mul_self b vh
    have eq : (b : ℝ) / v.h =
        M * spanSum q a (2*(k+1)) + ratio q ^ (2*(k+1)) * y := by
      unfold b
      push_cast
      rw [← vt, ← vp, add_div, mul_div_assoc, div_mul_eq_mul_div]
    have hlo := (le_div_iff₀ hpos).mpr lo
    have hhi := (div_lt_iff₀ hpos).mpr hi
    rw [eq] at hlo hhi
    have l := mul_le_mul_of_nonneg_left ih.1 r0
    have h := mul_le_mul_of_nonneg_left ih.2.le r0
    rw [span_add]
    constructor <;> linarith only [hlo, hhi, l, h, r1]

private theorem sectionWindow {q M k : ℕ} {x : ℤ} (hq : 1 < q)
    (c : Steps q M 0 (2*k) x) (hp : M ≤ q^(2*(2*k)+1)) :
    (x : ℝ) ≤ M * Real.arctan (q : ℝ)⁻¹ ∧
    (M : ℝ) * Real.arctan (q : ℝ)⁻¹ < (x : ℝ) + 3 := by
  obtain ⟨lo, hi⟩ := stepsBound hq c
  obtain ⟨low, high⟩ := sandwich q k hq
  refine ⟨lo.trans (mul_le_mul_of_nonneg_left low (by positivity)), ?_⟩
  have hh := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) M)
  rw [mul_add] at hh
  linarith only [hi, hh, tail hq hp]

@[expose] public def sectionCheck (d G n m answer : ℕ) (x y : ℤ) : Prop :=
  let M := 10^d * G
  let L := 16*x - 4*(y+3)
  let z := L / (G : ℤ)
  0 < G ∧ M ≤ 5^(2*n+1) ∧ M ≤ 239^(2*m+1) ∧
    L + 60 ≤ (z + 1) * G ∧ z % 100 = (answer : ℤ)

public theorem sectionDigits {i j : ℕ} {x y : ℤ} (d G answer : ℕ)
    (cx : Steps 5 (10^d * G) 0 (2*i) x) (cy : Steps 239 (10^d * G) 0 (2*j) y)
    (hc : sectionCheck d G (2*i) (2*j) answer x y) :
    ⌊Real.pi * (10 : ℝ)^d⌋ % 100 = (answer : ℤ) := by
  obtain ⟨hg, hp, hr, bound, final⟩ := hc
  let M := 10^d * G
  let L := 16*x - 4*(y+3)
  have piBounds : (L : ℝ) ≤ Real.pi * M ∧ Real.pi * M < (L : ℝ) + 60 := by
    obtain ⟨l, h⟩ := sectionWindow (M := M) (by decide : 1 < 5) cx hp
    obtain ⟨l', h'⟩ := sectionWindow (M := M) (by decide : 1 < 239) cy hr
    norm_num only [Nat.cast_ofNat] at l h l' h'
    have mach := congrArg (fun z : ℝ => (M : ℝ) * z) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    unfold L
    push_cast
    constructor <;> linarith only [mach, l, h, l', h']
  let z := L / (G : ℤ)
  have hg' : 0 < (G : ℝ) := by exact_mod_cast hg
  have hg'' : 0 < (G : ℤ) := by exact_mod_cast hg
  have low : (z : ℝ) * (G : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Int.ediv_mul_le L hg''.ne'
  have high : (L : ℝ) + 60 ≤ ((z : ℝ) + 1) * (G : ℝ) := by
    exact_mod_cast (show L + 60 ≤ (z+1) * (G : ℤ) from bound)
  unfold M at piBounds
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc] at piBounds
  have hz : ⌊Real.pi * (10 : ℝ)^d⌋ = z :=
    Int.floor_eq_iff.mpr ⟨(mul_le_mul_iff_left₀ hg').mp (low.trans piBounds.1),
      (mul_lt_mul_iff_left₀ hg').mp (piBounds.2.trans_le high)⟩
  rw [hz]
  exact final

end Project42
'''


if __name__ == "__main__":
    main()
