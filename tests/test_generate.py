import argparse
import hashlib
import json
import lzma
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import generate as g


def options(n, **kwargs):
    return argparse.Namespace(**dict(dict(n=n, guard=12, block_size=8192,
                                          digits=None, reference=None), **kwargs))


class CertificateTests(unittest.TestCase):
    def test_reference_free(self):
        with patch.object(g, "POSITIONS", Path("no-position-list")):
            for n, expected in [(2, "14"), (33, "02"), (93, "42"), (1000, "89"),
                                (10000, "78"), (999_999_911, "42")]:
                with self.subTest(n=n):
                    self.assertEqual(g.get_job(options(n)).pair, expected)

    def test_reference_and_index(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "pi.txt"
            f.write_bytes(b"3.141502")
            self.assertEqual(g.reference_pair(f, 2), "14")
            self.assertEqual(g.reference_pair(f, 6), "02")
            self.assertEqual(g.get_job(options(6, reference=f)).pair, "02")
            with self.assertRaises(ValueError):
                g.reference_pair(f, 7)
            f.write_bytes(b"31415")
            with self.assertRaises(ValueError):
                g.reference_pair(f, 2)

    def test_optional_position_list(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "positions.txt"
            archive = Path(tmp) / "positions.txt.xz"
            values = [93, 203, 630, 702, 822, 884, 911, 995, 1110, 1230, 999999911]
            with patch.object(g, "POSITIONS", archive):
                for sep in (b"\n", b"\r\n"):
                    data = sep.join(str(v).encode() for v in values)
                    archive.write_bytes(lzma.compress(data))
                    for unpacked in (False, True):
                        if unpacked:
                            f.write_bytes(data)
                        for n in values:
                            self.assertTrue(g.listed(n))
                            self.assertFalse(g.listed(n-1))
                            self.assertFalse(g.listed(n+1))
                        if unpacked:
                            f.unlink()
                        else:
                            self.assertFalse(f.exists())
                with patch.object(g, "calculate", side_effect=AssertionError):
                    self.assertEqual(g.get_job(options(1110)).pair, "42")
                    self.assertEqual(g.get_job(options(1110, digits="43")).pair, "43")
                    self.assertEqual(g.get_job(options(10**9, plan=True)).pair, "unknown")

    def test_xz_record_boundaries(self):
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "positions.txt.xz"
            # Each line has seven bytes. 64 KiB falls inside the 9,363rd line.
            data = b"".join(f"{n}\n".encode() for n in range(100000, 140000, 2))
            archive.write_bytes(lzma.compress(data))
            with patch.object(g, "POSITIONS", archive):
                for n in (100000, 118722, 118724, 118726, 139998):
                    self.assertTrue(g.listed(n))
                    self.assertFalse(g.listed(n + 1))
                self.assertFalse(g.listed(18724))
                self.assertFalse(archive.with_suffix("").exists())
                archive.write_bytes(b"damaged")
                with self.assertRaisesRegex(ValueError, "cannot decompress"):
                    g.listed(118724)

    def test_standalone_script(self):
        with tempfile.TemporaryDirectory() as tmp:
            shutil.copyfile(g.__file__, Path(tmp) / "generate.py")
            for n, mode in [(93, "expanded"), (33, "compact"), (g.TARGET, "compact")]:
                subprocess.run([sys.executable, "-B", "generate.py", str(n), "--mode", mode],
                               cwd=tmp, check=True, stdout=subprocess.PIPE)
                job = g.get_job(options(n, mode=mode))
                sub = f"N{n}" + ("-compact" if mode == "compact" else "")
                for file, data in g.project(job):
                    self.assertEqual((Path(tmp)/"generated"/sub/file).read_bytes(), data)

    def test_compact(self):
        for n in (2, 33, 93, 1230, g.TARGET):
            large = g.get_job(options(n))
            small = g.get_job(options(n, mode="compact"))
            self.assertEqual(large.counts, small.counts)
            self.assertEqual(large.pair, small.pair)
            self.assertEqual(large.info()["nodes"], small.info()["nodes"])
            files = dict(g.project(small))
            self.assertEqual(len(files), 6)
            self.assertNotIn("Project42/Witness.lean", files)
            answer = files["Answer.lean"]
            self.assertIn(b"theorem binaryCert", files["Project42/Certificate.lean"])
            self.assertNotIn(b"inductive Tree", files["Project42/Certificate.lean"])
            self.assertEqual(answer.count(b"(binaryCert "), sum(small.info()["segments"]))
            self.assertIn(f"^ ({n} : ℕ)⌋ % 100 = {int(small.pair)}".encode(), answer)
            self.assertLess(g.emit(small, None)["lean_lines"], 500)
            for file, data in files.items():
                if file.endswith(".lean"):
                    self.assertNotRegex(data, rb"\b(sorry|admit|axiom|native_decide)\b|decide \+native")

    def test_validation(self):
        for args in [options(1), options(0), options(-1), options(2**32), options(2, block_size=0),
                     options(2, guard=-1), options(2, digits="2"), options(2, digits="A2")]:
            with self.assertRaises(ValueError):
                g.get_job(args)

    def test_target_parameters(self):
        self.assertEqual(g.TARGET, 999_999_911)
        job = g.get_job(options(g.TARGET, digits="42"))
        self.assertEqual((job.info()["first"], job.info()["second"]), (999_999_910, 999_999_911))
        self.assertEqual(job.counts, (715338224, 210225532))
        self.assertEqual(job.info()["blocks"], 112985)
        self.assertEqual(job.info()["nodes"], 1851127456)
        self.assertEqual(job.info()["segments"], [43, 13])
        self.assertEqual(job.denominator_bits, 754974720)
        self.assertEqual(job.numerator_bits, 4088307801)
        self.assertLess(job.numerator_bits, 2**32)
        self.assertEqual(job.limit, 1 << 34)
        probes = dict(g.probes(job))
        self.assertIn("5^1430676449", probes["Powers"])
        self.assertIn("239^420451065", probes["Powers"])
        self.assertIn("Nat.shiftLeft 1 754974717", probes["Arithmetic"])

    def test_segment_rounding(self):
        # Compare the integer recurrence with the exact unreduced rational sum.
        with patch.object(g, "SEGMENT_TERMS", 16):
            for q in (5, 239):
                for n in (2, 16, 18, 64, 76):
                    tail, scale = 0, 10**105
                    for a, size in reversed(list(g.segments(n))):
                        self.assertEqual(size % 2, 0)
                        t, p, h = g.split(q, a, a+size)
                        tail = (scale*t + p*tail) // h
                    t, _, h = g.split(q, 0, n)
                    err = Fraction(scale*t, h) - tail
                    self.assertTrue(0 <= err < 2)

    def test_segmented_project(self):
        with patch.object(g, "SEGMENT_TERMS", 16):
            job = g.get_job(options(93, block_size=3, digits="42"))
            files = dict(g.project(job))
            self.assertEqual(job.info()["segments"], [5, 2])
            self.assertEqual(job.info()["blocks"],
                             sum("_B" in name for name in files))
            self.assertIn(b"sectionDigits", files["Answer.lean"])
            self.assertEqual(files["Answer.lean"].count(b"(Steps.cons"), 7)
            self.assertIn(b"(Steps.nil 76)", files["Answer.lean"])
            self.assertIn(b"(Steps.nil 22)", files["Answer.lean"])
            self.assertIn(b"L + 60", files["Project42.lean"])
            self.assertIn(b"Cert 5 16 16", files["Answer/Q5_D1_16.lean"])
            self.assertIn(b"Cert 5 64 12", files["Answer/Q5_D1_64.lean"])

    def test_preflight_settings(self):
        job = g.get_job(options(g.TARGET, digits="42"))
        with patch("generate.subprocess.run") as run, patch("builtins.print"):
            run.return_value.returncode = 0
            g.preflight(job)
            self.assertEqual(len(run.call_args_list), 3)
            for call in run.call_args_list:
                self.assertEqual(call.kwargs["env"]["LEAN_NAT_MAX_SIZE"], str(job.limit))
            run.return_value.returncode = 3
            with self.assertRaisesRegex(ValueError, "Powers preflight failed"):
                g.preflight(job)

    def test_cutoffs(self):
        for q in (5, 239):
            for p in (4, 14, 105, 10012):
                n = g.terms(q, p)
                self.assertEqual(n % 2, 0)
                self.assertGreaterEqual(q ** (2*n+1), 10**p)
                self.assertLess(q ** (2*n-3), 10**p)

    def test_tree_shape_and_cached_and_symbolic_merges(self):
        job = g.get_job(options(93, block_size=4, digits="42"))
        with patch.object(g, "CACHE_TERMS", 16):
            files = dict(g.project(job))
        blocks = b"".join(v for k, v in files.items() if k.startswith("Answer/"))
        self.assertEqual(blocks.count(b"(leaf "), sum(job.counts))
        merges = blocks.count(b"(join") + blocks.count(b"Cert.merge ") + blocks.count(b"Cert.append ")
        self.assertEqual(merges, sum(job.counts)-2)
        self.assertIn(b"mergeValue%", blocks)
        self.assertIn(b"Cert.append", blocks)
        self.assertIn(b"Decimal places 92 and 93,", files["Answer.lean"])
        self.assertIn("Real.pi * (10 : ℝ) ^ (93 : ℕ)⌋ % 100 = 42", files["Answer.lean"].decode())
        for name, body in files.items():
            if name.endswith(".lean"):
                for token in [b"sorry", b"axiom ", b"admit", b"native_decide", b"decide +native"]:
                    self.assertNotIn(token, body)

    def test_write_and_stream_match(self):
        job = g.get_job(options(33, digits="02", block_size=3))
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            written = g.emit(job, out)
            self.assertEqual(written, g.emit(job, None))
            self.assertEqual(written, g.emit(job, out))
            digest = hashlib.sha256()
            for name, _ in g.project(job):
                data = (out/name).read_bytes()
                digest.update(name.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
            self.assertEqual(digest.hexdigest(), written["sha256"])
            (out/"Answer.lean").write_text("local edits", encoding="utf-8")
            with self.assertRaises(ValueError):
                g.emit(job, out)
            self.assertEqual((out/"Answer.lean").read_text(), "local edits")

    def test_disk_budget_and_recovery(self):
        job = g.get_job(options(93))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            args = options(93, jobs=None, monitor=False, max_memory_gib=None, max_disk_gib=5000/2**30)
            with self.assertRaisesRegex(ValueError, "disk budget"):
                g.emit(job, root, meter=g.Monitor(args, root))
            state = root / ".project42/generate.json"
            stopped = json.loads(state.read_text())
            self.assertEqual(stopped["status"], "stopped")
            self.assertGreater(stopped["files"], 0)
            self.assertLessEqual(g.folder_bytes(root), 5000)
            with self.assertRaisesRegex(ValueError, "resume"):
                g.emit(job, root)
            with self.assertRaisesRegex(ValueError, "different job"):
                g.emit(g.get_job(options(94)), root, resume=True)
            self.assertEqual(g.emit(job, root, resume=True), g.emit(job, None))
            done = json.loads(state.read_text())
            self.assertEqual(done["status"], "complete")
            self.assertEqual(done["reused"], stopped["files"])
            self.assertEqual(done["bytes"], g.folder_bytes(root))
            (root/"Answer/Q5_B0.lean").write_bytes(b"edited")
            with self.assertRaisesRegex(ValueError, "refusing"):
                g.emit(job, root, resume=True)
            self.assertEqual((root/"Answer/Q5_B0.lean").read_bytes(), b"edited")

    def test_build_resume_rechecks_dependencies(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with patch.object(g, "__file__", str(root/"verify.py")), \
                    patch.object(sys, "argv", ["verify.py", "--fresh", "--jobs", "3"]), \
                    patch.object(g.Monitor, "run", side_effect=[None, OSError("interrupted")]), \
                    patch("sys.stderr"):
                with self.assertRaises(SystemExit):
                    g.verify_main(1 << 34)
            state = root/".project42/build.json"
            self.assertEqual(json.loads(state.read_text())["phase"], "replay")
            with patch.object(g, "__file__", str(root/"verify.py")), \
                    patch.object(sys, "argv", ["verify.py", "--resume", "--jobs", "2"]), \
                    patch.object(g.Monitor, "run") as run, patch("builtins.print"):
                g.verify_main(1 << 34)
            self.assertEqual(run.call_count, 2)
            self.assertEqual(run.call_args_list[0].args[0], ["lake", "build", "+Answer"])
            self.assertIn("--fresh", run.call_args.args[0])
            self.assertEqual(run.call_args.args[1]["LEAN_NUM_THREADS"], "2")
            self.assertEqual(run.call_args.args[1]["LEAN_NAT_MAX_SIZE"], str(1 << 34))
            self.assertEqual(json.loads(state.read_text())["status"], "complete")

    def test_memory_monitor_stops_child(self):
        try:
            import psutil
        except ImportError:
            self.skipTest("optional psutil unavailable")
        with tempfile.TemporaryDirectory() as tmp:
            limit = psutil.Process().memory_info().rss + 24 * 2**20
            args = options(93, monitor=False, jobs=1, max_memory_gib=limit/2**30, max_disk_gib=None)
            meter = g.Monitor(args, Path(tmp), build=True)
            child = "import time; buf = bytearray(48 * 2**20); time.sleep(5)"
            with self.assertRaisesRegex(ValueError, "memory budget"):
                meter.run([sys.executable, "-c", child], os.environ.copy())
            self.assertGreater(meter.stats()["peak_rss_bytes"], limit)


if __name__ == "__main__":
    unittest.main()
