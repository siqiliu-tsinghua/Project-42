"""Check Git candidates, optionally writing a clean local ZIP. Never pushes."""

import argparse
import hashlib
import lzma
import os
import subprocess
import tempfile
import zipfile
from fnmatch import fnmatchcase
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
LIMIT = 100_000_000
INDEX = "positions.txt.xz"
# Hash the original LF text so different XZ encoders can reproduce the index.
LIST_HASH = "7f79355390d176bcc58682bae0e2b270469426e84a60bedb9620fbf4ac4d997f"


def candidates():
    with tempfile.TemporaryDirectory() as tmp:
        git = ["git", "-C", str(ROOT)]
        if not (ROOT / ".git").exists():
            # Apply the real ignore rules without creating a repository here.
            subprocess.run(["git", "init", "-q", tmp], check=True)
            git += ["--git-dir", str(Path(tmp)/".git"), "--work-tree", str(ROOT)]
        listing = subprocess.check_output(git + ["ls-files", "-z", "--cached", "--others",
                                                 "--exclude-standard"])
        return sorted({os.fsdecode(p) for p in listing.split(b"\0") if p})


def audit():
    names = candidates()
    if not {"generate.py", "README.md", "LICENSE", INDEX, ".gitattributes",
            ".gitignore"}.issubset(names):
        raise ValueError("incomplete release")
    sizes = {}
    for name in names:
        path = ROOT / name
        if path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(ROOT):
            raise ValueError(f"unexpected release path: {name}")
        parts = Path(name).parts
        if "pi-billion" in parts or path.name in {"pi-billion.txt", "pi-billion.md5"}:
            raise ValueError(f"reference data included: {name}")
        if name in {"positions.txt", "positions.txt.bz2"}:
            raise ValueError(f"unneeded copy of the position list: {name}")
        if (parts[0] in {"generated", "Project42Full"} or fnmatchcase(parts[0], "Project-42-[0-9]*")
                or {".lake", ".project42"}.intersection(parts)):
            raise ValueError(f"generated output included: {name}")
        size = path.stat().st_size
        if size >= LIMIT:
            raise ValueError(f"{name} is {size} bytes, must be below {LIMIT}")
        sizes[name] = size
    digest = hashlib.sha256()
    with lzma.open(ROOT / INDEX, "rb", format=lzma.FORMAT_XZ) as f:
        for block in iter(lambda: f.read(2**20), b""):
            digest.update(block)
    if digest.hexdigest() != LIST_HASH:
        raise ValueError("position list has changed; check its contents and LF line endings")
    largest = max(sizes, key=sizes.get)
    print(f"{len(names)} files, {sum(sizes.values()):,} bytes in total")
    print(f"Largest: {largest} ({sizes[largest]:,} bytes)")
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", action="store_true", help="write generated/Project-42.zip")
    args = parser.parse_args()
    names = audit()
    if args.zip:
        dest = ROOT / "generated/Project-42.zip"
        dest.parent.mkdir(exist_ok=True)
        with zipfile.ZipFile(dest, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=5) as archive:
            for name in names:
                method = zipfile.ZIP_STORED if name == INDEX else zipfile.ZIP_DEFLATED
                archive.write(ROOT / name, "Project-42/" + name, compress_type=method)
        print(f"{dest} ({dest.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
