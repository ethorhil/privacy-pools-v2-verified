#!/usr/bin/env python3
"""M0: fetch the Git LFS objects of packages/circuits/build/** without git-lfs installed.

Reads each LFS pointer file under <build dir> (version / oid sha256 / size), asks the repository's LFS
batch endpoint for download URLs (anonymous, public repo), downloads each object into <cache dir>/<oid>,
checks its sha256 and size against the pointer, then copies it over the pointer file. A file that is
not a pointer is left alone. Nothing is sent except the oid/size list in the batch request.

usage: match-lfs-fetch.py <repo url> <build dir> <cache dir> [--dry-run]
"""
import hashlib, json, os, re, shutil, sys, urllib.request

repo, build, cache = sys.argv[1], sys.argv[2], sys.argv[3]
dry = "--dry-run" in sys.argv
os.makedirs(cache, exist_ok=True)
PTR = re.compile(rb"^version https://git-lfs.github.com/spec/v1\noid sha256:([0-9a-f]{64})\nsize (\d+)\n$")

pointers = {}  # path -> (oid, size)
for root, _, files in os.walk(build):
    for f in files:
        p = os.path.join(root, f)
        if os.path.getsize(p) > 300:
            continue
        m = PTR.match(open(p, "rb").read())
        if m:
            pointers[p] = (m.group(1).decode(), int(m.group(2)))
print(f"{len(pointers)} pointer files, {sum(s for _, s in pointers.values()) / 1e6:.1f} MB")
if dry or not pointers:
    sys.exit(0)

objs = sorted({v for v in pointers.values()})
def batch(chunk):
    req = urllib.request.Request(
        repo.rstrip("/") + "/info/lfs/objects/batch",
        data=json.dumps({"operation": "download", "transfers": ["basic"], "objects": [{"oid": o, "size": s} for o, s in chunk]}).encode(),
        headers={"Accept": "application/vnd.git-lfs+json", "Content-Type": "application/vnd.git-lfs+json"},
    )
    return json.load(urllib.request.urlopen(req, timeout=120))["objects"]

answers = [o for i in range(0, len(objs), 10) for o in batch(objs[i:i + 10])]
for o in answers:
    oid, size = o["oid"], o["size"]
    dest = os.path.join(cache, oid)
    if os.path.exists(dest) and os.path.getsize(dest) == size:
        continue
    if "error" in o or "download" not in o.get("actions", {}):
        sys.exit(f"object {oid}: {o.get('error', 'no download action')}")
    a = o["actions"]["download"]
    r = urllib.request.Request(a["href"], headers=a.get("header", {}))
    h = hashlib.sha256()
    n = 0
    with urllib.request.urlopen(r, timeout=300) as src, open(dest + ".part", "wb") as dst:
        while chunk := src.read(1 << 20):
            h.update(chunk); dst.write(chunk); n += len(chunk)
    if h.hexdigest() != oid or n != size:
        os.remove(dest + ".part")
        sys.exit(f"object {oid}: got sha256 {h.hexdigest()} size {n}, wanted size {size}")
    os.rename(dest + ".part", dest)
    print("fetched", oid[:12], size)
for p, (oid, size) in pointers.items():
    shutil.copyfile(os.path.join(cache, oid), p)
print("replaced", len(pointers), "pointer files")
