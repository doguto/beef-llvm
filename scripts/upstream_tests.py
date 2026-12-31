# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Gives access to the files of llvm/test that the sparse checkout of the toolchain leaves out.

They are read from the history of the toolchain's clone. What that does not hold yet is fetched in one request into
build/upstream.git, so that the toolchain stays as it is. The files are written to build/upstream-tests.
"""
import fcntl
import fnmatch
import functools
import os
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain")).resolve()
PROJECT = TOOLCHAIN / "llvm-project"
FILES = ROOT / "build/upstream-tests"
OBJECTS = ROOT / "build/upstream.git"


def git(*arguments, lazy=False, **options):
    environment = dict(os.environ, GIT_OBJECT_DIRECTORY=str(OBJECTS), GIT_ALTERNATE_OBJECT_DIRECTORIES=str(PROJECT / ".git/objects"),
                       GIT_NO_LAZY_FETCH="0" if lazy else "1")
    command = ["git", "-c", "gc.auto=0", "-c", "maintenance.auto=false", "-C", str(PROJECT)]
    return subprocess.run(command + list(arguments), env=environment, stdout=subprocess.PIPE, check=True, **options).stdout


@functools.cache
def tree():
    """The object of each file below llvm/test."""
    OBJECTS.mkdir(parents=True, exist_ok=True)
    result = {}
    for line in git("ls-tree", "-r", "-z", "HEAD:llvm/test").split(b"\0"):
        if line:
            mode_and_object, path = line.split(b"\t")
            if not mode_and_object.startswith(b"120000"):
                result[path.decode()] = mode_and_object.split()[2].decode()
    return result


def fetch(paths):
    objects = {path: tree()[path] for path in paths if not (FILES / path).exists()}
    if not objects:
        return
    missing = re.findall(r"^\?(\w+)", git("rev-list", "--objects", "--no-walk", "--missing=print", "HEAD:llvm/test").decode(), re.M)
    missing = sorted(set(missing) & set(objects.values()))
    if missing:
        git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "origin", "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no",
            "--filter=blob:none", "--stdin", lazy=True, input="\n".join(missing).encode())
    data = git("cat-file", "--batch", input="\n".join(objects.values()).encode())
    position = 0
    for path in objects:
        end = data.index(b"\n", position)
        size = int(data[position:end].split()[2])
        target = FILES / path
        target.parent.mkdir(parents=True, exist_ok=True)
        temporary = target.with_name(target.name + ".new")
        temporary.write_bytes(data[end + 1:end + 1 + size])
        temporary.replace(target)
        position = end + size + 2


def files(patterns):
    """The paths, relative to llvm/test, that match a pattern each; all of them exist below FILES afterwards."""
    with open(ROOT / "build/upstream-tests.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        result = sorted({path for pattern in patterns for path in fnmatch.filter(tree(), pattern)})
        fetch(result)
    return result
