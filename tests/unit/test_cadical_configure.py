#!/usr/bin/env python3
# Copyright (c) 2026, SRI International
# SPDX-License-Identifier: BSD-3-Clause
"""Tests for the CaDiCaL 3.1.0 check in configure.ac.

The test runs configure.ac in a temporary directory against stub libraries,
not against a real CaDiCaL. CPPFLAGS and LDFLAGS in the environment must
locate GMP only, and must not define any HAVE_* macro. CC selects the
compiler (default cc).
"""
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[2]
CC = shlex.split(os.environ.get("CC", "cc"))

HEADER = """\
#include <stddef.h>
typedef struct CCaDiCaL CCaDiCaL;
struct COption { const char *name; int def, lo, hi; };
struct COption *ccadical_options(CCaDiCaL *, size_t *);
"""
NEW_SRC = """\
#include <stddef.h>
typedef struct CCaDiCaL CCaDiCaL;
struct COption { const char *name; int def, lo, hi; };
struct COption *ccadical_options(CCaDiCaL *s, size_t *n) { (void) s; (void) n; return NULL; }
"""
OLD_SRC = "const char *ccadical_signature(void) { return \"3.0.1\"; }\n"


def build_archive(directory, source):
    directory.mkdir(parents=True)
    (directory / "lib.c").write_text(source)
    subprocess.run([*CC, "-c", "lib.c", "-o", "lib.o"], cwd=directory, check=True)
    subprocess.run(["ar", "rcs", "libcadical.a", "lib.o"], cwd=directory, check=True)


class CadicalConfigure(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(tempfile.mkdtemp(prefix="yices-cadical-configure-"))
        for name in ("configure.ac", "config.guess", "config.sub", "install-sh",
                     "make.include.in", "yices.pc.in"):
            shutil.copy(REPO / name, cls.root / name)
        (cls.root / "configs").mkdir()
        subprocess.run(["autoconf"], cwd=cls.root, check=True)
        cls.include = cls.root / "stub/include"
        cls.include.mkdir(parents=True)
        (cls.include / "ccadical.h").write_text(HEADER)
        cls.new = cls.root / "stub/new"
        cls.old = cls.root / "stub/old"
        build_archive(cls.new, NEW_SRC)
        build_archive(cls.old, OLD_SRC)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.root, ignore_errors=True)

    def setUp(self):
        for path in (self.root / "configs").iterdir():
            path.unlink()

    def configure(self, cppflags, ldflags, libs, *args):
        env = dict(os.environ)
        env["CPPFLAGS"] = (env.get("CPPFLAGS", "") + " " + cppflags).strip()
        env["LDFLAGS"] = (env.get("LDFLAGS", "") + " " + ldflags).strip()
        env["LIBS"] = libs
        return subprocess.run(["./configure", *args], cwd=self.root, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True)

    def make_include(self):
        files = list((self.root / "configs").glob("make.include.*"))
        self.assertEqual(len(files), 1, files)
        return files[0].read_text()

    # Where the CaDiCaL delegate is enabled, if the CaDiCaL 3.1.0 check fails,
    # then configure shall stop with an error message that contains "CaDiCaL
    # 3.1.0 or later is required" and names CPPFLAGS, LDFLAGS and LIBS.
    def test_old_library_stops_configure(self):
        for define in ("-DHAVE_CADICAL", "-DHAVE_CADICAL=1"):
            with self.subTest(define=define):
                for path in (self.root / "configs").iterdir():
                    path.unlink()
                result = self.configure(f"{define} -I{self.include}",
                                        f"-L{self.old}", "-lcadical")
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("CaDiCaL 3.1.0 or later is required", result.stdout)
                lines = [l for l in result.stdout.splitlines() if "error:" in l]
                self.assertTrue(lines, result.stdout)
                for word in ("CPPFLAGS", "LDFLAGS", "LIBS"):
                    self.assertIn(word, lines[0])
                self.assertEqual(list((self.root / "configs").glob("make.include.*")), [])

    # Where the CaDiCaL delegate is enabled, when the CaDiCaL 3.1.0 check
    # passes, configure shall write HAVE_CADICAL_DELEGATE=yes to
    # configs/make.include.<platform>.
    def test_new_library_sets_delegate_yes(self):
        result = self.configure(f"-DHAVE_CADICAL -I{self.include}",
                                f"-L{self.new}", "-lcadical")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("HAVE_CADICAL_DELEGATE=yes", self.make_include().splitlines())

    # Where the CaDiCaL delegate is enabled, when the CaDiCaL 3.1.0 check
    # passes, configure shall write HAVE_CADICAL_DELEGATE=yes to
    # configs/make.include.<platform>.
    def test_static_include_dir_finds_header(self):
        result = self.configure("-DHAVE_CADICAL", f"-L{self.new}", "-lcadical",
                                f"--with-static-delegates-include-dir={self.include}")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("HAVE_CADICAL_DELEGATE=yes", self.make_include().splitlines())

    # Where the CaDiCaL delegate is not enabled, configure shall not run the
    # CaDiCaL 3.1.0 check.
    def test_check_skipped_without_delegate(self):
        result = self.configure(f"-I{self.include}", f"-L{self.old}", "-lcadical")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("CaDiCaL 3.1.0", result.stdout)
        self.assertIn("HAVE_CADICAL_DELEGATE=no", self.make_include().splitlines())


if __name__ == "__main__":
    unittest.main()
