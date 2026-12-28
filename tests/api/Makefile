#########################################################################
#
#  Copyright (c) 2026, SRI International
#  SPDX-License-Identifier: BSD-3-Clause
#
#########################################################################                

#
# tests/unit/Makefile
#
# Must be invoked with the following variables set
#
#   YICES_TOP_DIR = top-level directory for Yices
#   YICES_MODE = build mode
#   YICES_MAKE_INCLUDE = configuration file to include
#   ARCH = architecture (e.g, i686-pc-linux-gnu)
#   POSIXOS = OS (e.g., linux)
#   BUILD = target build director (normally build/$(ARCH)-$(YICES_MODE))
#
# Config variables are imported by including the file
#   $(YICES_TOP_DIR)/$(YICES_MAKE_INCLUDE)
#

SHELL=/bin/sh

ifeq (,$(YICES_TOP_DIR))
 $(error "YICES_TOP_DIR is undefined")
endif

ifeq (,$(YICES_MAKE_INCLUDE))
 $(error "YICES_MAKE_INCLUDE is undefined")
endif

conf=$(YICES_TOP_DIR)/$(YICES_MAKE_INCLUDE)

include $(conf)



#
# build subdirectories
#
objdir := $(BUILD)/obj
libdir := $(BUILD)/lib
bindir := $(BUILD)/bin

static_objdir := $(BUILD)/static_obj
static_libdir := $(BUILD)/static_lib
static_bindir := $(BUILD)/static_bin


#
# All source files in this directory
#
src_c := $(wildcard *.c)

#
# Dependencies and binaries
#
dep := $(src_c:%.c=$(objdir)/%.d)
static_dep := $(src_c:%.c=$(static_objdir)/%.d)

tests := $(src_c:%.c=$(bindir)/%$(EXEEXT))
static_tests := $(src_c:%.c=$(static_bindir)/%$(EXEEXT))

#
# Archives to link with:
# - libyices: objects compiled with the PIC option
# - static_libyices: compiled without the PIC option
#
libyices := $(libdir)/libyices.a
static_libyices := $(static_libdir)/libyices.a

#
# Whether we are building for a big endian architecture
#
ifeq ($(WORDS_BIGENDIAN),yes)
  YICES_CPPFLAGS += -DWORDS_BIGENDIAN
endif

#
# Whether we have support for mcsat
#
ifeq ($(ENABLE_MCSAT),yes)
  YICES_CPPFLAGS+=-DHAVE_MCSAT
endif

#
# Whether we have thread safety
# If so on Unix systems, we must add -pthread to CFLAGS
#
PTRHEAD=
ifeq ($(THREAD_SAFE),1)
  YICES_CPPFLAGS += -DTHREAD_SAFE
  PTHREAD= -pthread
endif


#
# OS-dependent compilation flags
# -fPIC: default on Darwin/Cygwin/Mingw (and causes
#  compilation warning if present)
# -static: not supported by Darwin and our Solaris2.10
# matchine
#
# All tests are linked with libyices.a
# so we don't want any dllimport/export in yices.h
# So we use -DNOYICES_DLL on cygwin and mingw
#
ifeq ($(POSIXOS),cygwin)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DCYGWIN -DNOYICES_DLL
  PIC=
  STATIC=-static -static-libgcc
  BIN_LDFLAGS = -Wl,--stack,8388608
else
ifeq ($(POSIXOS),mingw)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DMINGW -DNOYICES_DLL -D__USE_MINGW_ANSI_STDIO
  PIC=
  STATIC=-static
  BIN_LDFLAGS = -Wl,--stack,8388608
else
ifeq ($(POSIXOS),darwin)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DMACOSX
  YICES_CFLAGS += -fvisibility=hidden $(PTHREAD)
  PIC=-fPIC
  STATIC=
else
ifeq ($(POSIXOS),sunos)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DSOLARIS
  YICES_CFLAGS += -fvisibility=hidden $(PTHREAD)
  PIC=-fPIC
  STATIC=
else
ifeq ($(POSIXOS),linux)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DLINUX
  YICES_CFLAGS += -fvisibility=hidden $(PTHREAD)
  PIC=-fPIC
  STATIC=-static
  YICES_LIBS+=$(PTHREAD)
else
ifeq ($(POSIXOS),freebsd)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DFREEBSD
  YICES_CFLAGS += -fvisibility=hidden $(PTHREAD)
  PIC=-fPIC
  STATIC=-static
else
ifeq ($(POSIXOS),netbsd)
  PIC=-fPIC
  STATIC=-static
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNETBSD
  YICES_CFLAGS += -fvisibility=hidden $(PTHREAD)
  BIN_LDFLAGS=
  libyices_dynamic=$(libdir)/$(libyices_so)
  static_libyices_dynamic=$(static_libdir)/$(libyices_so)
else
ifeq ($(POSIXOS),unix)
  PIC=-fPIC
  STATIC=-static
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DLINUX
  YICES_CFLAGS += -fvisibility=hidden $(PTHREAD)
  BIN_LDFLAGS=
  libyices_dynamic=$(libdir)/$(libyices_so)
  static_libyices_dynamic=$(static_libdir)/$(libyices_so)
else
 $(error "Don't know how to compile on $(POSIXOS)")
endif
endif
endif
endif
endif
endif
endif
endif


#
# Warning levels
#
YICES_CFLAGS += -Wall -Wredundant-decls -Wextra -Wpedantic
ifeq ($(POSIXOS),mingw)
  YICES_CFLAGS += -Wno-format
endif


#
# Compilation flags dependent on MODE
#
ifeq ($(YICES_MODE),release)
  YICES_CFLAGS := $(YICES_CFLAGS) -O3 -fomit-frame-pointer $(NO_STACK_PROTECTOR)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNDEBUG
else
ifeq ($(YICES_MODE),devel)
  YICES_CFLAGS := $(YICES_CFLAGS) -O3 -fomit-frame-pointer $(NO_STACK_PROTECTOR)
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNDEBUG
else
ifeq ($(YICES_MODE),profile)
  YICES_CFLAGS := $(YICES_CFLAGS) -O3 -pg
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNDEBUG
else
ifeq ($(YICES_MODE),gcov)
  YICES_CFLAGS := $(YICES_CFLAGS) -fprofile-arcs -ftest-coverage
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNDEBUG
else
ifeq ($(YICES_MODE),sanitize)
YICES_CFLAGS := $(YICES_CFLAGS) -O3 -g -fsanitize=address,undefined -fno-omit-frame-pointer
YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNDEBUG
else
ifeq ($(findstring $(YICES_MODE),valgrind quantify purify),$(YICES_MODE))
  YICES_CFLAGS := $(YICES_CFLAGS) -O3 -g
  YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNDEBUG
else
ifeq ($(YICES_MODE),gperftools)
YICES_CFLAGS := $(YICES_CFLAGS) -O3 -g
YICES_CPPFLAGS := $(YICES_CPPFLAGS) -DNDEBUG
ifeq ($(POSIXOS),linux)
  YICES_LIBS += -Wl,--no-as-needed -lprofiler
else
  YICES_LIBS += -lprofiler
endif
else
#
# debug mode
#
YICES_CFLAGS := $(YICES_CFLAGS) -g
endif
endif
endif
endif
endif
endif
endif

#
# If CFLAGS is on the make command line, make ignores a plain CFLAGS
# assignment. Thus we put our flags in YICES_CFLAGS. The user's CFLAGS
# (from configure or from the command line) come after our flags, so
# the user's flags win. Keep this line after all YICES_CFLAGS assignments.
#
override CFLAGS := $(YICES_CFLAGS) $(CFLAGS) $(C_STD)

#
# Tests that reach into internal headers to inspect solver-internal state.
# Those headers use zero-size flexible-array idioms and signed/unsigned
# comparisons that are accepted when compiled by the main src/ build but trip
# -Wpedantic / -Wextra under -Werror. Relax those two warnings for these test
# objects so the test binaries can still link against the regular
# libyices.{a,so} and run via run_test.sh.
#
# Keep these lines after the 'override CFLAGS' line. Then each line
# removes only -Wpedantic and -Wextra from the final CFLAGS.
#
internal_header_tests :=         \
     test_context_delegate_stats \
     issue_414_mcsat             \
     test_model_clone_project    \
     test_mcsat_uf_trail_scans   \
     test_unsat_phase_reset      \
     type_table_gc

$(internal_header_tests:%=$(objdir)/%.o) $(internal_header_tests:%=$(static_objdir)/%.o):  \
  CFLAGS := $(filter-out -Wpedantic -Wextra,$(CFLAGS))

#
# Link command for purify/quantify
#
ifeq ($(POSIXOS),sunos)
ifeq ($(YICES_MODE),purify)
LNK := purify $(CC)
else
ifeq ($(YICES_MODE),quantify)
LNK := quantify $(CC)
else
LNK := $(CC)
endif
endif
else
# not solaris
LNK := $(CC)
endif


#
# Final CPPFLAGS: the include directories (-I../../src first), then the
# user's CPPFLAGS, then our flags. Keep this line after all
# YICES_CPPFLAGS assignments.
#
override CPPFLAGS := -I../../src -I../../src/include $(CPPFLAGS) $(YICES_CPPFLAGS)

#
# Final LIBS: the user's LIBS, then our libraries. This is the old order.
# Keep this line after all YICES_LIBS assignments.
#
override LIBS := $(LIBS) $(YICES_LIBS)


#
# More CPPFLAGS for compiling static objects
#
ifneq ($(STATIC_GMP_INCLUDE_DIR),)
  STATIC_CPP_GMP := -I$(STATIC_GMP_INCLUDE_DIR)
endif

ifneq ($(STATIC_LIBPOLY_INCLUDE_DIR),)
  STATIC_CPP_LIBPOLY := -I$(STATIC_LIBPOLY_INCLUDE_DIR)
endif

ifneq ($(STATIC_DELEGATES_INCLUDE_DIR),)
  STATIC_CPP_DELEGATES := -I$(STATIC_DELEGATES_INCLUDE_DIR)
endif

STATIC_CPPFLAGS := $(STATIC_CPP_GMP) $(STATIC_CPP_LIBPOLY) $(STATIC_CPP_DELEGATES) $(CPPFLAGS)

#
# These are not needed for the tests -DNOYICES_DLL is already
# in CPPFLAGS
#
# ifeq ($(POSIXOS),cygwin)
#   STATIC_CPPFLAGS += -DNOYICES_DLL
# else
# ifeq ($(POSIXOS),mingw)
#   STATIC_CPPFLAGS += -DNOYICES_DLL
# endif
# endif


#
# LIBS for compiling in static mode
#
# We need to remove -lgmp from LIBS in static mode, otherwise adding
# $(STATIC_GMP) does not work on Darwin and cygwin
#
# Also, we want $(STATIC_GMP) last in this list
#
NOGMP_LIBS := $(subst -lpoly,,$(subst -lgmp,,$(LIBS)))

KISSAT_REWRITE_SCRIPT := $(YICES_TOP_DIR)/scripts/rewrite-kissat-kitten-symbols.sh
KISSAT_NM ?= nm
STATIC_NOGMP_LIBS := $(NOGMP_LIBS)
static_delegate_deps :=
static_delegate_guard :=

ifeq ($(HAVE_CADICAL_DELEGATE):$(HAVE_KISSAT_DELEGATE),yes:yes)
  static_delegate_guard := check-static-kissat-rewrite
  ifneq ($(STATIC_KISSAT_YICES),)
    static_delegate_deps := $(STATIC_KISSAT_YICES)
    STATIC_NOGMP_LIBS := $(subst -lkissat,$(STATIC_KISSAT_YICES),$(STATIC_NOGMP_LIBS))
    ifneq ($(STATIC_KISSAT_RAW),)
      STATIC_NOGMP_LIBS := $(subst $(STATIC_KISSAT_RAW),$(STATIC_KISSAT_YICES),$(STATIC_NOGMP_LIBS))
    endif
    STATIC_NOGMP_LIBS := $(subst ./libkissat.a,$(STATIC_KISSAT_YICES),$(STATIC_NOGMP_LIBS))
    STATIC_NOGMP_LIBS := $(subst libkissat.a,$(STATIC_KISSAT_YICES),$(STATIC_NOGMP_LIBS))
  endif
endif

STATIC_LIBS := $(STATIC_NOGMP_LIBS) $(STATIC_LIBPOLY) $(STATIC_GMP)

.PHONY: check-static-kissat-rewrite

check-static-kissat-rewrite: $(static_delegate_deps)
	@ archive="$(STATIC_KISSAT_YICES)"; \
	  remedy() { \
	    echo "" >&2; \
	    echo "Why this check exists. CaDiCaL and Kissat both export private Kitten" >&2; \
	    echo "symbols. A static build that links both delegates must use a Kissat" >&2; \
	    echo "archive whose private Kitten symbols have been renamed. Without that," >&2; \
	    echo "one solver's internal calls can bind to the other's Kitten, and no" >&2; \
	    echo "link error reports it." >&2; \
	    echo "" >&2; \
	    echo "How to fix it. Configure with" >&2; \
	    echo "    --with-static-delegates=DIR" >&2; \
	    echo "where DIR holds libcadical.a and libkissat.a. make then generates" >&2; \
	    echo "libkissat_yices.a in that directory by running" >&2; \
	    echo "scripts/rewrite-kissat-kitten-symbols.sh over the raw Kissat archive." >&2; \
	    echo "On macOS, set KISSAT_SOURCE_DIR to the configured Kissat source tree" >&2; \
	    echo "that produced the raw archive; binary objcopy rewriting is unsafe there." >&2; \
	    echo "" >&2; \
	    echo "Current values." >&2; \
	    echo "    STATIC_DEPDIR = $(STATIC_DEPDIR)" >&2; \
	    echo "    STATIC_KISSAT_YICES = $(STATIC_KISSAT_YICES)" >&2; \
	    echo "    KISSAT_NM = $(KISSAT_NM)" >&2; \
	    echo "    KISSAT_SOURCE_DIR = $(KISSAT_SOURCE_DIR)" >&2; \
	    echo "" >&2; \
	    echo "Where to read more. doc/COMPILING, section 4a, CaDiCaL and Kissat SAT" >&2; \
	    echo "delegates, has the full configure invocation." >&2; \
	  }; \
	  if test -z "$$archive"; then \
	    echo "Kissat namespacing check failed: no archive was selected for the static link." >&2; \
	    echo "Expected STATIC_KISSAT_YICES to name a supplied or generated libkissat_yices.a." >&2; \
	    remedy; \
	    exit 1; \
	  fi; \
	  if test ! -f "$$archive"; then \
	    echo "Kissat namespacing check failed: selected archive not found: $$archive" >&2; \
	    remedy; \
	    exit 1; \
	  fi; \
	  if ! command -v "$(KISSAT_NM)" >/dev/null 2>&1; then \
	    echo "Kissat namespacing check failed: symbol reader not found: $(KISSAT_NM)" >&2; \
	    echo "Set KISSAT_NM to a symbol reader that can list archive symbols." >&2; \
	    remedy; \
	    exit 1; \
	  fi; \
	  if ! "$(KISSAT_NM)" -g "$$archive" | awk '{ name=$$NF; if (name ~ /^_?yices_kissat_kitten_/) found=1 } END { exit found ? 0 : 1 }'; then \
	    echo "Kissat namespacing check failed: no yices_kissat_kitten_* symbols in $$archive" >&2; \
	    echo "That archive is a raw Kissat build, not a renamed one." >&2; \
	    remedy; \
	    exit 1; \
	  fi; \
	  if "$(KISSAT_NM)" -g "$$archive" | awk '{ name=$$NF; if (name ~ /^_?kitten_/) found=1 } END { exit found ? 0 : 1 }'; then \
	    echo "Kissat namespacing check failed: raw kitten_* symbols survive in $$archive" >&2; \
	    "$(KISSAT_NM)" -g "$$archive" | awk '{ name=$$NF; if (name ~ /^_?kitten_/) print name }' >&2; \
	    echo "The rename step ran but did not cover the symbols listed above." >&2; \
	    remedy; \
	    exit 1; \
	  fi; \
	  if "$(KISSAT_NM)" -g "$$archive" | awk '{ name=$$NF; if (name ~ /^_?(new_learned_klause|completely_backtrack_to_root_level)$$/) found=1 } END { exit found ? 0 : 1 }'; then \
	    echo "Kissat namespacing check failed: raw private Kitten helpers survive in $$archive" >&2; \
	    "$(KISSAT_NM)" -g "$$archive" | awk '{ name=$$NF; if (name ~ /^_?(new_learned_klause|completely_backtrack_to_root_level)$$/) print name }' >&2; \
	    echo "The rename step ran but did not cover the symbols listed above." >&2; \
	    remedy; \
	    exit 1; \
	  fi; \
	  echo "Verified namespaced Kissat archive: $$archive"

ifeq ($(STATIC_KISSAT_YICES_GENERATED),yes)
$(STATIC_DEPDIR):
	$(MKDIR_P) $@

$(STATIC_KISSAT_YICES): $(STATIC_KISSAT_RAW) $(KISSAT_REWRITE_SCRIPT) | $(STATIC_DEPDIR)
	$(KISSAT_REWRITE_SCRIPT) \
	  --input $(STATIC_KISSAT_RAW) \
	  --output $@ \
	  --rename-file $(STATIC_DEPDIR)/kissat-kitten-renames.txt
endif


# Dependency file
$(objdir)/%.d: %.c
	@ echo Building dependency file $@
	@ $(CC) -MM $(CPPFLAGS) $< > $@.tmp
	@ $(SED) 's,\($*\).o[ :]*,$(objdir)/\1.o $@ : , g' < $@.tmp > $@
	@ rm -f $@.tmp

$(static_objdir)/%.d: %.c
	@ echo Building dependency file $@
	@ $(CC) -MM $(STATIC_CPPFLAGS) $< > $@.tmp
	@ $(SED) 's,\($*\).o[ :]*,$(static_objdir)/\1.o $@ : , g' < $@.tmp > $@
	@ rm -f $@.tmp

#
# Dependency files
#
$(objdir)/%.d: %.c
	@set -e; echo Building dependency file $@ ; \
	$(CC) -MM -MG -MT $*.o $(CFLAGS) $(CPPFLAGS) $< > $@.$$$$ ; \
	$(SED) 's,\($*\).o[ :]*,$(objdir)/\1.o $@ : , g' < $@.$$$$ > $@ ; \
	rm -f $@.$$$$

$(static_objdir)/%.d: %.c
	@set -e; echo Building dependency file $@ ; \
	$(CC) -MM -MG -MT $*.o $(CFLAGS) $(STATIC_CPPFLAGS) $< > $@.$$$$ ; \
	$(SED) 's,\($*\).o[ :]*,$(static_objdir)/\1.o $@ : , g' < $@.$$$$ > $@ ; \
	rm -f $@.$$$$


static_goals := $(filter %-static,$(MAKECMDGOALS))
dyn_goals := $(filter-out %-static,$(MAKECMDGOALS))

ifneq ($(dyn_goals),)
 include $(dep)
 include $(bin_dep)
 include $(version_dep)
endif

ifneq ($(static_goals),)
 include $(static_dep)
 include $(static_bin_dep)
 include $(static_version_dep)
endif


# Objects
$(objdir)/%.o: %.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(PIC) -c $< -o $@

$(static_objdir)/%.o: %.c
	$(CC) $(STATIC_CPPFLAGS) $(CFLAGS) -c $< -o $@


# All test binaries, using dynamic GMP library
all: $(tests)
	@ echo === Running tests ===
	@ rm -f *.log
	@ for test in $^ ; do ./run_test.sh $$test || exit 1 ; done
	@ echo
	@ ./print_summary.sh tests.log

$(bindir)/%$(EXEEXT): $(objdir)/%.o $(libyices)
	$(LNK) $(CFLAGS) $(LDFLAGS) $(BIN_LDFLAGS) -o $@ $<  $(libyices) $(LIBS)


# Test binaries compiled statically
all-static: $(static_tests)
	@ echo === Running tests ===
	@ rm -f *.log
	@ for test in $^ ; do ./run_test.sh $$test || exit 1 ; done
	@ echo
	@ ./print_summary.sh tests.log

$(static_bindir)/%$(EXEEXT): $(static_objdir)/%.o $(static_libyices) $(static_delegate_guard) $(static_delegate_deps)
	$(LNK) $(CFLAGS) $(LDFLAGS) $(BIN_LDFLAGS) $(STATIC) -o $@ $<  $(static_libyices) $(STATIC_LIBS)


.PHONY: all all-static


#
# rules to avoid triggering the .DEFAULT rule if .h or .c files have been deleted
#
%.h:
	@ echo
	@ echo "$@ missing"
	@ echo

%.c:
	@ echo
	@ echo "Missing source file: $@"
	@ echo




# For debugging
.DEFAULT:
	@ echo
	@ echo "*** src/Mafefile ***"
	@ echo
	@ echo "target is $@"
	@ echo
	@ echo "ARCH is $(ARCH)"
	@ echo "POSIXOS is $(POSIXOS)"
	@ echo "YICES_TOP_DIR is $(YICES_TOP_DIR)"
	@ echo "YICES_MAKE_INCLUDE is $(YICES_MAKE_INCLUDE)"
	@ echo "YICES_MODE is $(YICES_MODE)"
	@ echo "BUILD is $(BUILD)"
	@ echo
	@ echo "Configuration"
	@ echo "  EXEEXT   = $(EXEEXT)"
	@ echo "  SED      = $(SED)"
	@ echo "  LN_S     = $(LN_S)"
	@ echo "  MKDIR_P  = $(MKDIR_P)"
	@ echo "  CC       = $(CC)"
	@ echo "  CPPFLAGS = $(CPPFLAGS)"
	@ echo "  CFLAGS   = $(CFLAGS)"
	@ echo "  LIBS     = $(LIBS)"
	@ echo "  LDFLAGS  = $(LDFLAGS)"
	@ echo "  LD       = $(LD)"
	@ echo "  AR       = $(AR)"
	@ echo "  RANLIB   = $(RANLIB)"
	@ echo "  STATIC_GMP = $(STATIC_GMP)"
	@ echo "  STATIC_GMP_INCLUDE_DIR = $(STATIC_GMP_INCLUDE_DIR)"
	@ echo
