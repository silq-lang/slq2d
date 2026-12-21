# slq2d is compiled together with Silq's frontend, so it needs a Silq source
# checkout (with its ast/ and util/ submodules) and that checkout's LDC.
SILQ_SRC ?=
LDMD ?= $(firstword $(wildcard $(SILQ_SRC)/ldc2-$(shell cat $(SILQ_SRC)/version-ldc.txt 2>/dev/null)*/bin/ldmd2) ldmd2)
# Extra D compiler flags, e.g. DFLAGS=-O (slower build, faster emitter).
DFLAGS ?=
SILQ ?= silq
# D compiler for the emitted code in the tests; defaults to the one that builds slq2d.
DC ?= $(ldmd_cmd)
PYTHON ?= python3
OUT ?= build/slq2d

# The recipe runs inside $(SILQ_SRC) (for Silq's -J string imports), so paths
# must be absolute; a bare command name such as `ldmd2` is left for PATH lookup.
ldmd_cmd = $(if $(findstring /,$(LDMD)),$(abspath $(LDMD)),$(LDMD))

.PHONY: all test clean
all: $(OUT)

# The root modules listed before ast/ and util/ are the set this was found to
# build with; it has not been minimised.
$(OUT): slq2d.d
	@test -n "$(SILQ_SRC)" && test -f "$(SILQ_SRC)/ast/semantic_.d" || { printf 'Set SILQ_SRC=/path/to/silq (a source checkout with its ast and util submodules).\n'; exit 2; }
	@mkdir -p "$(abspath $(dir $(OUT)))/obj" "$(abspath $(dir $(OUT)))/config"
	@printf '%s\n' "$(abspath $(SILQ_SRC))/library" > "$(abspath $(dir $(OUT)))/config/slq2d_config.txt"
	cd "$(SILQ_SRC)" && $(ldmd_cmd) $(DFLAGS) -J. -Jlibrary -J"$(abspath $(dir $(OUT)))/config" astopt.d help.d hqir.d lsp.d options.d qsim.d "$(abspath slq2d.d)" ast/*.d util/*.d -od="$(abspath $(dir $(OUT)))/obj" -of="$(abspath $(OUT))"

# Differential tests against the Silq interpreter; they skip if a tool is missing.
test:
	SILQ="$(SILQ)" SLQ2D="$(abspath $(OUT))" SILQ_SRC="$(SILQ_SRC)" DC="$(DC)" $(PYTHON) -m unittest discover -s tests -p 'test_*.py' -v

clean:
	rm -rf build tests/__pycache__
