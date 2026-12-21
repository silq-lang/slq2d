# slq2d is compiled together with Silq's frontend. The version it is known to
# work with is pinned as the `silq` submodule and used unless SILQ_SRC names
# another source checkout (with its ast/ and util/ submodules).
SILQ_SRC ?= silq
# The D compiler pinned by that checkout (fetched by its dependency script),
# else ldmd2 from PATH. The tests build the emitted programs with it too.
LDMD ?= $(firstword $(wildcard $(SILQ_SRC)/ldc2-$(shell cat $(SILQ_SRC)/version-ldc.txt 2>/dev/null)*/bin/ldmd2) ldmd2)
# Extra D compiler flags, e.g. DFLAGS=-O (slower build, faster emitter).
DFLAGS ?=
# The reference interpreter for the tests: built from the same checkout.
SILQ ?= $(SILQ_SRC)/silq
PYTHON ?= python3
OUT ?= build/slq2d

# The recipe runs inside $(SILQ_SRC) (for Silq's -J string imports), so paths
# must be absolute; a bare command name such as `ldmd2` is left for PATH lookup.
ldmd_cmd = $(if $(findstring /,$(LDMD)),$(abspath $(LDMD)),$(LDMD))

.PHONY: all test clean frontend interpreter
all: $(OUT)

# The pinned frontend: check the submodule out with its own submodules and let
# Silq's script fetch the D compiler it names. Nothing is done to a checkout
# given through SILQ_SRC.
frontend:
	@if [ "$(SILQ_SRC)" = silq ]; then \
		test -f silq/ast/semantic_.d || git submodule update --init --recursive silq; \
		ls silq/ldc2-*/bin/ldmd2 >/dev/null 2>&1 || (cd silq && ./dependencies-release.sh); \
	fi

# The interpreter of the same checkout, for the differential tests.
interpreter: frontend
	@test -x "$(SILQ_SRC)/silq" || (cd "$(SILQ_SRC)" && ./build-release.sh)

# The root modules listed before ast/ and util/ are the set this was found to
# build with; it has not been minimised.
$(OUT): slq2d.d $(wildcard .git/modules/silq/HEAD $(SILQ_SRC)/.git/HEAD)
	@$(MAKE) --no-print-directory frontend SILQ_SRC="$(SILQ_SRC)"
	@$(MAKE) --no-print-directory build-slq2d SILQ_SRC="$(SILQ_SRC)" OUT="$(OUT)" DFLAGS="$(DFLAGS)"

.PHONY: build-slq2d
build-slq2d:
	@test -f "$(SILQ_SRC)/ast/semantic_.d" || { printf 'No Silq frontend at $(SILQ_SRC): run `git submodule update --init --recursive`, or set SILQ_SRC=/path/to/silq.\n'; exit 2; }
	@mkdir -p "$(abspath $(dir $(OUT)))/obj" "$(abspath $(dir $(OUT)))/config"
	@printf '%s\n' "$(abspath $(SILQ_SRC))/library" > "$(abspath $(dir $(OUT)))/config/slq2d_config.txt"
	cd "$(SILQ_SRC)" && $(ldmd_cmd) $(DFLAGS) -J. -Jlibrary -J"$(abspath $(dir $(OUT)))/config" astopt.d help.d hqir.d lsp.d options.d qsim.d "$(abspath slq2d.d)" ast/*.d util/*.d -od="$(abspath $(dir $(OUT)))/obj" -of="$(abspath $(OUT))"

# Differential tests against the Silq interpreter; they skip if a tool is missing.
test: $(OUT) interpreter
	SILQ="$(abspath $(SILQ))" SLQ2D="$(abspath $(OUT))" SILQ_SRC="$(abspath $(SILQ_SRC))" DC="$(ldmd_cmd)" $(PYTHON) -m unittest discover -s tests -p 'test_*.py' -v

clean:
	rm -rf build tests/__pycache__
