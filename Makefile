# slq2d is compiled together with Silq's frontend. The version it is known to
# work with is pinned as the `silq` submodule and used unless SILQ_SRC names
# another source checkout (with its ast/ and util/ submodules).
SILQ_SRC ?= silq
# The D compiler pinned by that checkout (fetched by its dependency script),
# else ldmd2 from PATH. It also builds the programs slq2d emits.
LDMD ?= $(firstword $(wildcard $(SILQ_SRC)/ldc2-$(shell cat $(SILQ_SRC)/version-ldc.txt 2>/dev/null)*/bin/ldmd2) ldmd2)
# Extra D compiler flags, e.g. DFLAGS=-O (slower build, faster emitter).
DFLAGS ?=
# The D compiler keeps all that it makes, some 7 GB here. Where less than 10 GB
# are free it is told to collect what it does not need any more: it takes less
# than 5 GB then, and half as long again.
LOWMEM ?= $(shell awk '/^MemAvailable:/ && $$2 < 10000000 { print "-lowmem" }' /proc/meminfo 2>/dev/null)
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
# Silq's script fetch the D compiler it names (another version may be there
# from before). Nothing is done to a checkout given through SILQ_SRC, and one
# that is at another commit than the pinned one is only mentioned.
frontend:
	@if [ "$(SILQ_SRC)" = silq ]; then \
		test -f silq/ast/semantic_.d || git submodule update --init --recursive silq; \
		case "$$(git submodule status silq 2>/dev/null)" in \
			+*) echo "note: silq/ is not at the commit that slq2d pins; \`git submodule update --init --recursive\` moves it there" >&2;; \
		esac; \
		ls silq/ldc2-$$(cat silq/version-ldc.txt)*/bin/ldmd2 >/dev/null 2>&1 || (cd silq && ./dependencies-release.sh); \
	fi

# The interpreter of the same checkout, for the differential tests. That of the
# submodule is built again when its sources are newer (as after an update).
interpreter: frontend
	@if [ ! -x "$(SILQ_SRC)/silq" ] || { [ "$(SILQ_SRC)" = silq ] && \
		[ -n "$$(find -H silq silq/ast silq/util -maxdepth 1 -name '*.d' -newer silq/silq | head -n 1)" ]; }; then \
		cd "$(SILQ_SRC)" && ./build-release.sh; \
	fi

# The root modules listed before ast/ and util/ are the set this was found to
# build with; it has not been minimised.
$(OUT): slq2d.d hqir2d.d qasm2d.d $(wildcard .git/modules/silq/HEAD $(SILQ_SRC)/.git/HEAD)
	@$(MAKE) --no-print-directory frontend SILQ_SRC="$(SILQ_SRC)"
	@$(MAKE) --no-print-directory build-slq2d SILQ_SRC="$(SILQ_SRC)" OUT="$(OUT)" DFLAGS="$(DFLAGS)"

.PHONY: build-slq2d
build-slq2d:
	@test -f "$(SILQ_SRC)/ast/semantic_.d" || { printf 'No Silq frontend at $(SILQ_SRC): run `git submodule update --init --recursive`, or set SILQ_SRC=/path/to/silq.\n'; exit 2; }
	@mkdir -p "$(abspath $(dir $(OUT)))/obj" "$(abspath $(dir $(OUT)))/config"
	@printf '%s\n%s\n' "$(abspath $(SILQ_SRC))/library" "$(ldmd_cmd)" > "$(abspath $(dir $(OUT)))/config/slq2d_config.txt"
	cd "$(SILQ_SRC)" && $(ldmd_cmd) $(LOWMEM) $(DFLAGS) -J. -Jlibrary -J"$(abspath $(dir $(OUT)))/config" astopt.d help.d hqir.d lsp.d options.d qsim.d "$(abspath slq2d.d)" "$(abspath hqir2d.d)" "$(abspath qasm2d.d)" ast/*.d util/*.d -od="$(abspath $(dir $(OUT)))/obj" -of="$(abspath $(OUT))"

# Differential tests against the Silq interpreter; they skip if a tool is missing.
test: $(OUT) interpreter
	SILQ="$(SILQ)" SLQ2D="$(abspath $(OUT))" $(PYTHON) -m unittest discover -s tests -p 'test_*.py' -v

clean:
	rm -rf build tests/__pycache__
