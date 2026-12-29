# slq2d is compiled together with Silq's frontend. The version it is known to
# work with is pinned as the `silq` submodule and used unless SILQ_SRC names
# another source checkout (with its ast/ and util/ submodules).
SILQ_SRC ?= silq
# The D compiler pinned by that checkout (fetched by its dependency script),
# else ldmd2 from PATH. It also builds the programs slq2d emits.
LDMD ?= $(firstword $(wildcard $(SILQ_SRC)/ldc2-$(shell cat $(SILQ_SRC)/version-ldc.txt 2>/dev/null)*/bin/ldmd2) ldmd2)
# D compiler flags. `make DFLAGS=` builds in a fifth of the time, for a slq2d
# that takes twice as long to translate a program.
DFLAGS ?= -O
# So many compilers work at the same time: one per processor, as far as there are
# 2.2 GB of free memory for each. (With less than 4 GB, the compiler is told to
# collect what it does not need any more, which takes longer.)
free_mb = $(shell awk '/^MemAvailable:/ { print int($$2/1000) }' /proc/meminfo 2>/dev/null || echo 8000)
JOBS ?= $(shell n=$$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1); m=$$(($(or $(free_mb),8000)/2200)); [ "$$m" -lt 1 ] && m=1; [ "$$n" -lt "$$m" ] && m=$$n; echo $$m)
LOWMEM ?= $(shell [ "$(or $(free_mb),8000)" -lt 4000 ] && echo -lowmem)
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

$(OUT): slq2d.d hqir2d.d qasm2d.d $(wildcard .git/modules/silq/HEAD $(SILQ_SRC)/.git/HEAD)
	@$(MAKE) --no-print-directory frontend SILQ_SRC="$(SILQ_SRC)"
	@$(MAKE) --no-print-directory build-slq2d SILQ_SRC="$(SILQ_SRC)" OUT="$(OUT)" DFLAGS="$(DFLAGS)"

# The modules are compiled in groups, at the same time: Silq's in five, and slq2d's
# own. A group is compiled again if its files or the command have changed, so a new
# version of slq2d needs only its own. The D compiler has to come upon Silq's
# modules in the same order in each: a module that imports them sees to that.
# (Templates that a group uses are compiled in it, and the linker drops the copies.)
build_dir = $(abspath $(dir $(OUT)))
objects = $(build_dir)/objects
silq_files = $(wildcard $(SILQ_SRC)/*.d $(SILQ_SRC)/ast/*.d $(SILQ_SRC)/util/*.d $(SILQ_SRC)/library/*.slq $(SILQ_SRC)/library/__internal/* $(SILQ_SRC)/library/__internal/*/*)
silq_modules = $(patsubst $(SILQ_SRC)/%,%,$(wildcard $(SILQ_SRC)/ast/*.d $(SILQ_SRC)/util/*.d))
roots = astopt.d help.d hqir.d lsp.d options.d qsim.d
semantic = ast/semantic_.d
scopes = $(filter ast/looplowering.d ast/reverse.d ast/scope_.d ast/lastuse.d ast/checker.d,$(silq_modules))
writer = $(filter-out qsim.d,$(roots))
simulator = qsim.d $(filter ast/expression.d ast/type.d,$(silq_modules))
others = $(filter-out $(semantic) $(scopes) $(simulator),$(silq_modules))
own = "$(abspath slq2d.d)" "$(abspath hqir2d.d)" "$(abspath qasm2d.d)"
groups = semantic scopes writer simulator others own
flags = $(DFLAGS) -linkonce-templates -I. -J. -Jlibrary -J"$(build_dir)/config" -c

.PHONY: build-slq2d ALWAYS
build-slq2d: $(objects)/command
	@$(MAKE) -s --no-print-directory $(if $(findstring jobserver,$(MAKEFLAGS)),,-j$(JOBS)) $(groups:%=$(objects)/%.o) SILQ_SRC="$(SILQ_SRC)" OUT="$(OUT)" DFLAGS="$(DFLAGS)" LOWMEM="$(LOWMEM)"
	cd "$(SILQ_SRC)" && $(ldmd_cmd) $(DFLAGS) $(groups:%="$(objects)/%.o") -of="$(abspath $(OUT))"
$(objects)/command: ALWAYS
	@test -f "$(SILQ_SRC)/ast/semantic_.d" || { printf 'No Silq frontend at $(SILQ_SRC): run `git submodule update --init --recursive`, or set SILQ_SRC=/path/to/silq.\n'; exit 2; }
	@mkdir -p "$(objects)" "$(build_dir)/config"
	@printf '%s\n%s\n' "$(abspath $(SILQ_SRC))/library" "$(ldmd_cmd)" > "$(build_dir)/config/slq2d_config.txt"
	@printf '%s\n' '$(abspath $(SILQ_SRC)): $(ldmd_cmd) $(flags)' | cmp -s - "$@" || printf '%s\n' '$(abspath $(SILQ_SRC)): $(ldmd_cmd) $(flags)' > "$@"
define group
$(objects)/$(1).o: $(objects)/command $(silq_files) $(2)
	@printf 'module slq2d_first_$(1);%s\n' "$(patsubst %.d, import %;,$(roots))" > "$(objects)/first_$(1).d"
	@echo "compiling: $(1)"
	@cd "$(SILQ_SRC)" && $(ldmd_cmd) $(LOWMEM) $(flags) "$(objects)/first_$(1).d" $($(1)) -of="$(objects)/$(1).o"
endef
$(foreach g,$(groups),$(eval $(call group,$(g),$(if $(filter own,$(g)),slq2d.d hqir2d.d qasm2d.d))))

# Differential tests against the Silq interpreter; they skip if a tool is missing.
test: $(OUT) interpreter
	SILQ="$(SILQ)" SLQ2D="$(abspath $(OUT))" $(PYTHON) -m unittest discover -s tests -p 'test_*.py' -v

clean:
	rm -rf build tests/__pycache__
