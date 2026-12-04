name: Lemniscatic Lean formal verification
on: [push, pull_request, workflow_dispatch]
permissions:
  contents: read
jobs:
  lean:
    runs-on: ubuntu-latest
    timeout-minutes: 60
    steps:
      - uses: actions/checkout@v4
      - name: Resolve exact upstream Lean toolchain
        shell: bash
        run: |
          set -euo pipefail
          REV=v4.36.0
          curl --fail --silent --show-error --location --retry 3 "https://raw.githubusercontent.com/leanprover-community/mathlib4/$REV/lean-toolchain" -o lean-toolchain.upstream
          grep -Eq '^leanprover/lean4:[^[:space:]]+$' lean-toolchain.upstream
          test "$(cat lean-toolchain.upstream)" = "leanprover/lean4:v4.36.0"
          mv lean-toolchain.upstream lean-toolchain
          printf 'Mathlib revision: %s\nLean toolchain: ' "$REV"
          cat lean-toolchain
      - name: Initialize Lake manifest
        run: |
          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
          export PATH="$HOME/.elan/bin:$PATH"
          lake update
          lean --version
      - uses: leanprover/lean-action@v1
        with:
          auto-config: false
          build: true
          build-args: '--wfail'
          use-mathlib-cache: true
      - name: Check theorem dependencies
        shell: bash
        run: |
          set -o pipefail
          export EXPECTED_THEOREMS=405
          export FHT_LOG="lemniscatic-verification-${GITHUB_SHA:0:7}.log"
          printf 'Commit: %s\nExpected theorem reports: %s\n' "$GITHUB_SHA" "$EXPECTED_THEOREMS" > "$FHT_LOG"
          lake env lean Lemniscatic.lean 2>&1 | tee -a "$FHT_LOG"
          python3 - <<'PY'
          import os, re
          from pathlib import Path
          log = Path(os.environ['FHT_LOG']).read_text()
          expected = set(re.findall(r'^#print axioms (LemScalar\.\w+)$', Path('Lemniscatic.lean').read_text(), re.M))
          declarations = {'LemScalar.' + n for n in re.findall(r'^theorem\s+(\w+)', Path('Lemniscatic.lean').read_text(), re.M)}
          assert expected == declarations, (declarations - expected, expected - declarations)
          allowed = {'propext', 'Classical.choice', 'Quot.sound'}
          target = int(os.environ['EXPECTED_THEOREMS'])
          checked = set()
          reports = []
          for name, deps in re.findall(r"'(LemScalar\.\w+)' depends on axioms:\s*\[([^\]]*)\]", log):
              actual = {s.strip() for s in deps.split(',') if s.strip()}
              assert actual <= allowed, (name, actual - allowed)
              checked.add(name)
              reports.append(name)
          no_axioms = re.findall(r"'(LemScalar\.\w+)' does not depend on any axioms", log)
          checked.update(no_axioms)
          reports.extend(no_axioms)
          assert len(expected) == target, f"Configured count {target}, source count {len(expected)}"
          assert checked == expected, (expected - checked, checked - expected)
          assert len(reports) == target, f"Expected {target} reports, got {len(reports)}"
          with Path(os.environ['FHT_LOG']).open('a') as out:
              out.write(f'\nAll {target} theorem dependency reports accepted.\n')
          print(f'All {target} theorem dependency reports accepted.')
          PY
      - name: Archive Lean log
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: lemniscatic-verification-${{ github.sha }}
          path: lemniscatic-verification-*.log
          if-no-files-found: ignore
