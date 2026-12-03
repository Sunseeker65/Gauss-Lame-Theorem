name: Lemniscatic Lean formal verification
on: [push, pull_request, workflow_dispatch]
permissions:
  contents: read
jobs:
  lean:
    runs-on: ubuntu-latest
    timeout-minutes: 30
    steps:
      - uses: actions/checkout@v4
      - name: Initialize Lake manifest
        run: |
          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
          export PATH="$HOME/.elan/bin:$PATH"
          lake update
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
          export FHT_LOG="lemniscatic-verification-${GITHUB_SHA:0:7}.log"
          printf 'Commit: %s\nExpected theorem reports: 225\n' "$GITHUB_SHA" > "$FHT_LOG"
          lake env lean Lemniscatic.lean 2>&1 | tee -a "$FHT_LOG"
          python3 - <<'PY'
          import os, re
          from pathlib import Path
          log = Path(os.environ['FHT_LOG']).read_text()
          expected = set(re.findall(r'^#print axioms (LemScalar\.\w+)$', Path('Lemniscatic.lean').read_text(), re.M))
          declarations = {'LemScalar.' + n for n in re.findall(r'^theorem\s+(\w+)', Path('Lemniscatic.lean').read_text(), re.M)}
          assert expected == declarations, (declarations - expected, expected - declarations)
          allowed = {'propext', 'Classical.choice', 'Quot.sound'}
          checked = set()
          for name, deps in re.findall(r"'(LemScalar\.\w+)' depends on axioms:\s*\[([^\]]*)\]", log):
              actual = {s.strip() for s in deps.split(',') if s.strip()}
              assert actual <= allowed, (name, actual - allowed)
              checked.add(name)
          checked.update(re.findall(r"'(LemScalar\.\w+)' does not depend on any axioms", log))
          assert len(expected) == 225 and checked == expected, (len(expected), len(checked), expected - checked, checked - expected)
          with Path(os.environ['FHT_LOG']).open('a') as out:
              out.write('\nAll 225 theorem dependency reports accepted.\n')
          print('All 225 theorem dependency reports accepted.')
          PY
      - name: Archive Lean log
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: lemniscatic-verification-${{ github.sha }}
          path: lemniscatic-verification-*.log
          if-no-files-found: ignore
