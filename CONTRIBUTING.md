# Contributing to erdos21-573-palomar

Thank you for your interest in contributing to `erdos21-573-palomar`, a Lean 4
formalization and Palomar verification package for Erdos Problems #21 and #573.

## Guidelines

1. **Lean 4 kernel verification**: Do not introduce `sorry`, `admit`, custom
   `axiom`, or `native_decide` in proof modules (`Challenge.lean`, `Solution.lean`,
   `Erdos21And573/`). Preserve `comparator.json` and `formalization.yaml` parity.
2. **Local verification before PR**: Run local test suites under `python3 -O -W error`
   and verify Lean builds with `lake build` before marking a PR ready for review.
3. **Small, focused draft PRs**: Keep each pull request scoped to a single
   improvement or fix and open it as a draft first.
4. **Licensing**: All contributions are licensed under the repository `LICENSE`.
