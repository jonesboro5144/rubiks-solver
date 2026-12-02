# rubiks-solver

A from-scratch two-phase Rubik's Cube solver for the make.fun
`rubiks-cube-solver-01-run-20261129` bounty, written in plain JavaScript in
`main.ts` (Node 22 runs it as-is via type stripping).

## How it works

- Cubie model with the standard Kociemba move definitions; coordinates are
  corner twist (2187), edge flip (2048), slice (495), corner permutation
  (40320) and edge permutation (40320 x 24).
- All move tables and pruning tables are built at runtime from those
  definitions — the repository ships no lookup tables and no copied solver
  code. Phase 1 uses the combined slice x twist and slice x flip pruning
  tables; phase 2 uses corner-permutation and combined edge-permutation
  pruning tables.
- Search: iterative deepening on phase-1 depth, phase-2 IDA* at every
  subgroup state, keeping the shortest total. Each cube is solved on all
  three whole-cube axes and the shortest of the three is kept.
- Deterministic: the search budgets work by counted nodes, never by the
  wall clock, so two runs write identical bytes.

## Local check

```
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Licence

MIT — see LICENSE.
