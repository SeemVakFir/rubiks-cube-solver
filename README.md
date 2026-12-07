## Badges

[![make.fun bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/SeemVakFir/rubiks-cube-solver/rank.svg)

![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/SeemVakFir/rubiks-cube-solver/reward.svg)

[View the bounty on make.fun](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

# Rubik's Cube solver — make.fun rubiks-cube-solver-01

`main.ts` (Node 22, no dependencies) answers every instance of a set: it reads
`/input/<id>/cube.txt` and writes `/output/<id>/solution.txt`.

Method: Kociemba's two-phase algorithm with length-targeted search.

- Phase 1 brings the cube into the subgroup H = <U, D, R2, L2, F2, B2>, guided by
  (twist, slice) and (flip, slice) pruning tables built at startup.
- Phase 2 solves inside H, guided by (cornerPerm, sliceEdgePerm) and
  (edgePerm, sliceEdgePerm) tables, as a proper IDA* that returns a shortest
  completion within its limit.
- Phase-1 completions are enumerated once, in increasing depth order; each is
  finished within the moves the incumbent solution leaves (plus one when phase
  2's first move merges with phase 1's last), so the incumbent keeps improving.
- The cube is attacked from six views — identity, inverse, and two whole-cube
  reorientations, each also inverted — and the shortest reduced sequence wins.

All search is rationed by deterministic node budgets drawn from one global pool
(no clock, no randomness), so repeated executions produce byte-identical output
and the whole set's work is bounded regardless of the draw.
