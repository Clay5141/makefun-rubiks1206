# Rubik's Cube solver — Kociemba two-phase, from scratch

Solves each scrambled 3x3x3 cube in the half-turn metric. One run answers all
10 instances of a set (`/input/<id>/cube.txt` → `/output/<id>/solution.txt`).

## Method

Herbert Kociemba's two-phase algorithm, implemented from scratch in plain
JavaScript (Node 22, standard library only, no dependencies):

- **Phase 1** drives the cube into the subgroup G1 = ⟨U, D, R2, F2, L2, B2⟩
  (corners and edges oriented, E-slice edges in their slice) with an
  iterative-deepening search over corner twist (2187), edge flip (2048) and
  the E-slice combination (495), bounded below by combined pruning tables
  (slice × twist, slice × flip) built once at startup.
- **Phase 2** finishes inside G1 over the full corner permutation (40320),
  the permutation of the eight U/D edges (40320) and the E-slice permutation
  (24), bounded by two combined pruning tables (slice × edge, corner ×
  slice).

## Determinism and budget

The search is driven by a fixed node budget, never the wall clock, so two
executions write byte-identical outputs. Per cube, one search finds a
solution of at most 21 moves and keeps hunting for 19 within the same budget
(19-move solutions almost never improve to 18, so the budget is spent where
it pays); longer caps exist only as defensive fallbacks. All 10 cubes are
answered well inside the 60-second wall.

## Practice set

- Score **658,050** (baseline two-phase 1.0.0: 564,967)
- Mean solution length **19.9** moves (par 14–16)
- Total wall **~6 s** on this machine (table build ~0.7 s + search)

## Files

- `main.ts` — the solver (entrypoint, run as `node main.ts`)
- `README.md` — this file
- `LICENSE` — MIT

## License

MIT — see `LICENSE`.
