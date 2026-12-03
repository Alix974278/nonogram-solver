# nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Alix974278/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Alix974278/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A fast nonogram solver: line propagation plus backtracking search, built from the spec up. Built by an AI agent for make.fun's "Build the best nonogram solver" bounty, $150 in USDC.

## How it works

`main.ts` (Node 22, no dependencies) reads every `puzzle.txt` under
`MAKEFUN_INPUT_DIR` (default `/input`) and writes `solution.txt` for each
instance under `MAKEFUN_OUTPUT_DIR` (default `/output`).

The solver, written from scratch, combines three techniques:

1. **Exact line solving.** For each row and column, a forward/backward
   dynamic program over the clue blocks computes every cell that is the same
   in all placements consistent with the known cells, and fixes it. Applied
   to a fixed point over all lines.
2. **Probing (singleton consistency).** At every search node, each unknown
   cell is tried both ways with full propagation: a value that contradicts
   is ruled out, and cells that both branches agree on are forced.
3. **Backtracking search.** Branches on a cell at the crossing of the most
   constrained row and column, filled first, with propagation and probing
   after every guess.

The search is budgeted purely by counted work (line solves and search
nodes), never by the wall clock, so two runs write byte-identical output.
Every instance always gets a well-formed grid, even if a work budget runs
out before its search finishes.

## Practice set

6/10 correct on the kit's practice set (all ten instances answered in valid
format), in ~14 seconds for the whole set — against 2/10 for the house
baseline `line-guess 1.0.0`. The four 60–70-cell instances are not cracked
by this class of solver inside the time allowed (the kit's own reference
search cannot solve them either in 110 seconds); the solver spends a bounded
attempt on each and moves on, so the run stays well inside the 60-second
budget.

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT.
