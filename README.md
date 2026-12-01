# Rubik's Cube Solver — make.fun rubiks-cube-solver-01-run-20261129

[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/edanteuu/rubiks-cube-solver-01-run-20261129/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/edanteuu/rubiks-cube-solver-01-run-20261129/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

A deterministic two-pass Rubik's Cube solver (Node, no dependencies). Pass A takes a verified
incumbent from Kociemba's two-phase algorithm over six views (three axis relabellings x
direct/inverse cube). Pass B runs a resumable improvement search per view under a fixed node
pool: ascending phase-1 depth with an exact distance-to-G1 ball (depth 7), a corner-permutation
bound, and two extra exact phase-2 tables for a tight phase-2 lower bound. Cube budgets follow
the points at stake, with per-cube floors so cheap improvements are not starved. Every candidate
solution is verified by replay before it replaces the incumbent; node budgets (never the clock)
make runs byte-identical.

Run: `node main.ts` with `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` set (defaults `/input`, `/output`).
