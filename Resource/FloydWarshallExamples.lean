-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.FloydWarshall

/-!
  # Floyd–Warshall: evaluated examples

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  Small graphs at min-plus (least cost) and min-max (bottleneck), each with
  the expected all-pairs matrix worked out by hand in the comment.  Every
  example is checked twice: by `#guard` (the compiled function is run, which
  shows `floydWarshall` is executable) and by a `decide` theorem (kernel
  evaluation, no extra axiom).  `g4` and `b3` contain unreachable vertices.

  The examples are sanity checks, not evidence for the general theorem; that
  is `Resource.Closure.floydWarshall_eq_matStar`.
-/

namespace Resource.Closure.Examples

open Resource.Closure
open Resource.Closure.Witness (minplus_unitAbsorbs minmax_unitAbsorbs)

/-- A matrix as a list of rows, for evaluation and comparison. -/
def toRows {R : Type} {n : Nat} (D : Mat n R) : List (List R) :=
  (allFins n).map (fun i => (allFins n).map (fun j => D i j))

section MinPlus
open Resource.Instances.MinPlus

/-- Least-cost graph on 4 vertices; vertex 3 is isolated.

    ```
    0 →(1) 1,   1 →(2) 2,   0 →(5) 2,   2 →(1) 0
    ```
    Expected least costs (`top` = unreachable):
    * from 0: 0, 1, 3 (via 1, beating the direct 5), top
    * from 1: 3 (1→2→0), 0, 2, top
    * from 2: 1, 2 (2→0→1), 0, top
    * from 3: top, top, top, 0 -/
def g4 : Mat 4 MinPlus := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ => .val 1
  | ⟨1, _⟩, ⟨2, _⟩ => .val 2
  | ⟨0, _⟩, ⟨2, _⟩ => .val 5
  | ⟨2, _⟩, ⟨0, _⟩ => .val 1
  | _,      _      => .top

def g4Expected : List (List MinPlus) :=
  [[.val 0, .val 1, .val 3, .top],
   [.val 3, .val 0, .val 2, .top],
   [.val 1, .val 2, .val 0, .top],
   [.top,   .top,   .top,   .val 0]]

#guard toRows (floydWarshall g4) == g4Expected
#guard toRows (matStar g4) == g4Expected

theorem floydWarshall_g4 : toRows (floydWarshall g4) = g4Expected := by decide

/-- The general theorem, instantiated: no evaluation involved. -/
theorem floydWarshall_g4_eq_star : floydWarshall g4 = matStar g4 :=
  floydWarshall_eq_matStar minplus_unitAbsorbs g4

/-- A fully disconnected graph: no edges at all.  The closure is the identity:
    every vertex reaches itself at cost 0 and nothing else. -/
def empty3 : Mat 3 MinPlus := fun _ _ => .top

def empty3Expected : List (List MinPlus) :=
  [[.val 0, .top,   .top],
   [.top,   .val 0, .top],
   [.top,   .top,   .val 0]]

#guard toRows (floydWarshall empty3) == empty3Expected

theorem floydWarshall_empty3 : toRows (floydWarshall empty3) = empty3Expected := by decide

end MinPlus

section MinMax
open Resource.Instances.MinMax

/-- Bottleneck graph on 3 vertices (cost of a path = its worst edge; the
    closure keeps the best such path).  Vertex 2 has no outgoing edge.

    ```
    0 →(5) 1,   1 →(3) 2,   0 →(9) 2
    ```
    Expected bottlenecks:
    * from 0: 0, 5, 5 (0→1→2 has worst edge 5, beating the direct 9)
    * from 1: top, 0, 3
    * from 2: top, top, 0 -/
def b3 : Mat 3 MinMax := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ => .val 5
  | ⟨1, _⟩, ⟨2, _⟩ => .val 3
  | ⟨0, _⟩, ⟨2, _⟩ => .val 9
  | _,      _      => .top

def b3Expected : List (List MinMax) :=
  [[.val 0, .val 5, .val 5],
   [.top,   .val 0, .val 3],
   [.top,   .top,   .val 0]]

#guard toRows (floydWarshall b3) == b3Expected
#guard toRows (matStar b3) == b3Expected

theorem floydWarshall_b3 : toRows (floydWarshall b3) = b3Expected := by decide

theorem floydWarshall_b3_eq_star : floydWarshall b3 = matStar b3 :=
  floydWarshall_eq_matStar minmax_unitAbsorbs b3

end MinMax

end Resource.Closure.Examples
