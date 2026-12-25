-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.MatIdentity

/-!
  # Conditional stabilisation of the truncated Kleene star

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  For every resource algebra: **if** the partial sums repeat once,
  `matPowSum A (p+1) = matPowSum A p`, then they are constant from `p` on and
  `S = matPowSum A p` is a fixed point of the Bellman operator,
  `S = I ⊞ A ⊠ S`.  Consequently, if they repeat at `p = n`, `matStar A` is
  that fixed point.  Textbook (Kleene iteration reaching a fixed point).

  NOT proved: that the hypothesis holds at `p = n` under `Absorb`
  (`one ⊞ a = one`).  What is missing is the walks argument: `matPow A n i j`
  is a sum of weights of length-`n` walks, each such walk on `n` nodes repeats
  a node (pigeonhole), and under `Absorb` removing the cycle gives a shorter
  walk that absorbs it.  Neither the walks characterisation of `matPow` nor
  the pigeonhole step is formalised here.  Note also that the equation needs
  antisymmetry of `⊑` (or idempotent `⊞` with the canonical order); with a
  mere preorder only `⊑` both ways can be expected.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u

variable {R : Type u} [Resource.ResourceAlgebra R]

/-- One repeated step propagates: if `S_{p+1} = S_p` then `S_{p+2} = S_{p+1}`. -/
theorem matPowSum_stable_step {n : Nat} (A : Mat n R) (p : Nat)
    (h : matPowSum A (p + 1) = matPowSum A p) :
    matPowSum A (p + 1 + 1) = matPowSum A (p + 1) := by
  rw [matPowSum_succ A (p + 1), h, ← matPowSum_succ A p]
  exact h

/-- **Stabilisation from one repeated step**: if `S_{p+1} = S_p` then
    `S_{p+k} = S_p` for all `k`. -/
theorem matPowSum_stable {n : Nat} (A : Mat n R) (p : Nat)
    (h : matPowSum A (p + 1) = matPowSum A p) (k : Nat) :
    matPowSum A (p + k) = matPowSum A p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have e : p + (k + 1) = (p + 1) + k := by omega
    rw [e, ih (p + 1) (matPowSum_stable_step A p h), h]

/-- If the partial sums repeat at `p`, then `S_p` is a fixed point of the
    Bellman operator `X ↦ I ⊞ A ⊠ X`. -/
theorem matPowSum_fixpoint {n : Nat} (A : Mat n R) (p : Nat)
    (h : matPowSum A (p + 1) = matPowSum A p) :
    matPowSum A p = matAdd matId (matMul A (matPowSum A p)) := by
  rw [← matPowSum_succ A p, h]

/-- **`matStar` is a fixed point, given stabilisation at `n`.** -/
theorem matStar_fixpoint {n : Nat} (A : Mat n R)
    (h : matPowSum A (n + 1) = matPowSum A n) :
    matStar A = matAdd matId (matMul A (matStar A)) :=
  matPowSum_fixpoint A n h

end Resource.Closure
