-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.Closure

/-!
  # Matrix algebra over a resource semiring, and the Bellman recurrence

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  `Resource.Closure` defines `matMul`, `matPow`, `matPowSum` and `matStar` and
  proves their `⊑`-monotonicity, but none of the *equational* matrix laws.
  This module proves, for an arbitrary resource algebra (no idempotence, no
  commutativity of `⊠`, no finiteness of the carrier):

  * `lsum_map_add`, `lsum_mul_left`, `lsum_mul_right`, `lsum_swap` — the
    finite-sum calculus (additivity, both distributivities, Fubini);
  * `matMul_assoc` — matrix multiplication is associative;
  * `matMul_add_left`, `matMul_add_right`, `matMul_zero`, `zero_matMul` —
    distributivity and annihilation;
  * `matPowSum_succ` — **the Bellman recurrence**
    `S_{p+1} = I ⊞ A ⊠ S_p` for the partial sums `S_p = I ⊞ A ⊞ … ⊞ A^{p-1}`:
    the truncated star is exactly the `p`-th Bellman–Ford iterate of
    `X ↦ I ⊞ A ⊠ X` started from `0`.

  All of this is textbook semiring matrix theory (Gondran–Minoux, *Graphs,
  Dioids and Semirings*, 2008; Carré 1971); it is new only as a
  dependency-free Lean 4 development against this interface.

  The identity laws `matId ⊠ A = A = A ⊠ matId` are in `Resource.MatIdentity`.
  Stabilisation of the partial sums, `S_{n+1} = S_n`, is proved in
  `Resource.Stabilise` when the unit absorbs (`one ⊞ c = one`; `Closure.Absorb` is
  not enough, see `Resource.TwinBridge.maxplus_absorb`).
  `Resource.TwinBridge.maxplus_star_not_fixpoint` shows stabilisation is
  false without such a hypothesis.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u v w

variable {R : Type u} [Resource.ResourceAlgebra R]

private theorem add4 (a b c d : R) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [Resource.ResourceSemiring.add_assoc a b (c ⊞ d),
      ← Resource.ResourceSemiring.add_assoc b c d,
      Resource.ResourceSemiring.add_comm b c,
      Resource.ResourceSemiring.add_assoc c b d,
      ← Resource.ResourceSemiring.add_assoc a c (b ⊞ d)]

/-- A sum of zeros is zero. -/
theorem lsum_map_zero {β : Type v} (l : List β) :
    lsum (l.map (fun _ => (Resource.ResourceSemiring.zero : R)))
      = Resource.ResourceSemiring.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, lsum_cons]
    rw [ih, Resource.ResourceSemiring.zero_add]

/-- Sums are additive. -/
theorem lsum_map_add {β : Type v} (l : List β) (f g : β → R) :
    lsum (l.map (fun x => f x ⊞ g x)) = lsum (l.map f) ⊞ lsum (l.map g) := by
  induction l with
  | nil =>
    simp only [List.map_nil, lsum_nil]
    rw [Resource.ResourceSemiring.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, lsum_cons]
    rw [ih, add4]

/-- Left multiplication distributes over a sum. -/
theorem lsum_mul_left {β : Type v} (c : R) (l : List β) (f : β → R) :
    c ⊠ lsum (l.map f) = lsum (l.map (fun x => c ⊠ f x)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, lsum_nil]
    rw [Resource.ResourceSemiring.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, lsum_cons]
    rw [Resource.ResourceSemiring.left_distrib, ih]

/-- Right multiplication distributes over a sum. -/
theorem lsum_mul_right {β : Type v} (l : List β) (f : β → R) (c : R) :
    lsum (l.map f) ⊠ c = lsum (l.map (fun x => f x ⊠ c)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, lsum_nil]
    rw [Resource.ResourceSemiring.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, lsum_cons]
    rw [Resource.ResourceSemiring.right_distrib, ih]

/-- **Fubini for finite sums**: the order of two iterated sums can be exchanged. -/
theorem lsum_swap {α : Type v} {β : Type w} (l₁ : List α) (l₂ : List β)
    (f : α → β → R) :
    lsum (l₁.map (fun a => lsum (l₂.map (fun b => f a b))))
      = lsum (l₂.map (fun b => lsum (l₁.map (fun a => f a b)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, lsum_nil]
    exact (lsum_map_zero l₂).symm
  | cons x xs ih =>
    simp only [List.map_cons, lsum_cons]
    rw [ih]
    exact (lsum_map_add l₂ (fun b => f x b)
      (fun b => lsum (xs.map (fun a => f a b)))).symm

/-- **Matrix multiplication is associative** over any resource semiring. -/
theorem matMul_assoc {n : Nat} (A B C : Mat n R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  show lsum ((allFins n).map
        (fun k => lsum ((allFins n).map (fun l => A i l ⊠ B l k)) ⊠ C k j))
     = lsum ((allFins n).map
        (fun l => A i l ⊠ lsum ((allFins n).map (fun k => B l k ⊠ C k j))))
  have h1 : (fun k => lsum ((allFins n).map (fun l => A i l ⊠ B l k)) ⊠ C k j)
      = (fun k => lsum ((allFins n).map (fun l => A i l ⊠ (B l k ⊠ C k j)))) := by
    funext k
    rw [lsum_mul_right]
    simp only [Resource.ResourceSemiring.mul_assoc]
  have h2 : (fun l => A i l ⊠ lsum ((allFins n).map (fun k => B l k ⊠ C k j)))
      = (fun l => lsum ((allFins n).map (fun k => A i l ⊠ (B l k ⊠ C k j)))) := by
    funext l
    rw [lsum_mul_left]
  rw [h1, h2]
  exact lsum_swap (allFins n) (allFins n) (fun k l => A i l ⊠ (B l k ⊠ C k j))

/-- Matrix multiplication distributes over matrix addition on the left. -/
theorem matMul_add_left {n : Nat} (A B C : Mat n R) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  show lsum ((allFins n).map (fun k => A i k ⊠ (B k j ⊞ C k j)))
     = lsum ((allFins n).map (fun k => A i k ⊠ B k j))
       ⊞ lsum ((allFins n).map (fun k => A i k ⊠ C k j))
  simp only [Resource.ResourceSemiring.left_distrib]
  exact lsum_map_add _ _ _

/-- Matrix multiplication distributes over matrix addition on the right. -/
theorem matMul_add_right {n : Nat} (A B C : Mat n R) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  show lsum ((allFins n).map (fun k => (A i k ⊞ B i k) ⊠ C k j))
     = lsum ((allFins n).map (fun k => A i k ⊠ C k j))
       ⊞ lsum ((allFins n).map (fun k => B i k ⊠ C k j))
  simp only [Resource.ResourceSemiring.right_distrib]
  exact lsum_map_add _ _ _

/-- The zero matrix annihilates on the right. -/
theorem matMul_zero {n : Nat} (A : Mat n R) : matMul A matZero = matZero := by
  funext i j
  show lsum ((allFins n).map (fun k => A i k ⊠ (Resource.ResourceSemiring.zero : R)))
     = Resource.ResourceSemiring.zero
  simp only [Resource.ResourceSemiring.mul_zero]
  exact lsum_map_zero _

/-- The zero matrix annihilates on the left. -/
theorem zero_matMul {n : Nat} (A : Mat n R) : matMul matZero A = matZero := by
  funext i j
  show lsum ((allFins n).map (fun k => (Resource.ResourceSemiring.zero : R) ⊠ A k j))
     = Resource.ResourceSemiring.zero
  simp only [Resource.ResourceSemiring.zero_mul]
  exact lsum_map_zero _

/-- **The Bellman recurrence.**  The partial sums `S_p = I ⊞ A ⊞ … ⊞ A^{p-1}`
    satisfy `S_{p+1} = I ⊞ A ⊠ S_p`: the truncated Kleene star is the `p`-th
    iterate of the Bellman operator `X ↦ I ⊞ A ⊠ X` from `X₀ = 0`.  Holds in
    every resource semiring. -/
theorem matPowSum_succ {n : Nat} (A : Mat n R) (p : Nat) :
    matPowSum A (p + 1) = matAdd matId (matMul A (matPowSum A p)) := by
  induction p with
  | zero =>
    show matAdd matId matZero = matAdd matId (matMul A matZero)
    rw [matMul_zero]
  | succ p ih =>
    calc matPowSum A (p + 1 + 1)
        = matAdd (matPow A (p + 1)) (matPowSum A (p + 1)) := rfl
      _ = matAdd (matPow A (p + 1)) (matAdd matId (matMul A (matPowSum A p))) := by
          rw [ih]
      _ = matAdd matId (matAdd (matMul A (matPow A p)) (matMul A (matPowSum A p))) := by
          rw [← matAdd_assoc, matAdd_comm (matPow A (p + 1)) matId, matAdd_assoc]
          rfl
      _ = matAdd matId (matMul A (matAdd (matPow A p) (matPowSum A p))) := by
          rw [matMul_add_left]
      _ = matAdd matId (matMul A (matPowSum A (p + 1))) := rfl

end Resource.Closure
