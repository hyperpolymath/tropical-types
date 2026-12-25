-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.CycleCut

/-!
  # Stabilisation of the truncated Kleene star when the unit absorbs

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  Main results, for `A : Mat n R` over any resource algebra with
  `UnitAbsorbs R` (`one ⊞ c = one` for all `c`):

  * `matPowSum_stabilises`: `matPowSum A (n + 1) = matPowSum A n`;
  * `matStar_fixpoint_of_unitAbsorbs`: `matStar A = I ⊞ A ⊠ matStar A`.

  This is the standard theorem that in a semiring whose unit is the top of the
  `⊞`-order (a "bounded", "simple" or "0-closed" semiring/dioid) the Kleene
  star of an `n × n` matrix exists and equals `I ⊞ A ⊞ … ⊞ A^(n-1)`, because
  only elementary walks matter.  It is the algebraic fact behind
  Bellman–Ford and Floyd–Warshall for shortest paths with non-negative
  weights (Carré 1971; Gondran–Minoux; Mohri 2002).  Nothing here is new
  mathematics, and no algorithm (Floyd–Warshall elimination order,
  complexity) is formalised: only the existence and closed form of the star.

  `UnitAbsorbs` implies idempotence of `⊞` (`unitAbsorbs_idem`), so no
  separate idempotence hypothesis is needed.  It is NOT `Closure.Absorb`,
  under which the statement is false (`Resource.TwinBridge.maxplus_absorb`).

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u

variable {R : Type u} [Resource.ResourceAlgebra R]

/-- If the unit absorbs, `⊞` is idempotent. -/
theorem unitAbsorbs_idem (hab : UnitAbsorbs R) (a : R) : a ⊞ a = a := by
  have h := Resource.ResourceSemiring.left_distrib a
    (Resource.ResourceSemiring.one : R) (Resource.ResourceSemiring.one : R)
  rw [hab, Resource.ResourceSemiring.mul_one] at h
  exact h.symm

/-- The end vertex of a concatenated walk. -/
theorem endVertex_append {n : Nat} (i : Fin n) (a b : List (Fin n)) :
    endVertex i (a ++ b) = endVertex (endVertex i a) b := by
  induction a generalizing i with
  | nil => rfl
  | cons k ks ih => exact ih k

/-- Cycle-cutting for endpoint-constrained weights. -/
theorem walkWeight_cycle_cut (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R)
    (i j : Fin n) (w₁ c w₂ : List (Fin n))
    (hc : endVertex (endVertex i w₁) c = endVertex i w₁) :
    walkWeight A i (w₁ ++ w₂) j ⊞ walkWeight A i (w₁ ++ (c ++ w₂)) j
      = walkWeight A i (w₁ ++ w₂) j := by
  have he : endVertex i (w₁ ++ (c ++ w₂)) = endVertex i (w₁ ++ w₂) := by
    rw [endVertex_append i w₁ (c ++ w₂), endVertex_append (endVertex i w₁) c w₂, hc,
        endVertex_append i w₁ w₂]
  rw [walkWeight_eq_openWeight A i (w₁ ++ w₂) j,
      walkWeight_eq_openWeight A i (w₁ ++ (c ++ w₂)) j, he,
      ← Resource.ResourceSemiring.right_distrib, cycle_cut hab A i w₁ c w₂ hc]

/-- Every vertex sequence of length `p` is listed in `allSeqs n p`. -/
theorem mem_allSeqs {n : Nat} : ∀ (p : Nat) (w : List (Fin n)),
    w.length = p → w ∈ allSeqs n p := by
  intro p
  induction p with
  | zero =>
    intro w hw
    cases w with
    | nil => exact List.mem_cons_self
    | cons _ _ => cases hw
  | succ p ih =>
    intro w hw
    cases w with
    | nil => cases hw
    | cons k ks =>
      exact List.mem_flatMap.mpr ⟨k, mem_allFins n k,
        List.mem_map.mpr ⟨ks, ih ks (Nat.succ.inj hw), rfl⟩⟩

/-- With idempotent `⊞`, a partial sum absorbs each power it contains. -/
theorem matPowSum_absorbs_matPow (idem : ∀ a : R, a ⊞ a = a) {n : Nat} (A : Mat n R) :
    ∀ (q p : Nat), p < q → ∀ i j : Fin n,
      matPowSum A q i j ⊞ matPow A p i j = matPowSum A q i j := by
  intro q
  induction q with
  | zero => intro p hp; exact absurd hp (Nat.not_lt_zero p)
  | succ q ih =>
    intro p hp i j
    show (matPow A q i j ⊞ matPowSum A q i j) ⊞ matPow A p i j
       = matPow A q i j ⊞ matPowSum A q i j
    by_cases hpq : p = q
    · rw [hpq, Resource.ResourceSemiring.add_assoc,
          Resource.ResourceSemiring.add_comm (matPowSum A q i j) (matPow A q i j),
          ← Resource.ResourceSemiring.add_assoc, idem (matPow A q i j)]
    · rw [Resource.ResourceSemiring.add_assoc, ih p (by omega) i j]

/-- If `s` absorbs every term of a list, it absorbs the list's sum. -/
theorem absorb_lsum (s : R) (l : List R) (h : ∀ x, x ∈ l → s ⊞ x = s) :
    s ⊞ lsum l = s := by
  induction l with
  | nil => exact Resource.ResourceSemiring.add_zero s
  | cons x xs ih =>
    show s ⊞ (x ⊞ lsum xs) = s
    rw [← Resource.ResourceSemiring.add_assoc, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Every walk is absorbed by the truncated star.**  Under `UnitAbsorbs`,
    the weight of any walk from `i` to `j`, of any length, is absorbed by
    `matPowSum A n i j`.  Strong induction on the length: a walk shorter than
    `n` is a term of the sum; a longer one repeats a vertex (pigeonhole) and is
    absorbed by the walk with that cycle cut out. -/
theorem matPowSum_absorbs_walk (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R)
    (i j : Fin n) : ∀ (m : Nat) (w : List (Fin n)), w.length = m →
      matPowSum A n i j ⊞ walkWeight A i w j = matPowSum A n i j := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro w hw
    by_cases hlt : w.length < n
    · have hmem : walkWeight A i w j
          ∈ (allSeqs n w.length).map (fun v => walkWeight A i v j) :=
        List.mem_map.mpr ⟨w, mem_allSeqs w.length w rfl, rfl⟩
      have h1 : matPow A w.length i j ⊞ walkWeight A i w j = matPow A w.length i j := by
        rw [matPow_eq_walkSum]
        exact lsum_add_of_mem (unitAbsorbs_idem hab) _ _ hmem
      have h2 := matPowSum_absorbs_matPow (unitAbsorbs_idem hab) A n w.length hlt i j
      calc matPowSum A n i j ⊞ walkWeight A i w j
          = (matPowSum A n i j ⊞ matPow A w.length i j) ⊞ walkWeight A i w j := by
            rw [h2]
        _ = matPowSum A n i j ⊞ (matPow A w.length i j ⊞ walkWeight A i w j) :=
            Resource.ResourceSemiring.add_assoc _ _ _
        _ = matPowSum A n i j ⊞ matPow A w.length i j := by rw [h1]
        _ = matPowSum A n i j := h2
    · have hnd : ¬ (i :: w).Nodup :=
        not_nodup_of_length_gt (i :: w) (by show n < w.length + 1; omega)
      obtain ⟨w₁, c, w₂, rfl, hc0, hc⟩ := exists_cycle_of_not_nodup i w hnd
      have hcl : 0 < c.length := by
        cases c with
        | nil => exact absurd rfl hc0
        | cons _ _ => exact Nat.succ_pos _
      have hlen : (w₁ ++ w₂).length < m := by
        have := hw
        simp only [List.length_append] at this ⊢
        omega
      have ih' := ih (w₁ ++ w₂).length hlen (w₁ ++ w₂) rfl
      have hcut := walkWeight_cycle_cut hab A i j w₁ c w₂ hc
      calc matPowSum A n i j ⊞ walkWeight A i (w₁ ++ (c ++ w₂)) j
          = (matPowSum A n i j ⊞ walkWeight A i (w₁ ++ w₂) j)
              ⊞ walkWeight A i (w₁ ++ (c ++ w₂)) j := by rw [ih']
        _ = matPowSum A n i j ⊞ (walkWeight A i (w₁ ++ w₂) j
              ⊞ walkWeight A i (w₁ ++ (c ++ w₂)) j) :=
            Resource.ResourceSemiring.add_assoc _ _ _
        _ = matPowSum A n i j ⊞ walkWeight A i (w₁ ++ w₂) j := by rw [hcut]
        _ = matPowSum A n i j := ih'

/-- **Stabilisation.**  If the unit absorbs, the partial sums of an `n × n`
    matrix stop growing at `n`. -/
theorem matPowSum_stabilises (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) :
    matPowSum A (n + 1) = matPowSum A n := by
  funext i j
  show matPow A n i j ⊞ matPowSum A n i j = matPowSum A n i j
  rw [Resource.ResourceSemiring.add_comm (matPow A n i j) (matPowSum A n i j),
      matPow_eq_walkSum]
  apply absorb_lsum
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact matPowSum_absorbs_walk hab A i j w.length w rfl

/-- **`matStar` is a fixed point of the Bellman operator** when the unit
    absorbs: `A* = I ⊞ A ⊠ A*`, with no further hypothesis. -/
theorem matStar_fixpoint_of_unitAbsorbs (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) :
    matStar A = matAdd matId (matMul A (matStar A)) :=
  matStar_fixpoint A (matPowSum_stabilises hab A)

/-- The partial sums are constant from `n` on. -/
theorem matPowSum_eq_matStar (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) (k : Nat) :
    matPowSum A (n + k) = matStar A :=
  matPowSum_stable A n (matPowSum_stabilises hab A) k

end Resource.Closure

namespace Resource.Closure.Witness

open scoped Resource.ResourceSemiring Resource.ResourceAlgebra
open Resource.Closure

section MinPlus
open Resource.Instances.MinPlus

/-- The unit absorbs at min-plus: `min 0 c = 0` (costs are non-negative). -/
theorem minplus_unitAbsorbs : UnitAbsorbs MinPlus := by
  intro c
  show MinPlus.add (.val 0) c = .val 0
  cases c with
  | top => rfl
  | val k => exact congrArg MinPlus.val (Nat.zero_min k)

/-- All-pairs least cost: the star of any min-plus matrix is a fixed point. -/
theorem minplus_star_fixpoint {n : Nat} (A : Mat n MinPlus) :
    matStar A = matAdd matId (matMul A (matStar A)) :=
  matStar_fixpoint_of_unitAbsorbs minplus_unitAbsorbs A

end MinPlus

section MinMax
open Resource.Instances.MinMax

/-- The unit absorbs at min-max. -/
theorem minmax_unitAbsorbs : UnitAbsorbs MinMax := by
  intro c
  show MinMax.add (.val 0) c = .val 0
  cases c with
  | top => rfl
  | val k => exact congrArg MinMax.val (Nat.zero_min k)

/-- All-pairs bottleneck: the star of any min-max matrix is a fixed point. -/
theorem minmax_star_fixpoint {n : Nat} (A : Mat n MinMax) :
    matStar A = matAdd matId (matMul A (matStar A)) :=
  matStar_fixpoint_of_unitAbsorbs minmax_unitAbsorbs A

end MinMax

end Resource.Closure.Witness
