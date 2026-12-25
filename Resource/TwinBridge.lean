-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import TropicalSessionTypes
import Resource.Instances.MinPlus
import Resource.Closure
import Resource.Instances.MaxPlus

/-!
  # The max-plus / min-plus twin bridge over `ℕ` — two refutations

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  `TropicalAdapterPath.lean` lists as open the task of making the bridge
  between the order-reversing twins an explicit semiring homomorphism.  This
  module settles what such a bridge can and cannot be for the two `ℕ`-valued
  carriers shipped here (`Tropical = ℕ ∪ {−∞}` with `max`/`+`, and
  `MinPlus = ℕ ∪ {+∞}` with `min`/`+`).

  * `maxplus_to_minplus_collapses`: any map max-plus → min-plus
    that preserves `⊞` and sends `one` to `one` sends *every* finite grade to
    `val 0`.  Multiplication is not even needed.  In the other direction
    (`minplus_to_maxplus_collapses`) each finite grade goes to `val 0` or `bot`.
  * `no_injective_twin_bridge`: hence there is no injective `⊞`-and-`one`
    preserving map in either direction, so the twins are **not** isomorphic
    as semirings over `ℕ`.

  This is a refutation of the naive reading of the "twin" slogan, not a
  weakening: the classical isomorphism `x ↦ −x` needs additive inverses
  (`ℤ` or `ℝ`), or a bounded carrier `[0, maxGrade]` with `g ↦ maxGrade − g`
  (which preserves the lattice operations but not `+`).  Both facts are
  folklore in the tropical literature (e.g. Butkovič, *Max-linear Systems*,
  2010); the statement for these exact carriers is recorded here so the
  limit is a theorem rather than a comment.  The open item itself concerns
  the *min-max* structure and `g ↦ maxGrade − g`; it is not closed here.

  * `maxplus_powSum_strict`: the truncated star `matPowSum` of the `1 × 1`
    max-plus matrix `[1]` never stabilises (entry `p` at stage `p + 1`), so the
    Kleene star of `Resource.Closure` does not exist at max-plus in the
    presence of a positive cycle.  Also classical (Gondran–Minoux; Baccelli et
    al., *Synchronization and Linearity*, 1992: the star exists iff no cycle
    has positive weight).  Max-plus satisfies `Closure.Absorb`
    (`maxplus_absorb`), so `Absorb` alone does not give a star.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.TwinBridge

open Hyperpolymath.Tropical
open Resource.Instances.MinPlus

/-- Any `⊞`-preserving map max-plus → min-plus that sends `one` to `one`
    collapses every finite grade to `val 0`. -/
theorem maxplus_to_minplus_collapses (f : Tropical → MinPlus)
    (hadd : ∀ a b, f (tAdd a b) = MinPlus.add (f a) (f b))
    (hone : f (.val 0) = .val 0) (n : Nat) : f (.val n) = .val 0 := by
  have h := hadd (.val 0) (.val n)
  have e : tAdd (.val 0) (.val n) = .val n := by simp [tAdd]
  rw [e, hone] at h
  cases hf : f (.val n) with
  | top => rw [hf] at h; simp [MinPlus.add] at h
  | val k => rw [hf] at h; simpa [MinPlus.add] using h

/-- The converse direction is weaker, and the weaker form is sharp: a
    `⊞`-preserving map min-plus → max-plus that sends `one` to `one` sends each
    finite grade to `val 0` or to `bot`.  (The map `val 0 ↦ val 0`, everything
    else `↦ bot` is a genuine semiring homomorphism, so `bot` cannot be
    excluded.) -/
theorem minplus_to_maxplus_collapses (g : MinPlus → Tropical)
    (hadd : ∀ a b, g (MinPlus.add a b) = tAdd (g a) (g b))
    (hone : g (.val 0) = .val 0) (n : Nat) :
    g (.val n) = .val 0 ∨ g (.val n) = .bot := by
  have h := hadd (.val 0) (.val n)
  have e : MinPlus.add (.val 0) (.val n) = .val 0 := by simp [MinPlus.add]
  rw [e, hone] at h
  cases hg : g (.val n) with
  | bot => exact Or.inr rfl
  | val k =>
    rw [hg] at h
    simp [tAdd] at h
    have : k = 0 := by omega
    rw [this]; exact Or.inl rfl

/-- There is no injective `⊞`-and-`one`-preserving map from max-plus to
    min-plus: the twins are not isomorphic as semirings over `ℕ`. -/
theorem no_injective_twin_bridge (f : Tropical → MinPlus)
    (hadd : ∀ a b, f (tAdd a b) = MinPlus.add (f a) (f b))
    (hone : f (.val 0) = .val 0)
    (hinj : ∀ a b, f a = f b → a = b) : False := by
  have h1 := maxplus_to_minplus_collapses f hadd hone 1
  have h := hinj (.val 1) (.val 0) (h1.trans hone.symm)
  cases h

/-- Same, in the other direction. -/
theorem no_injective_twin_bridge' (g : MinPlus → Tropical)
    (hadd : ∀ a b, g (MinPlus.add a b) = tAdd (g a) (g b))
    (hone : g (.val 0) = .val 0)
    (hinj : ∀ a b, g a = g b → a = b) : False := by
  have h1 := minplus_to_maxplus_collapses g hadd hone 1
  have h2 := minplus_to_maxplus_collapses g hadd hone 2
  cases h1 with
  | inl h1 => cases hinj _ _ (h1.trans hone.symm)
  | inr h1 =>
    cases h2 with
    | inl h2 => cases hinj _ _ (h2.trans hone.symm)
    | inr h2 => cases hinj _ _ (h1.trans h2.symm)

end Resource.TwinBridge

namespace Resource.TwinBridge

open Hyperpolymath.Tropical
open Resource.Closure

/-- The `1 × 1` max-plus matrix `[1]`: a single node with a self-loop of
    positive weight. -/
def loop1 : Mat 1 Tropical := fun _ _ => .val 1

/-- `[1]^p = [p]` at max-plus. -/
theorem matPow_loop1 (p : Nat) (i j : Fin 1) : matPow loop1 p i j = .val p := by
  induction p generalizing i j with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    show (if i = j then (Tropical.val 0) else Tropical.bot) = Tropical.val 0
    simp [hij]
  | succ p ih =>
    show tAdd (tMul (loop1 i ⟨0, Nat.succ_pos 0⟩) (matPow loop1 p ⟨0, Nat.succ_pos 0⟩ j))
        Tropical.bot = Tropical.val (p + 1)
    rw [ih]
    simp [loop1, tMul, tAdd]
    omega

/-- The truncated star of `[1]` at stage `p + 1` is `[p]`. -/
theorem matPowSum_loop1 (p : Nat) (i j : Fin 1) :
    matPowSum loop1 (p + 1) i j = .val p := by
  induction p with
  | zero =>
    show tAdd (matPow loop1 0 i j) Tropical.bot = Tropical.val 0
    rw [matPow_loop1]; rfl
  | succ p ih =>
    show tAdd (matPow loop1 (p + 1) i j) (matPowSum loop1 (p + 1) i j) = Tropical.val (p + 1)
    rw [matPow_loop1, ih]
    simp [tAdd]

/-- **No Kleene star at max-plus with a positive cycle.**  The partial sums
    `I ⊞ A ⊞ … ⊞ A^p` of `[1]` are pairwise distinct, so no finite truncation
    (in particular not `matStar`, which stops at `n`) is a fixed point. -/
theorem maxplus_powSum_strict (p q : Nat) (h : p ≠ q) :
    matPowSum loop1 (p + 1) ≠ matPowSum loop1 (q + 1) := by
  intro e
  have := congrFun (congrFun e ⟨0, Nat.succ_pos 0⟩) ⟨0, Nat.succ_pos 0⟩
  rw [matPowSum_loop1, matPowSum_loop1] at this
  cases this
  exact h rfl

/-- In particular `matStar [1]` is not closed under one more unfolding:
    `I ⊞ A ⊠ A* ≠ A*`. -/
theorem maxplus_star_not_fixpoint :
    matAdd matId (matMul loop1 (matStar loop1)) ≠ matStar loop1 := by
  intro e
  have := congrFun (congrFun e ⟨0, Nat.succ_pos 0⟩) ⟨0, Nat.succ_pos 0⟩
  revert this
  decide

/-- Max-plus satisfies `Resource.Closure.Absorb` (`a ⊑ a ⊞ b`).  Together with
    `maxplus_powSum_strict` this **refutes** stabilisation of `matPowSum`
    under `Absorb` alone: `Absorb` does not make `matStar` a fixed point. -/
theorem maxplus_absorb : Absorb Tropical := by
  intro a b
  show tAdd a (tAdd a b) = tAdd a b
  cases a <;> cases b <;> simp [tAdd] <;> (simp only [Nat.max_def]; repeat (first | omega | split))

end Resource.TwinBridge
