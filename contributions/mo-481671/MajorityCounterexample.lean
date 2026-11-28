import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Fin.Basic
import Lean

/-!
# Covering the majority multigraph of permutations by two permutations

Source: Karo, MathOverflow 481671, November 2, 2024, CC BY-SA 4.0.
https://mathoverflow.net/questions/481671/realized-graph-of-majority-of-permutations
Cross-post: https://math.stackexchange.com/questions/4940345

A ballot maps each object to its position in a one-line permutation. A list
retains the multiplicity of each ballot. For distinct objects a pair gets an
arc when at least half the ballots order it that way, and a second arc when
all ballots do. Multigraph containment compares the multiplicities pointwise.
-/

namespace OMA.S_mo_481671

def multiplicity {n : ℕ} (ballots : List (Equiv.Perm (Fin n))) (x y : Fin n) : ℕ :=
  if x = y then 0 else
    let count := ballots.countP (fun p => decide (p x < p y))
    (if ballots.length ≤ 2 * count then 1 else 0) +
      (if count = ballots.length then 1 else 0)

def conjecture : Prop := ∀ n : ℕ, 0 < n → ∀ ballots : List (Equiv.Perm (Fin n)), ballots ≠ [] →
    ∃ p q : Equiv.Perm (Fin n), ∀ x y : Fin n,
      multiplicity ballots x y ≤ multiplicity [p, q] x y

end OMA.S_mo_481671

/-! A six-ballot, fourteen-object counterexample to MathOverflow 481671.
The directed triangles checked below prohibit a two-colouring of seven
comparison pairs. The ballot list nevertheless realizes all seven comparisons
in exactly three of its six ballots. -/

-- To reproduce: Lean v4.33.1, Mathlib v4.33.1, lake env lean MajorityCounterexample.lean.
-- Statement: Left to Solve / MathOverflow 481671 (credit: Karo and @Sai-yr).
-- This is a smaller independent construction, not a first refutation.
-- Earlier certificates: upstream PRs #15967 (32 objects) and #39797 (26 objects).
--
-- Proof outline: write a_i = 2*i and b_i = 2*i+1 for i in {0,...,6}.
-- Each H_ij comparison b_i < a_j is unanimous, so it holds in both orders.
-- Each V_i comparison a_i < b_i occurs in three of the six ballots, so at
-- least one covering order must contain it. A directed triangle i→j→k→i
-- excludes one order containing all three corresponding V comparisons:
-- its inequalities would give a_i < b_i < a_j < b_j < a_k < b_k < a_i.
-- The twelve triangles make a covering pair of orders impossible; the last
-- tactic checks this finite propositional contradiction in the kernel.
namespace OMA.MajoritySmall
open OMA.S_mo_481671

private def ballot0 : Equiv.Perm (Fin 14) where
  toFun i := (([8, 9, 10, 0, 6, 7, 4, 5, 11, 1, 12, 2, 13, 3] : List (Fin 14)))[i.val]'(by exact i.isLt)
  invFun i := (([3, 9, 11, 13, 6, 7, 4, 5, 0, 1, 2, 8, 10, 12] : List (Fin 14)))[i.val]'(by exact i.isLt)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def ballot1 : Equiv.Perm (Fin 14) where
  toFun i := (([10, 0, 6, 7, 8, 9, 4, 5, 11, 1, 12, 2, 13, 3] : List (Fin 14)))[i.val]'(by exact i.isLt)
  invFun i := (([1, 9, 11, 13, 6, 7, 2, 3, 4, 5, 0, 8, 10, 12] : List (Fin 14)))[i.val]'(by exact i.isLt)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def ballot2 : Equiv.Perm (Fin 14) where
  toFun i := (([10, 0, 11, 1, 4, 5, 12, 2, 6, 7, 8, 9, 13, 3] : List (Fin 14)))[i.val]'(by exact i.isLt)
  invFun i := (([1, 3, 7, 13, 4, 5, 8, 9, 10, 11, 0, 2, 6, 12] : List (Fin 14)))[i.val]'(by exact i.isLt)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def ballot3 : Equiv.Perm (Fin 14) where
  toFun i := (([3, 4, 5, 6, 12, 0, 13, 1, 7, 8, 9, 2, 10, 11] : List (Fin 14)))[i.val]'(by exact i.isLt)
  invFun i := (([5, 7, 11, 0, 1, 2, 3, 8, 9, 10, 12, 13, 4, 6] : List (Fin 14)))[i.val]'(by exact i.isLt)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def ballot4 : Equiv.Perm (Fin 14) where
  toFun i := (([5, 6, 7, 8, 12, 0, 13, 1, 9, 2, 3, 4, 10, 11] : List (Fin 14)))[i.val]'(by exact i.isLt)
  invFun i := (([5, 7, 9, 10, 11, 0, 1, 2, 3, 8, 12, 13, 4, 6] : List (Fin 14)))[i.val]'(by exact i.isLt)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def ballot5 : Equiv.Perm (Fin 14) where
  toFun i := (([11, 0, 12, 1, 13, 2, 9, 10, 3, 4, 5, 6, 7, 8] : List (Fin 14)))[i.val]'(by exact i.isLt)
  invFun i := (([1, 3, 5, 8, 9, 10, 11, 12, 13, 6, 7, 0, 2, 4] : List (Fin 14)))[i.val]'(by exact i.isLt)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def ballots : List (Equiv.Perm (Fin 14)) := [ballot0, ballot1, ballot2, ballot3, ballot4, ballot5]

private theorem both {p q : Equiv.Perm (Fin 14)} {x y : Fin 14}
    (hxy : x ≠ y) (h : 2 ≤ multiplicity [p,q] x y) : p x < p y ∧ q x < q y := by
  by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
    simp [multiplicity, hxy, hp, hq] at h ⊢

private theorem one {p q : Equiv.Perm (Fin 14)} {x y : Fin 14}
    (hxy : x ≠ y) (h : 1 ≤ multiplicity [p,q] x y) : p x < p y ∨ q x < q y := by
  by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
    simp [multiplicity, hxy, hp, hq] at h ⊢

set_option maxHeartbeats 3000000 in
theorem disproof : ¬ OMA.S_mo_481671.conjecture := by
  intro h
  obtain ⟨p, q, cover⟩ := h 14 (by decide) ballots (by decide)
  have H01 := both (x := 1) (y := 2) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 1 2) (cover 1 2))
  have H04 := both (x := 1) (y := 8) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 1 8) (cover 1 8))
  have H06 := both (x := 1) (y := 12) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 1 12) (cover 1 12))
  have H12 := both (x := 3) (y := 4) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 3 4) (cover 3 4))
  have H14 := both (x := 3) (y := 8) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 3 8) (cover 3 8))
  have H16 := both (x := 3) (y := 12) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 3 12) (cover 3 12))
  have H20 := both (x := 5) (y := 0) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 5 0) (cover 5 0))
  have H24 := both (x := 5) (y := 8) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 5 8) (cover 5 8))
  have H25 := both (x := 5) (y := 10) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 5 10) (cover 5 10))
  have H30 := both (x := 7) (y := 0) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 7 0) (cover 7 0))
  have H31 := both (x := 7) (y := 2) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 7 2) (cover 7 2))
  have H32 := both (x := 7) (y := 4) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 7 4) (cover 7 4))
  have H43 := both (x := 9) (y := 6) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 9 6) (cover 9 6))
  have H45 := both (x := 9) (y := 10) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 9 10) (cover 9 10))
  have H46 := both (x := 9) (y := 12) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 9 12) (cover 9 12))
  have H50 := both (x := 11) (y := 0) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 11 0) (cover 11 0))
  have H51 := both (x := 11) (y := 2) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 11 2) (cover 11 2))
  have H53 := both (x := 11) (y := 6) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 11 6) (cover 11 6))
  have H62 := both (x := 13) (y := 4) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 13 4) (cover 13 4))
  have H63 := both (x := 13) (y := 6) (by decide) (Nat.le_trans (by decide : 2 ≤ multiplicity ballots 13 6) (cover 13 6))
  have V0 := one (x := 0) (y := 1) (by decide) (Nat.le_trans (by decide : 1 ≤ multiplicity ballots 0 1) (cover 0 1))
  have V1 := one (x := 2) (y := 3) (by decide) (Nat.le_trans (by decide : 1 ≤ multiplicity ballots 2 3) (cover 2 3))
  have V2 := one (x := 4) (y := 5) (by decide) (Nat.le_trans (by decide : 1 ≤ multiplicity ballots 4 5) (cover 4 5))
  have V3 := one (x := 6) (y := 7) (by decide) (Nat.le_trans (by decide : 1 ≤ multiplicity ballots 6 7) (cover 6 7))
  have V4 := one (x := 8) (y := 9) (by decide) (Nat.le_trans (by decide : 1 ≤ multiplicity ballots 8 9) (cover 8 9))
  have V5 := one (x := 10) (y := 11) (by decide) (Nat.le_trans (by decide : 1 ≤ multiplicity ballots 10 11) (cover 10 11))
  have V6 := one (x := 12) (y := 13) (by decide) (Nat.le_trans (by decide : 1 ≤ multiplicity ballots 12 13) (cover 12 13))
  have Cp0 : ¬ (p 0 < p 1 ∧ p 2 < p 3 ∧ p 4 < p 5) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 0)) (Fin.lt_trans a (Fin.lt_trans H01.1 (Fin.lt_trans b (Fin.lt_trans H12.1 (Fin.lt_trans c H20.1)))))
  have Cq0 : ¬ (q 0 < q 1 ∧ q 2 < q 3 ∧ q 4 < q 5) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 0)) (Fin.lt_trans a (Fin.lt_trans H01.2 (Fin.lt_trans b (Fin.lt_trans H12.2 (Fin.lt_trans c H20.2)))))
  have Cp1 : ¬ (p 0 < p 1 ∧ p 8 < p 9 ∧ p 6 < p 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 0)) (Fin.lt_trans a (Fin.lt_trans H04.1 (Fin.lt_trans b (Fin.lt_trans H43.1 (Fin.lt_trans c H30.1)))))
  have Cq1 : ¬ (q 0 < q 1 ∧ q 8 < q 9 ∧ q 6 < q 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 0)) (Fin.lt_trans a (Fin.lt_trans H04.2 (Fin.lt_trans b (Fin.lt_trans H43.2 (Fin.lt_trans c H30.2)))))
  have Cp2 : ¬ (p 2 < p 3 ∧ p 8 < p 9 ∧ p 6 < p 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 2)) (Fin.lt_trans a (Fin.lt_trans H14.1 (Fin.lt_trans b (Fin.lt_trans H43.1 (Fin.lt_trans c H31.1)))))
  have Cq2 : ¬ (q 2 < q 3 ∧ q 8 < q 9 ∧ q 6 < q 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 2)) (Fin.lt_trans a (Fin.lt_trans H14.2 (Fin.lt_trans b (Fin.lt_trans H43.2 (Fin.lt_trans c H31.2)))))
  have Cp3 : ¬ (p 4 < p 5 ∧ p 8 < p 9 ∧ p 6 < p 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 4)) (Fin.lt_trans a (Fin.lt_trans H24.1 (Fin.lt_trans b (Fin.lt_trans H43.1 (Fin.lt_trans c H32.1)))))
  have Cq3 : ¬ (q 4 < q 5 ∧ q 8 < q 9 ∧ q 6 < q 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 4)) (Fin.lt_trans a (Fin.lt_trans H24.2 (Fin.lt_trans b (Fin.lt_trans H43.2 (Fin.lt_trans c H32.2)))))
  have Cp4 : ¬ (p 2 < p 3 ∧ p 4 < p 5 ∧ p 10 < p 11) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 2)) (Fin.lt_trans a (Fin.lt_trans H12.1 (Fin.lt_trans b (Fin.lt_trans H25.1 (Fin.lt_trans c H51.1)))))
  have Cq4 : ¬ (q 2 < q 3 ∧ q 4 < q 5 ∧ q 10 < q 11) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 2)) (Fin.lt_trans a (Fin.lt_trans H12.2 (Fin.lt_trans b (Fin.lt_trans H25.2 (Fin.lt_trans c H51.2)))))
  have Cp5 : ¬ (p 4 < p 5 ∧ p 10 < p 11 ∧ p 6 < p 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 4)) (Fin.lt_trans a (Fin.lt_trans H25.1 (Fin.lt_trans b (Fin.lt_trans H53.1 (Fin.lt_trans c H32.1)))))
  have Cq5 : ¬ (q 4 < q 5 ∧ q 10 < q 11 ∧ q 6 < q 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 4)) (Fin.lt_trans a (Fin.lt_trans H25.2 (Fin.lt_trans b (Fin.lt_trans H53.2 (Fin.lt_trans c H32.2)))))
  have Cp6 : ¬ (p 0 < p 1 ∧ p 8 < p 9 ∧ p 10 < p 11) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 0)) (Fin.lt_trans a (Fin.lt_trans H04.1 (Fin.lt_trans b (Fin.lt_trans H45.1 (Fin.lt_trans c H50.1)))))
  have Cq6 : ¬ (q 0 < q 1 ∧ q 8 < q 9 ∧ q 10 < q 11) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 0)) (Fin.lt_trans a (Fin.lt_trans H04.2 (Fin.lt_trans b (Fin.lt_trans H45.2 (Fin.lt_trans c H50.2)))))
  have Cp7 : ¬ (p 2 < p 3 ∧ p 8 < p 9 ∧ p 10 < p 11) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 2)) (Fin.lt_trans a (Fin.lt_trans H14.1 (Fin.lt_trans b (Fin.lt_trans H45.1 (Fin.lt_trans c H51.1)))))
  have Cq7 : ¬ (q 2 < q 3 ∧ q 8 < q 9 ∧ q 10 < q 11) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 2)) (Fin.lt_trans a (Fin.lt_trans H14.2 (Fin.lt_trans b (Fin.lt_trans H45.2 (Fin.lt_trans c H51.2)))))
  have Cp8 : ¬ (p 0 < p 1 ∧ p 12 < p 13 ∧ p 4 < p 5) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 0)) (Fin.lt_trans a (Fin.lt_trans H06.1 (Fin.lt_trans b (Fin.lt_trans H62.1 (Fin.lt_trans c H20.1)))))
  have Cq8 : ¬ (q 0 < q 1 ∧ q 12 < q 13 ∧ q 4 < q 5) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 0)) (Fin.lt_trans a (Fin.lt_trans H06.2 (Fin.lt_trans b (Fin.lt_trans H62.2 (Fin.lt_trans c H20.2)))))
  have Cp9 : ¬ (p 0 < p 1 ∧ p 12 < p 13 ∧ p 6 < p 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 0)) (Fin.lt_trans a (Fin.lt_trans H06.1 (Fin.lt_trans b (Fin.lt_trans H63.1 (Fin.lt_trans c H30.1)))))
  have Cq9 : ¬ (q 0 < q 1 ∧ q 12 < q 13 ∧ q 6 < q 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 0)) (Fin.lt_trans a (Fin.lt_trans H06.2 (Fin.lt_trans b (Fin.lt_trans H63.2 (Fin.lt_trans c H30.2)))))
  have Cp10 : ¬ (p 2 < p 3 ∧ p 12 < p 13 ∧ p 6 < p 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 2)) (Fin.lt_trans a (Fin.lt_trans H16.1 (Fin.lt_trans b (Fin.lt_trans H63.1 (Fin.lt_trans c H31.1)))))
  have Cq10 : ¬ (q 2 < q 3 ∧ q 12 < q 13 ∧ q 6 < q 7) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 2)) (Fin.lt_trans a (Fin.lt_trans H16.2 (Fin.lt_trans b (Fin.lt_trans H63.2 (Fin.lt_trans c H31.2)))))
  have Cp11 : ¬ (p 4 < p 5 ∧ p 8 < p 9 ∧ p 12 < p 13) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (p 4)) (Fin.lt_trans a (Fin.lt_trans H24.1 (Fin.lt_trans b (Fin.lt_trans H46.1 (Fin.lt_trans c H62.1)))))
  have Cq11 : ¬ (q 4 < q 5 ∧ q 8 < q 9 ∧ q 12 < q 13) := by
    rintro ⟨a, b, c⟩
    exact (Fin.lt_irrefl (q 4)) (Fin.lt_trans a (Fin.lt_trans H24.2 (Fin.lt_trans b (Fin.lt_trans H46.2 (Fin.lt_trans c H62.2)))))
  clear h cover
  grind only
end OMA.MajoritySmall
#print axioms OMA.MajoritySmall.disproof
