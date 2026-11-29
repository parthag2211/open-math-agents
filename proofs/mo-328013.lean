import OMAStatements.S_mo_328013
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Nonnegative coefficients for Cigler's two Hessenberg determinants.

The unweighted entry counts bounded multisets that cannot contain both
extreme labels. A flagged increasing prefix uses singletons and double
tokens (the latter allowed only at the current flag). Appending a bounded
suffix gives an alternating sum. Moving its largest letter or a zero
across the boundary defines an involution that changes the suffix length
by one and preserves the weight. The resulting vanishing sum is precisely
the Hessenberg determinant recurrence, proving that its value counts the
flagged prefixes. Reflection of each entry, followed by the telescoping
degree along permutations, gives coefficient reversal for the second
determinant.
-/


namespace QhEntry

open Polynomial OMA.S_mo_328013

abbrev PolyQ := ℚ[X]

theorem qbinom_zero_of_lt {n m : ℕ} (h : n < m) : qbinom n m = 0 := by
  induction n generalizing m with
  | zero => cases m with
    | zero => omega
    | succ m => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [qbinom, ih (by omega : n < m), ih (by omega : n < m+1)]
      simp

@[simp] theorem qbinom_diag (n : ℕ) : qbinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qbinom, ih, qbinom_zero_of_lt (by omega : n < n+1)]; simp

theorem qbinom_pascal_alt (n m : ℕ) (h : m ≤ n) :
    qbinom (n+1) (m+1) = qbinom n (m+1) + X^(n-m) * qbinom n m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst m
    simp [qbinom]
  | succ n ih =>
    by_cases h' : m = n+1
    · subst m
      rw [qbinom_diag, qbinom_diag, qbinom_zero_of_lt (by omega : n+1 < n+1+1)]
      simp
    · have hm : m ≤ n := by omega
      cases m with
      | zero =>
        calc
          qbinom (n+1+1) (0+1) = 1 + X * qbinom (n+1) 1 := by rw [qbinom]; simp [qbinom]
          _ = qbinom (n+1) (0+1) + X^(n+1-0) * qbinom (n+1) 0 := by
            have h1 : qbinom (n+1) 1 = 1+X*qbinom n 1 := by rw [qbinom]; simp [qbinom]
            have h2 : qbinom (n+1) 1 = qbinom n 1 + X^n := by
              simpa [qbinom] using ih 0 (by omega)
            rw [show qbinom (n+1) 0 = 1 from rfl, Nat.sub_zero]
            linear_combination -h1 + (X : PolyQ)*h2
      | succ m =>
        let q := (X : PolyQ)
        calc
          qbinom (n+1+1) (m+1+1) =
              qbinom (n+1) (m+1) + q^(m+1+1) * qbinom (n+1) (m+1+1) := by rw [qbinom]
          _ = qbinom n (m+1) + q^(n-m)*qbinom n m +
              q^(m+1+1)*(qbinom n (m+1+1) + q^(n-(m+1))*qbinom n (m+1)) := by
            rw [ih (m+1) hm, ih m (by omega)]
          _ = qbinom (n+1) (m+1+1) + q^(n+1-(m+1))*qbinom (n+1) (m+1) := by
            have h1 : qbinom (n+1) (m+1+1) = qbinom n (m+1) + q^(m+1+1)*qbinom n (m+1+1) := by rw [qbinom]
            have h2 : qbinom (n+1) (m+1) = qbinom n m + q^(m+1)*qbinom n (m+1) := by rw [qbinom]
            rw [h1,h2]
            have hc : m+1+1 + (n-(m+1)) = (n-m)+(m+1) := by omega
            have hcc : q^(m+1+1)*q^(n-(m+1)) = q^(n-m)*q^(m+1) := by rw [← pow_add, ← pow_add, hc]
            have hn : n+1-(m+1) = n-m := by omega
            rw [hn]
            linear_combination qbinom n (m+1) * hcc

theorem qint_add (n m : ℕ) : qint (n+m) = qint n + X^n * qint m := by
  induction m with
  | zero => simp [qint]
  | succ m ih =>
    rw [show n + (m+1) = n+m+1 by omega]
    simp only [qint, Finset.sum_range_succ] at ih ⊢
    rw [ih, pow_add]
    ring

@[simp] theorem qint_one : qint 1 = 1 := by simp [qint]

theorem qint_ne {n : ℕ} (h : 0 < n) : qint n ≠ 0 := by
  intro hz
  have hh := congrArg (Polynomial.eval 1) hz
  simp [qint] at hh
  omega


theorem qint_geom (n : ℕ) : (1-(X : PolyQ))*qint n = 1-X^n := by
  induction n with
  | zero => simp [qint]
  | succ n ih =>
    rw [qint_add n 1, qint_one, pow_succ]
    linear_combination ih

theorem qint_qbinom (n m : ℕ) :
    qint (n+1) * qbinom n m = qint (m+1) * qbinom (n+1) (m+1) := by
  by_cases hm : m ≤ n
  · let q := (X : PolyQ)
    have ho : qbinom (n+1) (m+1) = qbinom n m + q^(m+1)*qbinom n (m+1) := by rw [qbinom]
    have ha := qbinom_pascal_alt n m hm
    have hprod : q^(m+1)*q^(n-m) = q^(n+1) := by
      rw [← pow_add, show m+1+(n-m)=n+1 by omega]
    have hw : (1-q^(n+1))*qbinom n m = (1-q^(m+1))*qbinom (n+1) (m+1) := by
      change qbinom (n+1) (m+1) = qbinom n (m+1) + q^(n-m)*qbinom n m at ha
      linear_combination -ho + q^(m+1)*ha + qbinom n m*hprod
    have hq : 1-q ≠ 0 := by
      intro hz
      have he := congrArg (Polynomial.eval 0) hz
      simp [q] at he
    apply mul_left_cancel₀ hq
    rw [← mul_assoc, ← mul_assoc]
    change (1-X)*qint (n+1)*qbinom n m = (1-X)*qint (m+1)*qbinom (n+1) (m+1)
    rw [qint_geom, qint_geom]
    exact hw
  · rw [qbinom_zero_of_lt (by omega : n < m), qbinom_zero_of_lt (by omega : n+1 < m+1)]
    simp

noncomputable def entryP (k i j : ℕ) : PolyQ :=
  qbinomZ (i+j+k+1) ((i:ℤ)-j+1) - X^(2*j+k)*qbinomZ (i+j+k-1) ((i:ℤ)-j-1)


@[simp] theorem qbinomZ_nat (n m : ℕ) : qbinomZ n (m:ℤ) = qbinom n m := by
  simp [qbinomZ]

theorem qbinomZ_pascal (n m : ℕ) :
    qbinom (n+1) m = qbinomZ n ((m:ℤ)-1) + X^m*qbinom n m := by
  cases m with
  | zero => simp [qbinomZ, qbinom]
  | succ m =>
    rw [show ((m+1 : ℕ):ℤ)-1 = (m:ℤ) by omega, qbinomZ_nat, qbinom]
    
theorem entryP_identity (k i j : ℕ) (hk : 1 ≤ k) :
    qint (i+j+k) * entryP k i j =
      qint (2*i+k+1) * qbinomZ (i+j+k) ((i:ℤ)-j+1) := by
  by_cases hj : i+1 < j
  · have h₁ : (i:ℤ)-j+1 < 0 := by omega
    have h₂ : (i:ℤ)-j-1 < 0 := by omega
    simp [entryP, qbinomZ, h₁, h₂]
  · by_cases hzero : j=i+1
    · subst j
      simp [entryP, qbinomZ, qbinom,
        show i+(i+1)+k=2*i+k+1 by omega]
    · let n := i+j+k-1
      let m := i-j
      have hn : n+1 = i+j+k := by dsimp [n]; omega
      have hm : ((m+1:ℕ):ℤ) = (i:ℤ)-j+1 := by dsimp [m]; omega
      have hm' : (m:ℤ)-1 = (i:ℤ)-j-1 := by dsimp [m]; omega
      have hd : n+1-m = 2*j+k := by dsimp [n,m]; omega
      have hb : m ≤ n+1 := by dsimp [n,m]; omega
      have hc : n+1+(m+1)=2*i+k+1 := by dsimp [n,m]; omega
      have he : entryP k i j = qbinom (n+1) (m+1) +
          X^(n+1)*qbinom n m := by
        unfold entryP
        rw [← hm, qbinomZ_nat, ← hn, ← hm', ← hd,
          qbinom_pascal_alt (n+1) m hb, qbinomZ_pascal n m]
        rw [Nat.add_sub_cancel n 1]
        have hp : (X : PolyQ)^(n+1-m) * X^m = X^(n+1) := by
          rw [← pow_add, show n+1-m+m=n+1 by omega]
        calc
          _ = qbinom (n+1) (m+1) +
              (X^(n+1-m)*X^m)*qbinom n m := by ring
          _ = _ := by rw [hp]
      rw [he, ← hn, ← hm, qbinomZ_nat, ← hc, qint_add (n+1) (m+1)]
      linear_combination (X : PolyQ)^(n+1) * qint_qbinom n m

theorem entry_eq_map (k r i j : ℕ) (hk : 1 ≤ k) :
    entry k r i j = algebraMap PolyQ (RatFunc ℚ) (X^(r*choose2 ((i:ℤ)-j))*entryP k i j) := by
  have hnon : qint (i+j+k) ≠ 0 := qint_ne (by omega)
  have hmap : algebraMap PolyQ (RatFunc ℚ) (qint (i+j+k)) ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective PolyQ (RatFunc ℚ)).ne hnon
  unfold entry
  apply (div_eq_iff hmap).2
  rw [← map_mul, mul_assoc, ← entryP_identity k i j hk]
  congr 1
  ring

theorem entry_zero_eq_map (k i j : ℕ) (hk : 1 ≤ k) :
    entry k 0 i j = algebraMap PolyQ (RatFunc ℚ) (entryP k i j) := by
  simpa using entry_eq_map k 0 i j hk


@[simp] theorem entryP_shift (k i : ℕ) : entryP k i (i+1) = 1 := by
  simp [entryP, qbinomZ, qbinom]

theorem entryP_zero_of_lt {k i j : ℕ} (h : i+1 < j) : entryP k i j = 0 := by
  have h₁ : (i:ℤ)-j+1 < 0 := by omega
  have h₂ : (i:ℤ)-j-1 < 0 := by omega
  simp [entryP, qbinomZ, h₁, h₂]

end QhEntry


namespace QhEntry

open Polynomial OMA.S_mo_328013

noncomputable def entryMatrix (n k r : ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j => X^(r*choose2 ((i.val:ℤ)-j.val))*entryP k i.val j.val

theorem b_eq_map_det (n k r : ℕ) (hk : 1 ≤ k) :
    b n k r = algebraMap ℚ[X] (RatFunc ℚ) (entryMatrix n k r).det := by
  rw [RingHom.map_det]
  unfold b
  congr 1
  ext i j
  exact entry_eq_map k r i.val j.val hk

theorem b_zero_eq_map_det (n k : ℕ) (hk : 1 ≤ k) :
    b n k 0 = algebraMap ℚ[X] (RatFunc ℚ)
      (Matrix.of fun i j : Fin n => entryP k i j).det := by
  rw [b_eq_map_det n k 0 hk]
  congr 2
  ext i j
  simp [entryMatrix, Matrix.of_apply]

end QhEntry


namespace QH328013
open Polynomial

def allWords (d m : ℕ) : Finset (Multiset ℕ) :=
  ((Finset.range (d+1)).sym m).map ⟨Sym.toMultiset, Sym.coe_injective⟩

theorem mem_allWords {d m : ℕ} {w : Multiset ℕ} :
    w ∈ allWords d m ↔ w.card = m ∧ (∀ a ∈ w, a ≤ d) := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
    exact ⟨v.2, fun a ha => Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_sym_iff.mp hv a ha))⟩
  · rintro ⟨hm, hw⟩
    exact Finset.mem_map.mpr ⟨⟨w,hm⟩, Finset.mem_sym_iff.mpr
      (fun a ha => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hw a ha))), rfl⟩

def words (d m : ℕ) : Finset (Multiset ℕ) :=
  (allWords d m).filter fun w => ¬ (0 ∈ w ∧ d ∈ w)

theorem mem_words {d m : ℕ} {w : Multiset ℕ} :
    w ∈ words d m ↔ w.card = m ∧ (∀ a ∈ w, a ≤ d) ∧ ¬(0 ∈ w ∧ d ∈ w) := by
  simp [words, mem_allWords, and_assoc]

noncomputable def wordPoly (d m : ℕ) : ℚ[X] :=
  ∑ w ∈ words d m, X ^ w.sum

noncomputable def allWordPoly (d m : ℕ) : ℚ[X] :=
  ∑ w ∈ allWords d m, X ^ w.sum

end QH328013


namespace QH328013
open Polynomial
open OMA.S_mo_328013

private def insertOne (a : ℕ) : Multiset ℕ ↪ Multiset ℕ :=
  ⟨fun w => a ::ₘ w, fun _ _ h => (Multiset.cons_inj_right a).mp h⟩

@[simp] private theorem insertOne_apply (a : ℕ) (w : Multiset ℕ) : insertOne a w = a ::ₘ w := rfl

private def succBag : Multiset ℕ ↪ Multiset ℕ :=
  ⟨Multiset.map Nat.succ, Multiset.map_injective Nat.succ_injective⟩

@[simp] private theorem sum_succBag (w : Multiset ℕ) : (succBag w).sum = w.sum + w.card := by
  induction w using Multiset.induction_on with
  | empty => simp [succBag]
  | cons a s ih =>
    change (Multiset.map Nat.succ (a ::ₘ s)).sum = _
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_eq_add_one]
    change a + 1 + (succBag s).sum = _
    omega

private theorem allWords_zero_card (d : ℕ) : allWords d 0 = {0} := by
  ext w
  rw [mem_allWords, Finset.mem_singleton]
  constructor
  · exact fun h => Multiset.card_eq_zero.mp h.1
  · rintro rfl
    simp

private theorem allWords_zero_bound (m : ℕ) : allWords 0 m = {Multiset.replicate m 0} := by
  ext w
  rw [mem_allWords, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hw⟩
    rw [← hm, Multiset.eq_replicate_card]
    exact fun a ha => Nat.le_zero.mp (hw a ha)
  · rintro rfl
    exact ⟨by simp, by simp [Multiset.mem_replicate]⟩

@[simp] theorem allWordPoly_zero_card (d : ℕ) : allWordPoly d 0 = 1 := by
  simp [allWordPoly, allWords_zero_card]

@[simp] theorem allWordPoly_zero_bound (m : ℕ) : allWordPoly 0 m = 1 := by
  simp [allWordPoly, allWords_zero_bound, Multiset.sum_replicate]

private theorem filter_zero (d m : ℕ) :
    (allWords (d+1) (m+1)).filter (fun w => 0 ∈ w) =
      (allWords (d+1) m).map (insertOne 0) := by
  ext w
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hw, hz⟩
    obtain ⟨hc, hb⟩ := mem_allWords.mp hw
    refine ⟨w.erase 0, mem_allWords.mpr ⟨?_, ?_⟩, Multiset.cons_erase hz⟩
    · have hh := congrArg Multiset.card (Multiset.cons_erase hz)
      simp only [Multiset.card_cons] at hh
      omega
    · exact fun a ha => hb a (Multiset.mem_of_mem_erase ha)
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hc, hb⟩ := mem_allWords.mp hv
    exact ⟨mem_allWords.mpr ⟨by simp [hc], by
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | h
      · omega
      · exact hb _ h⟩, by simp⟩

private theorem filter_nozero (d m : ℕ) :
    (allWords (d+1) (m+1)).filter (fun w => 0 ∉ w) =
      (allWords d (m+1)).map succBag := by
  ext w
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hw, hz⟩
    obtain ⟨hc, hb⟩ := mem_allWords.mp hw
    refine ⟨w.map Nat.pred, mem_allWords.mpr ⟨by simp [hc], ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨b,hb',rfl⟩ := Multiset.mem_map.mp ha
      have h := hb b hb'
      exact Nat.pred_le_pred h
    · change Multiset.map Nat.succ (Multiset.map Nat.pred w) = _
      rw [Multiset.map_map]
      calc
        Multiset.map (Nat.succ ∘ Nat.pred) w = Multiset.map id w := by
          apply Multiset.map_congr rfl
          intro a ha
          have h : a ≠ 0 := fun e => hz (e ▸ ha)
          exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h)
        _ = w := Multiset.map_id w
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hc, hb⟩ := mem_allWords.mp hv
    refine ⟨mem_allWords.mpr ⟨by simp [succBag, hc], ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨b, h, rfl⟩ := Multiset.mem_map.mp ha
      have := hb b h
      omega
    · intro hz
      obtain ⟨b, h, he⟩ := Multiset.mem_map.mp hz
      omega

theorem allWordPoly_rec (d m : ℕ) : allWordPoly (d+1) (m+1) =
    allWordPoly (d+1) m + X^(m+1) * allWordPoly d (m+1) := by
  unfold allWordPoly
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w : Multiset ℕ => 0 ∈ w),
    filter_zero, filter_nozero, Finset.sum_map, Finset.sum_map, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    simp
  · apply Finset.sum_congr rfl
    intro w hw
    rw [sum_succBag, (mem_allWords.mp hw).1, pow_add, mul_comm]

theorem allWordPoly_eq_qbinom (d m : ℕ) :
    allWordPoly d m = qbinom (m+d) m := by
  induction hn : m+d using Nat.strong_induction_on generalizing m d with
  | h n ih =>
    cases m with
    | zero => simp [qbinom]
    | succ m =>
      cases d with
      | zero =>
        subst n
        simp [QhEntry.qbinom_diag]
      | succ d =>
        rw [allWordPoly_rec, ih (m+(d+1)) (by omega) (d+1) m rfl,
          ih ((m+1)+d) (by omega) d (m+1) rfl]
        rw [← hn, show m + 1 + (d + 1) = (m + (d+1)) + 1 by omega, qbinom,
          show m + (d+1) = m + 1 + d by omega]

private def endpoints (d : ℕ) : Multiset ℕ ↪ Multiset ℕ :=
  (insertOne d).trans (insertOne 0)

@[simp] private theorem endpoints_apply (d : ℕ) (w : Multiset ℕ) :
    endpoints d w = 0 ::ₘ (d ::ₘ w) := rfl

private theorem filter_both (d m : ℕ) (hd : 0 < d) :
    (allWords d (m+2)).filter (fun w => 0 ∈ w ∧ d ∈ w) =
      (allWords d m).map (endpoints d) := by
  ext w
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hw, h0, hD⟩
    have hd' : d ≠ 0 := by omega
    have hD' : d ∈ w.erase 0 := (Multiset.mem_erase_of_ne hd').mpr hD
    let v := (w.erase 0).erase d
    have he : endpoints d v = w := by
      change 0 ::ₘ (d ::ₘ (w.erase 0).erase d) = _
      rw [Multiset.cons_erase hD', Multiset.cons_erase h0]
    obtain ⟨hc,hb⟩ := mem_allWords.mp hw
    refine ⟨v, mem_allWords.mpr ⟨?_, ?_⟩, he⟩
    · have hh := congrArg Multiset.card he
      change (0 ::ₘ (d ::ₘ v)).card = _ at hh
      simp only [Multiset.card_cons] at hh
      omega
    · exact fun a ha => hb a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha))
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hc,hb⟩ := mem_allWords.mp hv
    exact ⟨mem_allWords.mpr ⟨by simp [hc], by
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · omega
      · rcases Multiset.mem_cons.mp ha with rfl | ha
        · rfl
        · exact hb _ ha⟩, by simp⟩

theorem wordPoly_eq_sub_qbinom (d m : ℕ) (hd : 0 < d) :
    wordPoly d (m+2) = qbinom (m+2+d) (m+2) - X^d * qbinom (m+d) m := by
  rw [← allWordPoly_eq_qbinom, ← allWordPoly_eq_qbinom]
  unfold wordPoly allWordPoly
  have h := Finset.sum_filter_add_sum_filter_not (allWords d (m+2))
    (fun w : Multiset ℕ => 0 ∈ w ∧ d ∈ w) (fun w => (X : ℚ[X]) ^ w.sum)
  rw [filter_both d m hd, Finset.sum_map] at h
  simp only [endpoints_apply, Multiset.sum_cons, zero_add, pow_add, ← Finset.mul_sum] at h
  rw [← h, add_sub_cancel_left]
  rfl

theorem words_eq_allWords_of_lt_two {d m : ℕ} (hd : 0 < d) (hm : m < 2) :
    words d m = allWords d m := by
  apply Finset.filter_true_of_mem
  intro w hw hbad
  obtain ⟨hc, _⟩ := mem_allWords.mp hw
  have hdne : d ≠ 0 := by omega
  have hdm : d ∈ w.erase 0 := (Multiset.mem_erase_of_ne hdne).mpr hbad.2
  have ha := congrArg Multiset.card (Multiset.cons_erase hbad.1)
  have hb := congrArg Multiset.card (Multiset.cons_erase hdm)
  simp only [Multiset.card_cons] at ha hb
  omega

theorem wordPoly_eq_qbinom_of_lt_two {d m : ℕ} (hd : 0 < d) (hm : m < 2) :
    wordPoly d m = qbinom (m+d) m := by
  rw [← allWordPoly_eq_qbinom]
  simp [wordPoly, allWordPoly, words_eq_allWords_of_lt_two hd hm]

end QH328013


namespace QhEntry

open Polynomial OMA.S_mo_328013 QH328013

theorem entryP_eq_wordPoly (k i j : ℕ) (hk : 1 ≤ k) (hj : j ≤ i+1) :
    entryP k i j = wordPoly (2*j+k) (i+1-j) := by
  have hd : 0 < 2*j+k := by omega
  let m := i+1-j
  have hm : (m:ℤ) = (i:ℤ)-j+1 := by dsimp [m]; omega
  have hh : m+(2*j+k) = i+j+k+1 := by dsimp [m]; omega
  unfold entryP
  rw [← hm, qbinomZ_nat]
  change _ = wordPoly _ m
  by_cases hlo : m < 2
  · have hneg : (i:ℤ)-j-1 < 0 := by dsimp [m] at hlo; omega
    rw [wordPoly_eq_qbinom_of_lt_two hd hlo,hh]
    simp [qbinomZ,hneg]
  · let u := m-2
    have hu : u+2 = m := by dsimp [u]; omega
    have hu' : (u:ℤ) = (i:ℤ)-j-1 := by dsimp [u,m]; omega
    have hs : u+(2*j+k) = i+j+k-1 := by dsimp [u,m]; omega
    rw [← hu, wordPoly_eq_sub_qbinom _ _ hd, hu, hh, hs, ← hu', qbinomZ_nat]

end QhEntry


namespace QH328013

open Matrix

def hessMat {R : Type*} (E : ℕ → ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => E i.val j.val

theorem minor_det {R : Type*} [CommRing R] (E : ℕ → ℕ → R)
    (hz : ∀ i j, i + 1 < j → E i j = 0)
    (hs : ∀ i, E i (i+1) = 1) (n : ℕ) (j : Fin (n+1)) :
    ((hessMat E (n+1)).submatrix (Fin.last n).succAbove j.succAbove).det =
      (hessMat E j.val).det := by
  let A := (hessMat E (n+1)).submatrix (Fin.last n).succAbove j.succAbove
  let e : Fin j.val ⊕ Fin (n-j.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)))
  have hl (i : Fin j.val) : (e (.inl i)).val = i.val := by
    simp [e, finSumFinEquiv_apply_left]
  have hr (i : Fin (n-j.val)) : (e (.inr i)).val = j.val + i.val := by
    simp [e, finSumFinEquiv_apply_right]
  have hcl (i : Fin j.val) : (j.succAbove (e (.inl i))).val = i.val := by
    rw [Fin.succAbove_of_castSucc_lt]
    · exact hl i
    · change (e (.inl i)).val < j.val
      exact hl i ▸ i.isLt
  have hcr (i : Fin (n-j.val)) : (j.succAbove (e (.inr i))).val = j.val + i.val + 1 := by
    rw [Fin.succAbove_of_le_castSucc]
    · change (e (.inr i)).val + 1 = _
      rw [hr]
    · change j.val ≤ (e (.inr i)).val
      rw [hr]
      omega
  let C : Matrix (Fin (n-j.val)) (Fin j.val) R := fun i k => E (j.val+i.val) k.val
  let D : Matrix (Fin (n-j.val)) (Fin (n-j.val)) R :=
    fun i k => E (j.val+i.val) (j.val+k.val+1)
  have hblocks : A.submatrix e e = fromBlocks (hessMat E j.val) 0 C D := by
    ext i k
    cases i with
    | inl i =>
      cases k with
      | inl k => simp [A, hessMat, hl, hcl]
      | inr k =>
        simp [A, hessMat, hl, hcr]
        exact hz _ _ (by omega)
    | inr i =>
      cases k with
      | inl k => simp [A, hessMat, hr, hcl]
                 rfl
      | inr k => simp [A, hessMat, hr, hcr]
                 rfl
  have ht : D.IsLowerTriangular := by
    intro i k hik
    have h : i.val < k.val := hik
    exact hz _ _ (by omega)
  have hD : D.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ ht]
    exact Finset.prod_eq_one fun i _ => hs _
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₁₂, hD, mul_one]

theorem hess_det_succ {R : Type*} [CommRing R] (E : ℕ → ℕ → R)
    (hz : ∀ i j, i + 1 < j → E i j = 0)
    (hs : ∀ i, E i (i+1) = 1) (n : ℕ) :
    (hessMat E (n+1)).det =
      ∑ j : Fin (n+1), (-1 : R) ^ (n-j.val) * (hessMat E j.val).det * E n j.val := by
  rw [Matrix.det_succ_row _ (Fin.last n)]
  apply Finset.sum_congr rfl
  intro j _
  rw [minor_det E hz hs]
  change (-1 : R) ^ (n+j.val) * E n j.val * _ = _
  have d : n + j.val = (n-j.val) + 2*j.val := by omega
  rw [d, pow_add, pow_mul]
  simp
  ac_rfl

end QH328013


namespace QH328013

open Multiset
abbrev Token := ℕ × Bool
abbrev Prefix := List Token
abbrev Hybrid := Prefix × Multiset ℕ

def flag (k j : ℕ) := 2*j+k

def tokenSize (t : Token) : ℕ := if t.2 then 2 else 1

def used : Prefix → ℕ
  | [] => 0
  | t::p => tokenSize t + used p

def prefixWeight : Prefix → ℕ
  | [] => 0
  | t::p => t.1 + prefixWeight p

def prefixOK (k : ℕ) : Prefix → Prop
  | [] => True
  | t::p => prefixOK k p ∧ (∀ s ∈ p, s.1 < t.1) ∧
      t.1 ≤ flag k (used p) ∧ (t.2 = true → t.1 = flag k (used p))

def suffixOK (d : ℕ) (w : Multiset ℕ) : Prop :=
  (∀ a ∈ w, a ≤ d) ∧ ¬(0 ∈ w ∧ d ∈ w)

def valid (k n : ℕ) (s : Hybrid) : Prop :=
  prefixOK k s.1 ∧ suffixOK (flag k (used s.1)) s.2 ∧ used s.1 + s.2.card = n

def expt (s : Hybrid) : ℕ := prefixWeight s.1 + s.2.sum

def rising (s : Hybrid) : Prop :=
  ∃ a ∈ s.2, ∀ t ∈ s.1, t.1 < a

private theorem wne_of_rising {p : Prefix} {w : Multiset ℕ} (hr : rising (p,w)) :
    w.toFinset.Nonempty := by
  obtain ⟨a,ha,_⟩ := hr
  exact ⟨a, Multiset.mem_toFinset.mpr ha⟩

noncomputable def largest (p : Prefix) (w : Multiset ℕ) (hr : rising (p,w)) : ℕ :=
  w.toFinset.max' (wne_of_rising hr)

theorem largest_mem {p : Prefix} {w : Multiset ℕ} (hr : rising (p,w)) :
    largest p w hr ∈ w :=
  Multiset.mem_toFinset.mp (Finset.max'_mem _ _)

theorem le_largest {p : Prefix} {w : Multiset ℕ} (hr : rising (p,w)) {a : ℕ} (ha : a∈w) :
    a ≤ largest p w hr :=
  Finset.le_max' _ _ (Multiset.mem_toFinset.mpr ha)

theorem prefix_lt_largest {p : Prefix} {w : Multiset ℕ} (hr : rising (p,w)) :
    ∀ t ∈ p, t.1 < largest p w hr := by
  have hr' := hr
  obtain ⟨a,ha,h⟩ := hr'
  exact fun t ht => (h t ht).trans_le (le_largest hr ha)

noncomputable def mate (k : ℕ) (s : Hybrid) : Hybrid := by
  classical
  exact if hr : rising s then
      let a := largest s.1 s.2 hr
      ((a,false)::s.1, s.2.erase a)
    else match s.1 with
    | [] => s
    | (a,true)::p => ((a,false)::p, 0 ::ₘ s.2)
    | (a,false)::p => if a = flag k (used p) ∧ 0∈s.2 then
        ((a,true)::p,s.2.erase 0)
      else (p, a ::ₘ s.2)

private theorem no_rising_le {k : ℕ} {t : Token} {p : Prefix} {w : Multiset ℕ}
    (hp : prefixOK k (t::p)) (hr : ¬ rising (t::p,w)) : ∀ a ∈ w, a ≤ t.1 := by
  intro a ha
  by_contra h
  apply hr
  refine ⟨a,ha,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · omega
  · exact (hp.2.1 u hu).trans (by omega)

private theorem no_rising_of_le {t : Token} {p : Prefix} {w : Multiset ℕ}
    (h : ∀ a ∈ w, a ≤ t.1) : ¬ rising (t::p,w) := by
  rintro ⟨a,ha,hL⟩
  exact (not_lt_of_ge (h a ha)) (hL t (List.mem_cons_self ..))

private theorem suffix_raise {d d' : ℕ} {w : Multiset ℕ} (h : suffixOK d w) (hd : d<d') :
    suffixOK d' w :=
  ⟨fun a ha => (h.1 a ha).trans hd.le, fun hh => (not_le_of_gt hd) (h.1 _ hh.2)⟩

private theorem suffix_erase {d a : ℕ} {w : Multiset ℕ} (h : suffixOK d w) :
    suffixOK d (w.erase a) :=
  ⟨fun _ hv => h.1 _ (mem_of_mem_erase hv),
    fun hv => h.2 ⟨mem_of_mem_erase hv.1,mem_of_mem_erase hv.2⟩⟩

private theorem suffix_cons {d a : ℕ} {w : Multiset ℕ} (hd : 0<d) (ha : a≤d)
    (hw : ∀ b ∈ w, b ≤ a) (hn : ¬(a=d ∧ 0∈w)) :
    suffixOK d (a ::ₘ w) := by
  constructor
  · intro b hb
    rcases mem_cons.mp hb with rfl | hb
    · exact ha
    · exact (hw b hb).trans ha
  · rintro ⟨h₀, h₁⟩
    have hEq : a=d := by
      rcases mem_cons.mp h₁ with h | h
      · exact h.symm
      · exact le_antisymm ha (hw d h)
    apply hn
    exact ⟨hEq, (mem_cons.mp h₀).resolve_left (by omega)⟩

private theorem not_both_eq_max {d a : ℕ} {w : Multiset ℕ} (hv : suffixOK d w)
    (ha : a∈w) : ¬(a=d ∧ 0∈w.erase a) := by
  rintro ⟨rfl, h⟩
  exact hv.2 ⟨mem_of_mem_erase h,ha⟩

private theorem mate_rising {k : ℕ} {p : Prefix} {w : Multiset ℕ} (hr : rising (p,w)) :
    mate k (p,w) = ((largest p w hr,false)::p, w.erase (largest p w hr)) := by
  classical
  simp only [mate, dif_pos hr]

private theorem mate_single_drop {k a : ℕ} {p : Prefix} {w : Multiset ℕ}
    (hr : ¬ rising ((a,false)::p,w)) (h : ¬(a = flag k (used p) ∧ 0∈w)) :
    mate k ((a,false)::p,w) = (p,a ::ₘ w) := by
  classical
  simp only [mate, dif_neg hr, if_neg h]

private theorem mate_single_grow {k a : ℕ} {p : Prefix} {w : Multiset ℕ}
    (hr : ¬ rising ((a,false)::p,w)) (h : a = flag k (used p) ∧ 0∈w) :
    mate k ((a,false)::p,w) = ((a,true)::p,w.erase 0) := by
  classical
  simp only [mate, dif_neg hr, if_pos h]

private theorem mate_double_shrink {k a : ℕ} {p : Prefix} {w : Multiset ℕ}
    (hr : ¬ rising ((a,true)::p,w)) :
    mate k ((a,true)::p,w) = ((a,false)::p,0 ::ₘ w) := by
  classical
  simp only [mate, dif_neg hr]

private theorem largest_eq_of_bound {p : Prefix} {w : Multiset ℕ}
    (hr : rising (p,w)) {a : ℕ} (ha : a∈w) (hmax : ∀ b∈w, b≤a) :
    largest p w hr = a :=
  le_antisymm (hmax _ (largest_mem hr)) (le_largest hr ha)

private theorem flag_mono {k i j : ℕ} (h : i<j) : flag k i < flag k j := by
  unfold flag
  omega

set_option maxHeartbeats 500000 in
theorem mate_properties {k n : ℕ} (hk : 0<k) (hn : 0<n) {s : Hybrid}
    (hs : valid k n s) :
    valid k n (mate k s) ∧ mate k (mate k s) = s ∧ expt (mate k s) = expt s ∧
      ((mate k s).2.card + 1 = s.2.card ∨ (mate k s).2.card = s.2.card + 1) := by
  classical
  rcases s with ⟨p,w⟩
  have hp : prefixOK k p := hs.1
  have hw : suffixOK (flag k (used p)) w := hs.2.1
  have hsize : used p + w.card = n := hs.2.2
  by_cases hr : rising (p,w)
  · let a := largest p w hr
    have ha : a∈w := largest_mem hr
    have hmax : ∀ b∈w, b≤a := fun b hb => le_largest hr hb
    have hlt : ∀ t∈p, t.1<a := prefix_lt_largest hr
    have ha' : a≤flag k (used p) := hw.1 _ ha
    have hcs : (w.erase a).card + 1 = w.card := by
      have h := congrArg Multiset.card (Multiset.cons_erase ha)
      simpa only [Multiset.card_cons, Nat.add_comm] using h
    have hss : a + (w.erase a).sum = w.sum := by
      have h := congrArg Multiset.sum (Multiset.cons_erase ha)
      simpa only [Multiset.sum_cons] using h
    have hnr : ¬ rising ((a,false)::p,w.erase a) :=
      no_rising_of_le (fun b hb => hmax b (mem_of_mem_erase hb))
    have hnB : ¬(a=flag k (used p) ∧ 0∈w.erase a) := not_both_eq_max hw ha
    rw [mate_rising hr]
    change valid k n ((a,false)::p,w.erase a) ∧
      mate k ((a,false)::p,w.erase a) = (p,w) ∧
      expt ((a,false)::p,w.erase a) = expt (p,w) ∧
      ((w.erase a).card+1=w.card ∨ (w.erase a).card=w.card+1)
    refine ⟨⟨⟨hp,hlt,ha',by simp⟩,?_,?_⟩,?_,?_,Or.inl hcs⟩
    · exact suffix_raise (suffix_erase hw) (flag_mono (by
        change used p < 1 + used p; omega))
    · change (1+used p)+(w.erase a).card = n
      omega
    · rw [mate_single_drop hnr hnB, Multiset.cons_erase ha]
    · change (a+prefixWeight p)+(w.erase a).sum = prefixWeight p+w.sum
      omega
  · cases p with
    | nil =>
      have hw0 : w = 0 := by
        by_contra h
        obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero h
        exact hr ⟨a,ha,by simp⟩
      simp [hw0, used] at hsize
      omega
    | cons t p =>
      rcases t with ⟨a,b⟩
      have hle := no_rising_le hp hr
      rcases hp with ⟨hp,hlt,ha,hFlag⟩
      cases b
      · by_cases hc : a=flag k (used p) ∧ 0∈w
        · have hcs : (w.erase 0).card+1 = w.card := by
            have h := congrArg Multiset.card (Multiset.cons_erase hc.2)
            simpa only [Multiset.card_cons, Nat.add_comm] using h
          have hss : (w.erase 0).sum = w.sum := by
            have h := congrArg Multiset.sum (Multiset.cons_erase hc.2)
            simpa only [Multiset.sum_cons, zero_add] using h
          have hnR : ¬ rising ((a,true)::p,w.erase 0) :=
            no_rising_of_le (fun x hx => hle x (mem_of_mem_erase hx))
          rw [mate_single_grow hr hc]
          refine ⟨⟨⟨hp,hlt,ha,fun _ => hc.1⟩,?_,?_⟩,?_,?_,Or.inl hcs⟩
          · exact suffix_raise (suffix_erase hw) (flag_mono (by
              change 1+used p < 2+used p; omega))
          · change (2+used p)+(w.erase 0).card = n
            change (1+used p)+w.card = n at hsize
            omega
          · rw [mate_double_shrink hnR, Multiset.cons_erase hc.2]
          · simp only [expt, prefixWeight, hss]
        · have hf : 0<flag k (used p) := by unfold flag; omega
          have hR : rising (p,a ::ₘ w) := ⟨a,mem_cons_self _ _,hlt⟩
          have hm : largest p (a ::ₘ w) hR=a := largest_eq_of_bound hR
            (mem_cons_self _ _) (fun b hb => by
              rcases mem_cons.mp hb with rfl | hb
              · exact le_rfl
              · exact hle b hb)
          rw [mate_single_drop hr hc]
          refine ⟨⟨hp,suffix_cons hf ha hle hc,?_⟩,?_,?_,Or.inr (card_cons _ _)⟩
          · change used p + (a ::ₘ w).card = n
            rw [card_cons]
            change (1+used p)+w.card = n at hsize
            omega
          · rw [mate_rising hR, hm, erase_cons_head]
          · simp only [expt, prefixWeight, sum_cons]
            omega
      · have haF : a=flag k (used p) := hFlag rfl
        have hnR : ¬ rising ((a,false)::p,0 ::ₘ w) := by
          apply no_rising_of_le
          intro b hb
          rcases mem_cons.mp hb with rfl | hb
          · exact Nat.zero_le _
          · exact hle _ hb
        have hc : a=flag k (used p) ∧ 0∈(0 ::ₘ w) := ⟨haF,mem_cons_self _ _⟩
        have ha' : a < flag k (used ((a,false)::p)) := by
          rw [haF]
          exact flag_mono (by change used p < 1+used p; omega)
        have hle' : ∀ b ∈ 0 ::ₘ w, b≤a := by
          intro b hb
          rcases mem_cons.mp hb with rfl | hb
          · exact Nat.zero_le _
          · exact hle _ hb
        rw [mate_double_shrink hr]
        refine ⟨⟨⟨hp,hlt,ha,by simp⟩,⟨fun b hb => (hle' b hb).trans ha'.le,
          fun h => (not_le_of_gt ha') (hle' _ h.2)⟩,?_⟩,?_,?_,Or.inr (card_cons _ _)⟩
        · change (1+used p)+(0 ::ₘ w).card = n
          rw [card_cons]
          change (2+used p)+w.card = n at hsize
          omega
        · rw [mate_single_grow hnR hc, erase_cons_head]
        · simp only [expt, prefixWeight, sum_cons, zero_add]

end QH328013


namespace QH328013

open Polynomial
open scoped BigOperators
noncomputable section

def listEnum (A : Finset Token) : ℕ → Finset Prefix
  | 0 => {[]}
  | n+1 => (A ×ˢ listEnum A n).image (fun q => q.1::q.2)

theorem mem_listEnum {A : Finset Token} {n : ℕ} {p : Prefix} :
    p ∈ listEnum A n ↔ p.length = n ∧ (∀ a ∈ p, a ∈ A) := by
  induction n generalizing p with
  | zero => cases p <;> simp [listEnum]
  | succ n ih =>
    cases p with
    | nil => simp [listEnum]
    | cons t p =>
      constructor
      · intro h
        change t::p ∈ (A ×ˢ listEnum A n).image (fun q => q.1::q.2) at h
        obtain ⟨⟨u,q⟩, hmem, he⟩ := Finset.mem_image.mp h
        have hp := Finset.mem_product.mp hmem
        cases List.cons.inj he with
        | intro hq hq' =>
          change u=t at hq
          change q=p at hq'
          subst u
          subst q
          exact ⟨by simp [(ih.mp hp.2).1], fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hp.1
            · exact (ih.mp hp.2).2 a ha⟩
      · rintro ⟨hn,hmem⟩
        change t::p ∈ (A ×ˢ listEnum A n).image (fun q => q.1::q.2)
        refine Finset.mem_image.mpr ⟨(t,p), Finset.mem_product.mpr ⟨?_,?_⟩, rfl⟩
        · exact hmem t (List.mem_cons_self ..)
        · exact ih.mpr ⟨Nat.succ.inj hn, fun a ha => hmem a (List.mem_cons_of_mem _ ha)⟩

theorem length_le_used (p : Prefix) : p.length ≤ used p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have h : 1 ≤ tokenSize t := by unfold tokenSize; split <;> decide
    simp only [used,List.length_cons]
    omega

theorem labels_le_used {k : ℕ} {p : Prefix} (h : prefixOK k p) :
    ∀ a ∈ p, a.1 ≤ flag k (used p) := by
  cases p with
  | nil => simp
  | cons t p =>
    intro a ha
    have h' : t.1 ≤ flag k (used p) := h.2.2.1
    have ht : t.1 ≤ flag k (used (t::p)) := by
      unfold flag at h' ⊢
      simp only [used]
      omega
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ht
    · exact (h.2.1 a ha).le.trans ht

def prefixes (k n : ℕ) : Finset Prefix := by
  classical
  exact ((Finset.range (n+1)).biUnion
    (listEnum ((Finset.range (flag k n+1)) ×ˢ (Finset.univ : Finset Bool)))).filter
      (fun p => prefixOK k p ∧ used p = n)

theorem mem_prefixes {k n : ℕ} {p : Prefix} : p∈prefixes k n ↔ prefixOK k p ∧ used p=n := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨hp,hn⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p.length,?_,?_⟩,hp,hn⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hn ▸ length_le_used p))
    · apply mem_listEnum.mpr
      refine ⟨rfl, fun a ha => Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩⟩
      apply Finset.mem_range.mpr
      rw [← hn]
      exact Nat.lt_succ_of_le (labels_le_used hp a ha)

def prefixPoly (k n : ℕ) : ℚ[X] :=
  ∑ p ∈ prefixes k n, X ^ prefixWeight p

theorem prefixPoly_zero (k : ℕ) : prefixPoly k 0 = 1 := by
  have h : prefixes k 0 = {[]} := by
    ext p
    constructor
    · intro hp
      have h := length_le_used p
      rw [(mem_prefixes.mp hp).2] at h
      exact Finset.mem_singleton.mpr (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h))
    · intro hp
      rw [Finset.mem_singleton.mp hp]
      exact mem_prefixes.mpr ⟨trivial,rfl⟩
  simp [prefixPoly,h,prefixWeight]

theorem coeff_prefixPoly_nonneg (k n t : ℕ) : 0≤(prefixPoly k n).coeff t := by
  unfold prefixPoly
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg (fun p _ => by simp [Polynomial.coeff_X_pow]; split <;> norm_num)

def hybs (k n : ℕ) : Finset Hybrid :=
  (Finset.range (n+1)).biUnion
    fun j => prefixes k j ×ˢ words (flag k j) (n-j)

theorem mem_hybs {k n : ℕ} {s : Hybrid} : s ∈ hybs k n ↔ valid k n s := by
  constructor
  · intro hs
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hp,hw⟩ := Finset.mem_product.mp h
    obtain ⟨hp,hj'⟩ := mem_prefixes.mp hp
    obtain ⟨hc,hb,hf⟩ := mem_words.mp hw
    refine ⟨hp,?_,?_⟩
    · rw [hj']; exact ⟨hb,hf⟩
    · have hjl := Finset.mem_range.mp hj
      omega
  · intro hs
    refine Finset.mem_biUnion.mpr ⟨used s.1,?_,Finset.mem_product.mpr ⟨?_,?_⟩⟩
    · have he := hs.2.2
      exact Finset.mem_range.mpr (by omega)
    · exact mem_prefixes.mpr ⟨hs.1,rfl⟩
    · exact mem_words.mpr ⟨by have he := hs.2.2; omega,hs.2.1.1,hs.2.1.2⟩

def sWeight (s : Hybrid) : ℚ[X] := (-1) ^ s.2.card * X ^ expt s

theorem sWeight_mate {k n : ℕ} (hk : 0<k) (hn : 0<n) {s : Hybrid} (hs : valid k n s) :
    sWeight (mate k s) = -sWeight s := by
  obtain ⟨_,_,he,hc | hc⟩ := mate_properties hk hn hs
  · rw [sWeight,sWeight,he,← hc,pow_succ]
    ring
  · rw [sWeight,sWeight,he,hc,pow_succ]
    ring

theorem sum_hybs_zero {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    ∑ s ∈ hybs k n, sWeight s = 0 := by
  classical
  let f := sWeight
  let S := hybs k n
  have h (s : Hybrid) (hs : s∈S) := mate_properties hk hn (mem_hybs.mp hs)
  have hm (s : Hybrid) (hs : s∈S) : mate k s∈S := mem_hybs.mpr (h s hs).1
  have he : (∑ s ∈ S, f (mate k s)) = ∑ s ∈ S, f s := by
    apply Finset.sum_bij (fun s _ => mate k s)
    · exact hm
    · intro p hp q hq heq
      rw [← (h p hp).2.1, ← (h q hq).2.1, heq]
    · intro s hs
      exact ⟨mate k s,hm s hs,(h s hs).2.1⟩
    · intro s _
      rfl
  have hn' : (∑ s ∈ S, f (mate k s)) = -(∑ s ∈ S, f s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun s hs => sWeight_mate hk hn (mem_hybs.mp hs))
  have hh : (2:ℚ[X]) * (∑ s ∈ S, f s) = 0 := by
    rw [two_mul]
    calc
      _ = (∑ s ∈ S, f s) + ∑ s ∈ S, f (mate k s) := congrArg (_ + ·) he.symm
      _ = 0 := by rw [hn', add_neg_cancel]
  exact (mul_eq_zero.mp hh).resolve_left (by
    intro h
    have h' := congrArg (fun p : ℚ[X] => p.coeff 0) h
    norm_num at h')

end
end QH328013


namespace QH328013

open Polynomial
open scoped BigOperators

theorem sum_hybs_expand (k n : ℕ) :
    (∑ s ∈ hybs k n, sWeight s) =
      ∑ j ∈ Finset.range (n+1), (-1 : ℚ[X])^(n-j) * prefixPoly k j *
        wordPoly (flag k j) (n-j) := by
  classical
  unfold hybs
  have hd : Set.PairwiseDisjoint (↑(Finset.range (n+1)) : Set ℕ)
      (fun j => prefixes k j ×ˢ words (flag k j) (n-j)) := by
    intro j hj i hi hji
    apply Finset.disjoint_left.mpr
    intro s hsj hsi
    exact hji (((mem_prefixes.mp (Finset.mem_product.mp hsj).1).2).symm.trans
      ((mem_prefixes.mp (Finset.mem_product.mp hsi).1).2))
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_product]
  unfold prefixPoly wordPoly
  conv_rhs =>
    arg 1
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  unfold sWeight expt
  rw [(mem_words.mp hw).1, pow_add]
  ring

@[simp] theorem wordPoly_zero_for_flag (d : ℕ) : wordPoly d 0 = 1 := by
  have h : words d 0 = {0} := by
    ext w
    constructor
    · intro hw
      exact Finset.mem_singleton.mpr (Multiset.card_eq_zero.mp (mem_words.mp hw).1)
    · intro hw
      rw [Finset.mem_singleton.mp hw]
      exact mem_words.mpr (by simp)
  simp [wordPoly,h]

theorem prefixPoly_succ (k n : ℕ) (hk : 0 < k) :
    prefixPoly k (n+1) =
      ∑ j ∈ Finset.range (n+1), (-1 : ℚ[X])^(n-j) * prefixPoly k j *
        wordPoly (flag k j) (n+1-j) := by
  have h := sum_hybs_zero hk (Nat.succ_pos n)
  rw [sum_hybs_expand, Finset.sum_range_succ] at h
  simp only [Nat.sub_self, pow_zero, one_mul, wordPoly_zero_for_flag, mul_one] at h
  have hs : (∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ[X]) ^ (n + 1 - j) * prefixPoly k j * wordPoly (flag k j) (n + 1 - j)) =
      -(∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ[X]) ^ (n - j) * prefixPoly k j * wordPoly (flag k j) (n + 1 - j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    nth_rw 1 [show n+1-j = n-j+1 by omega]
    rw [pow_succ]
    ring
  rw [hs] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using h)

end QH328013


namespace QH328013
open Polynomial

theorem hess_det_eq_prefix (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (hessMat (QhEntry.entryP k) n).det = prefixPoly k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [prefixPoly_zero]
    | succ n =>
      rw [hess_det_succ (QhEntry.entryP k) (fun i j h => QhEntry.entryP_zero_of_lt h)
        (QhEntry.entryP_shift k), prefixPoly_succ k n (by omega)]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.val < n+1 := j.isLt
      rw [ih j.val hj, QhEntry.entryP_eq_wordPoly k n j.val hk hj.le]
      rfl

theorem coeff_nonneg_entryP (n k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    0 ≤ (Matrix.of (fun i j : Fin n => QhEntry.entryP k i.val j.val)).det.coeff t := by
  change 0 ≤ (hessMat (QhEntry.entryP k) n).det.coeff t
  rw [hess_det_eq_prefix k hk n]
  exact coeff_prefixPoly_nonneg k n t

end QH328013


namespace QHessReflect
open Polynomial
open scoped BigOperators

theorem reflect_finset_sum {α : Type} (s : Finset α) (N : ℕ) (f : α → ℚ[X]) :
    (∑ a ∈ s, f a).reflect N = ∑ a ∈ s, (f a).reflect N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_zero]
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, reflect_add, ih]

theorem reflect_finset_prod {α : Type} (s : Finset α) (d : α → ℕ) (f : α → ℚ[X])
    (hf : ∀ a ∈ s, (f a).natDegree ≤ d a) :
    (∏ a ∈ s, f a).reflect (∑ a ∈ s, d a) = ∏ a ∈ s, (f a).reflect (d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs (b : α) (hb : b ∈ s) := hf b (Finset.mem_insert_of_mem hb)
    have hl := (natDegree_prod_le s f).trans (Finset.sum_le_sum hfs)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [reflect_mul _ _ hfa hl, ih hfs]

theorem reflect_shift (p : ℚ[X]) (d e : ℕ) (h : p.natDegree ≤ d) :
    (X ^ e * p).reflect (d + e) = p.reflect d := by
  rw [add_comm d e, reflect_mul _ _ (natDegree_X_pow_le e) h, reflect_monomial]
  simp

theorem reflect_det {n : ℕ} (f : Fin n → Fin n → ℚ[X])
    (d e : Fin n → Fin n → ℕ) (V : Fin n → Fin n → Prop) (N : ℕ)
    (hf : ∀ i j, (f i j).natDegree ≤ d i j)
    (hbad : ∀ i j, ¬ V i j → f i j = 0)
    (hN : ∀ σ : Equiv.Perm (Fin n), (∀ j, V (σ j) j) →
      ∑ j, (d (σ j) j + e (σ j) j) = N) :
    ((Matrix.of fun i j => X ^ e i j * f i j).det).reflect N =
      (Matrix.of fun i j => (f i j).reflect (d i j)).det := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply, reflect_finset_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Polynomial.C_eq_intCast, reflect_C_mul]
  congr 1
  by_cases hv : ∀ j, V (σ j) j
  · rw [← hN σ hv, reflect_finset_prod]
    · exact Finset.prod_congr rfl (fun j _ => reflect_shift _ _ _ (hf _ _))
    · exact fun j _ => (natDegree_mul_le_of_le (natDegree_X_pow_le _) (hf _ _)).trans
        (Nat.add_comm _ _).le
  · push Not at hv
    obtain ⟨j, hj⟩ := hv
    have hzero := hbad (σ j) j hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hzero, mul_zero]), reflect_zero,
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hzero, reflect_zero])]

end QHessReflect


namespace QHessReflect
open Polynomial OMA.S_mo_328013
open scoped BigOperators

theorem two_choose2 (z : ℤ) : (↑(2 * choose2 z : ℕ) : ℤ) = z * (z - 1) := by
  have hp : 0 ≤ z * (z - 1) := by
    by_cases h : 1 ≤ z
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hd : (2 : ℤ) ∣ z * (z - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self z)
  simp only [choose2, Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg (Int.ediv_nonneg hp (by decide : (0:ℤ) ≤ 2))]
  exact Int.mul_ediv_cancel' hd

def width (k i j : ℕ) : ℕ := (i + 1 - j) * (2*j + k)
def shift (i j : ℕ) : ℕ := 2 * choose2 ((i : ℤ) - j)

theorem weight_split (k i j : ℕ) (h : j ≤ i + 1) :
    (↑(width k i j + shift i j) : ℤ) =
      ((i : ℤ)^2 + ((k : ℤ)-1)*i) - ((j : ℤ)^2 + ((k : ℤ)-1)*j) + (2*j + k) := by
  rw [Nat.cast_add]
  unfold width shift
  rw [two_choose2]
  push_cast [Nat.cast_sub h]
  ring

theorem perm_weight {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n))
    (h : ∀ j : Fin n, j.val ≤ (σ j).val + 1) :
    ∑ j : Fin n, (width k (σ j).val j.val + shift (σ j).val j.val) =
      ∑ j : Fin n, (2 * j.val + k) := by
  let φ (j : Fin n) : ℤ := (j.val : ℤ)^2 + ((k : ℤ)-1) * j.val
  let ψ (j : Fin n) : ℤ := 2 * (j.val : ℤ) + k
  have he : (∑ j : Fin n, (↑(width k (σ j).val j.val + shift (σ j).val j.val) : ℤ)) =
      ∑ j : Fin n, ψ j := by
    calc
      _ = ∑ j : Fin n, ((φ (σ j) - φ j) + ψ j) :=
        Finset.sum_congr rfl (fun j _ => weight_split _ _ _ (h j))
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ φ, sub_self, zero_add]
  dsimp [ψ] at he
  exact_mod_cast he

def complement (d : ℕ) (w : Multiset ℕ) : Multiset ℕ := w.map (d - ·)

theorem complement_bounded {d : ℕ} {w : Multiset ℕ} : ∀ a ∈ complement d w, a ≤ d := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
  omega

theorem complement_involution {d : ℕ} {w : Multiset ℕ} (h : ∀ a ∈ w, a ≤ d) :
    complement d (complement d w) = w := by
  induction w using Multiset.induction_on with
  | empty => rfl
  | cons a w ih =>
    have ha : a ≤ d := h _ (by simp)
    have hw (b : ℕ) (hb : b ∈ w) := h b (by simp [hb])
    have hh : d - (d - a) = a := by omega
    have ht := ih hw
    simp only [complement, Multiset.map_cons, hh] at ht ⊢
    rw [ht]

theorem complement_sum {d : ℕ} {w : Multiset ℕ} (h : ∀ a ∈ w, a ≤ d) :
    (complement d w).sum + w.sum = w.card * d := by
  induction w using Multiset.induction_on with
  | empty => simp [complement]
  | cons a w ih =>
    have ha : (d-a)+a=d := Nat.sub_add_cancel (h _ (by simp))
    have hw (b : ℕ) (hb : b ∈ w) := h b (by simp [hb])
    have hs := ih hw
    simp only [complement, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.succ_mul] at *
    omega

theorem complement_endpoints {d : ℕ} {w : Multiset ℕ} (h : ∀ a ∈ w, a ≤ d) :
    (0 ∈ complement d w ↔ d ∈ w) ∧ (d ∈ complement d w ↔ 0 ∈ w) := by
  constructor
  · constructor
    · intro hx
      obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp hx
      have hb := h a ha
      have : a = d := by omega
      simpa [this] using ha
    · intro hx
      exact Multiset.mem_map.mpr ⟨d, hx, by omega⟩
  · constructor
    · intro hx
      obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp hx
      have hb := h a ha
      have : a = 0 := by omega
      simpa [this] using ha
    · intro hx
      exact Multiset.mem_map.mpr ⟨0, hx, by omega⟩

end QHessReflect


namespace QHessReflect
open Polynomial OMA.S_mo_328013
open scoped BigOperators

theorem word_degree {s : Finset (Multiset ℕ)} {d m : ℕ}
    (hs : ∀ w ∈ s, w.card = m ∧ ∀ a ∈ w, a ≤ d) :
    (∑ w ∈ s, (X : ℚ[X]) ^ w.sum).natDegree ≤ m*d := by
  apply natDegree_sum_le_of_forall_le
  intro w hw
  obtain ⟨hcard,hbound⟩ := hs w hw
  have h := complement_sum hbound
  rw [hcard] at h
  exact (natDegree_X_pow_le _).trans (by omega)

theorem word_reflect {s : Finset (Multiset ℕ)} {d m : ℕ}
    (hs : ∀ w, w ∈ s ↔ w.card = m ∧ (∀ a ∈ w, a ≤ d) ∧ ¬ (0 ∈ w ∧ d ∈ w)) :
    (∑ w ∈ s, (X : ℚ[X]) ^ w.sum).reflect (m*d) = ∑ w ∈ s, X ^ w.sum := by
  have hmem (w : Multiset ℕ) (hw : w ∈ s) : complement d w ∈ s := by
    rcases (hs w).mp hw with ⟨hc,hb,hn⟩
    rw [hs, complement, Multiset.card_map]
    change w.card = m ∧ (∀ a ∈ complement d w, a ≤ d) ∧ ¬ (0 ∈ complement d w ∧ d ∈ complement d w)
    exact ⟨hc, complement_bounded, by rw [(complement_endpoints hb).1, (complement_endpoints hb).2]; exact fun h => hn h.symm⟩
  have hi (w : Multiset ℕ) (hw : w ∈ s) : complement d (complement d w) = w :=
    complement_involution ((hs w).mp hw).2.1
  rw [reflect_finset_sum]
  refine Finset.sum_nbij' (complement d) (complement d) hmem hmem hi hi ?_
  intro w hw
  obtain ⟨hcard,hbound,_⟩ := (hs w).mp hw
  have h := complement_sum hbound
  rw [hcard] at h
  rw [reflect_monomial, revAt_le (by omega : w.sum ≤ m*d)]
  congr 1
  omega

theorem entry_r2 (k i j : ℕ) :
    entry k 2 i j = (algebraMap ℚ[X] (RatFunc ℚ)) (X ^ shift i j) * entry k 0 i j := by
  simp [entry, shift, mul_assoc, mul_div_assoc]

theorem positive_r2 {n k : ℕ} (f : Fin n → Fin n → ℚ[X])
    (hf : ∀ i j, entry k 0 i.val j.val = (algebraMap ℚ[X] (RatFunc ℚ)) (f i j))
    (hdeg : ∀ i j, (f i j).natDegree ≤ width k i.val j.val)
    (hpal : ∀ i j, (f i j).reflect (width k i.val j.val) = f i j)
    (hzero : ∀ i j, ¬ j.val ≤ i.val + 1 → f i j = 0)
    (hpos : ∀ t, 0 ≤ (Matrix.of f).det.coeff t) :
    ∃ P : ℚ[X], (∀ t, 0 ≤ P.coeff t) ∧ b n k 2 = algebraMap ℚ[X] (RatFunc ℚ) P := by
  let N := ∑ j : Fin n, (2*j.val + k)
  let G : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j => X ^ shift i.val j.val * f i j
  have hr : G.det.reflect N = (Matrix.of f).det := by
    have hp := reflect_det f (fun i j => width k i.val j.val) (fun i j => shift i.val j.val)
      (fun i j => j.val ≤ i.val+1) N hdeg hzero (perm_weight k)
    change G.det.reflect N = _ at hp
    simpa only [hpal] using hp
  have he : G.det = (Matrix.of f).det.reflect N := by
    simpa only [reflect_reflect] using congrArg (Polynomial.reflect N) hr
  refine ⟨G.det, fun t => ?_, ?_⟩
  · rw [he, coeff_reflect]
    exact hpos _
  · unfold b
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [G, entry_r2, hf]

end QHessReflect


namespace QHessReflect
open Polynomial OMA.S_mo_328013

theorem positivity_both (positive0 : ∀ n k : ℕ, 1 ≤ k →
    ∀ t, 0 ≤ (Matrix.of (fun i j : Fin n => QhEntry.entryP k i.val j.val)).det.coeff t) :
    type_of% @OMA.S_mo_328013.main := by
  intro n k hk
  let f (i j : Fin n) := QhEntry.entryP k i.val j.val
  have hp : ∀ t, 0 ≤ (Matrix.of f).det.coeff t := positive0 n k hk
  refine ⟨⟨(Matrix.of f).det, hp, QhEntry.b_zero_eq_map_det n k hk⟩,
    positive_r2 f (fun i j => QhEntry.entry_zero_eq_map k i.val j.val hk) ?_ ?_ ?_ hp⟩
  · intro i j
    by_cases hj : (j : ℕ) ≤ i.val+1
    · rw [show f i j = QH328013.wordPoly (2*j.val+k) (i.val+1-j.val) from
        QhEntry.entryP_eq_wordPoly _ _ _ hk hj]
      unfold width QH328013.wordPoly
      exact word_degree (fun w hw => ⟨(QH328013.mem_words.mp hw).1,(QH328013.mem_words.mp hw).2.1⟩)
    · rw [show f i j = 0 from QhEntry.entryP_zero_of_lt (by omega)]
      simp
  · intro i j
    by_cases hj : (j : ℕ) ≤ i.val+1
    · rw [show f i j = QH328013.wordPoly (2*j.val+k) (i.val+1-j.val) from
        QhEntry.entryP_eq_wordPoly _ _ _ hk hj]
      unfold width QH328013.wordPoly
      exact word_reflect (fun _ => QH328013.mem_words)
    · rw [show f i j = 0 from QhEntry.entryP_zero_of_lt (by omega), reflect_zero]
  · exact fun i j hj => QhEntry.entryP_zero_of_lt (by omega)

end QHessReflect


theorem OMA.solution : type_of% @OMA.S_mo_328013.main :=
  QHessReflect.positivity_both QH328013.coeff_nonneg_entryP
