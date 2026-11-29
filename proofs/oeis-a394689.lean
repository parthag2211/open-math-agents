import OMAStatements.S_oeis_a394689
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
A late overlap with an omitted value must equal the incoming shared set.
Consequently its cardinality must strictly increase backwards until the cutoff;
this rules out recurrence of any prime factor of the omitted value.
There must be a recurrent prime: otherwise 2 is absent from the tail, and a
fresh candidate 2 times one of the current two smallest primes contradicts
the minimum-product bound for the next term. A recurrent prime forces all
primes to recur using the occurrences of mixed prime powers.
-/


namespace A394689Core
open Finset

def overlap (x y : ℕ) : Finset ℕ := x.primeFactors ∩ y.primeFactors

structure Run where
  f : ℕ → ℕ
  zero : f 0 = 1
  one : f 1 = 2
  pos : ∀ i, 0 < f i
  inj : Function.Injective f
  nonpow : ∀ i, ¬ IsPrimePow (f (i+2))
  step : ∀ i, (overlap (f (i+2)) (f (i+1))).Nonempty ∧
      overlap (f (i+2)) (f (i+1)) ≠ overlap (f (i+1)) (f i)
  greedy : ∀ i m, 0 < m → (∀ j < i+2, f j ≠ m) → ¬IsPrimePow m →
      (overlap m (f (i+1))).Nonempty →
      overlap m (f (i+1)) ≠ overlap (f (i+1)) (f i) →
      f (i+2) ≤ m

namespace Run

variable (R : Run)

def Recurrent (R : Run) (p : ℕ) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ p ∈ (R.f n).primeFactors

theorem notRecurrent {p : ℕ} (h : ¬ R.Recurrent p) :
    ∃ N, ∀ n, N ≤ n → p ∉ (R.f n).primeFactors := by
  unfold Recurrent at h
  push Not at h
  exact h

theorem eventuallyAvoid (s : Finset ℕ) (h : ∀ p ∈ s, ¬R.Recurrent p) :
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ s, p ∉ (R.f n).primeFactors := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨N,hN⟩ := R.notRecurrent (h p (mem_insert_self ..))
    obtain ⟨T,hT⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    refine ⟨max N T, fun n hn q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | hq
    · exact hN n ((le_max_left ..).trans hn)
    · exact hT n ((le_max_right ..).trans hn) q hq

theorem eventuallyLarge (m : ℕ) : ∃ N, ∀ i, N ≤ i → m < R.f i := by
  classical
  let S : Set ℕ := {i | R.f i ≤ m}
  have hfin : S.Finite := Set.Finite.of_finite_image
    ((Set.finite_Iic m).subset (by rintro _ ⟨i,hi,rfl⟩; exact hi)) R.inj.injOn
  obtain ⟨N,hN⟩ : ∃ N, ∀ i ∈ S, i ≤ N := by
    have h' := (not_congr (Set.infinite_iff_exists_gt (s:=S))).mp (show ¬ S.Infinite from not_not_intro hfin)
    push Not at h'
    exact h'
  exact ⟨N+1, fun i hi => by by_contra! hh; have := hN i hh; omega⟩

theorem omitted {m : ℕ} (hm : 0 < m) (hpow : ¬ IsPrimePow m)
    (hmiss : ∀ i, R.f i ≠ m) :
    ∃ N, ∀ i, N ≤ i → overlap m (R.f i) = ∅ := by
  classical
  obtain ⟨T,hT⟩ := R.eventuallyLarge m
  have hfix (i : ℕ) (hi : T ≤ i) (he : (overlap m (R.f (i+1))).Nonempty) :
      overlap m (R.f (i+1)) = overlap (R.f (i+1)) (R.f i) := by
    by_contra h
    exact (Nat.not_le.mpr (hT (i+2) (by omega)))
      (R.greedy i m hm (fun j _ => hmiss j) hpow he h)
  let Q (d : ℕ) := overlap m (R.f (T+1+d))
  have dec (d : ℕ) (hd : (Q (d+1)).Nonempty) : Q (d+1) ⊂ Q d := by
    have h1 : Q (d+1) = overlap (R.f (T+d+2)) (R.f (T+d+1)) := by
      have heq : T+1+(d+1) = T+d+1+1 := by omega
      have heq' : T+d+1+1 = T+d+2 := by omega
      change (overlap m (R.f (T+1+(d+1)))).Nonempty at hd
      rw [heq] at hd
      unfold Q
      rw [heq, ← heq']
      exact hfix (T+d+1) (by omega) hd
    have hsub : Q (d+1) ⊆ Q d := by
      intro p hp
      have hp' := mem_inter.mp (show p ∈ m.primeFactors ∩ (R.f (T+1+(d+1))).primeFactors from hp)
      rw [h1] at hp
      exact mem_inter.mpr ⟨hp'.1, by simpa only [Nat.add_right_comm T 1 d] using (mem_inter.mp hp).2⟩
    have he : (Q d).Nonempty := hd.mono hsub
    have h2 : Q d = overlap (R.f (T+d+1)) (R.f (T+d)) := by
      simpa only [Q, Nat.add_right_comm T 1 d] using hfix (T+d) (by omega)
        (by simpa only [Q, Nat.add_right_comm T 1 d] using he)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by rw [h1,h2]; exact (R.step (T+d)).2⟩
  have hcard : ∀ d, (Q d).Nonempty → d + (Q d).card ≤ m.primeFactors.card := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using card_le_card (show Q 0 ⊆ m.primeFactors from inter_subset_left)
    | succ d ih =>
      intro hd
      have hs := dec d hd
      have hc := card_lt_card hs
      have hb := ih (hd.mono hs.subset)
      omega
  refine ⟨T+1+m.primeFactors.card, fun i hi => ?_⟩
  let d := i - (T+1)
  have hi' : T+1+d=i := by dsimp [d]; omega
  by_contra hn
  have hh : (Q d).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    simpa only [Q, hi'] using hn
  have := hcard d hh
  have := card_pos.mpr hh
  omega

theorem appears_of_recurrent {m p : ℕ} (hm : 0 < m) (hpow : ¬IsPrimePow m)
    (hp : p ∈ m.primeFactors) (hR : R.Recurrent p) : ∃ i, R.f i = m := by
  by_contra! hh
  obtain ⟨N,hN⟩ := R.omitted hm hpow hh
  obtain ⟨n,hn,hp'⟩ := hR N
  have he : p ∈ overlap m (R.f n) := mem_inter.mpr ⟨hp,hp'⟩
  simp [hN n hn] at he

end Run

end A394689Core

namespace A394689Core.Run
open Finset

theorem someRecurrent (R : Run) : ∃ p, R.Recurrent p := by
  classical
  by_contra! hnever
  obtain ⟨N,hN⟩ := R.notRecurrent (hnever 2)
  let bad : Finset ℕ := insert 2 ((range N).biUnion (fun j => (R.f j).primeFactors))
  obtain ⟨T,hT⟩ := R.eventuallyAvoid bad (fun p _ => hnever p)
  let i := max T 1
  have hTi : T ≤ i := le_max_left ..
  have h1i : 1 ≤ i := le_max_right ..
  let S := (R.f (i+1)).primeFactors
  let U := (R.f (i+2)).primeFactors
  let C := overlap (R.f (i+1)) (R.f i)
  let D := overlap (R.f (i+2)) (R.f (i+1))
  have h2S : 2 ∉ S := hT (i+1) (by omega) 2 (mem_insert_self ..)
  have h2U : 2 ∉ U := hT (i+2) (by omega) 2 (mem_insert_self ..)
  have hUtwo : 2 ≤ R.f (i+2) := by
    have hpos := R.pos (i+2)
    have hne : R.f (i+2) ≠ 1 := by
      intro he
      have := R.inj (he.trans R.zero.symm)
      omega
    omega
  have hUtriv : U.Nontrivial :=
    (Nat.not_isPrimePow_iff_nontrivial_of_two_le hUtwo).mp (R.nonpow i)
  have hStwo : 2 ≤ R.f (i+1) := by
    have hpos := R.pos (i+1)
    have hne : R.f (i+1) ≠ 1 := by
      intro he
      have := R.inj (he.trans R.zero.symm)
      omega
    omega
  have hSnp : ¬ IsPrimePow (R.f (i+1)) := by
    have e : i-1+2 = i+1 := by omega
    rw [← e]
    exact R.nonpow (i-1)
  have hStriv : S.Nontrivial := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hStwo).mp hSnp
  let q := S.min' hStriv.nonempty
  have hq : q ∈ S := min'_mem ..
  have hsEr : (S.erase q).Nonempty := (erase_nonempty hq).mpr hStriv
  let p := (S.erase q).min' hsEr
  have hpEr : p ∈ S.erase q := min'_mem ..
  have hp : p ∈ S := mem_of_mem_erase hpEr
  have hminq (r : ℕ) (hr : r ∈ S) : q ≤ r := min'_le _ _ hr
  have hminp (r : ℕ) (hr : r ∈ S) (hnq : r ≠ q) : p ≤ r :=
    min'_le _ _ (mem_erase.mpr ⟨hnq,hr⟩)
  have candidate (r : ℕ) (hr : r ∈ S) (hrC : {r} ≠ C) : R.f (i+2) ≤ 2*r := by
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by rintro rfl; exact h2S hr
    have hs : (2*r).primeFactors = {2,r} := by
      rw [Nat.primeFactors_mul (by decide) hrp.ne_zero, Nat.prime_two.primeFactors, hrp.primeFactors]
      ext s
      simp
    have hfresh (j : ℕ) (_ : j < i+2) (he : R.f j = 2*r) : False := by
      by_cases hjN : N ≤ j
      · exact hN j hjN (by simp [he,hs])
      · have hbad : r ∈ bad := mem_insert_of_mem (mem_biUnion.mpr
          ⟨j,mem_range.mpr (by omega),by simp [he,hs]⟩)
        exact hT (i+1) (by omega) r hbad hr
    have hnp : ¬IsPrimePow (2*r) := by
      rw [isPrimePow_iff_card_primeFactors_eq_one, hs, Finset.card_pair (Ne.symm hr2)]
      decide
    have hsingle : overlap (2*r) (R.f (i+1)) = {r} := by
      change (2*r).primeFactors ∩ S = {r}
      rw [hs]
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl|rfl,h⟩
        · exact (h2S h).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl,hr⟩
    apply R.greedy i (2*r) (Nat.mul_pos (by decide) hrp.pos) hfresh hnp
    · rw [hsingle]; exact singleton_nonempty _
    · rw [hsingle]; exact hrC
  have lower (r : ℕ) (hr : r ∈ D) : 3*r ≤ R.f (i+2) := by
    have hru : r ∈ U := (mem_inter.mp hr).1
    obtain ⟨s,hs⟩ := (erase_nonempty hru).mpr hUtriv
    rcases mem_erase.mp hs with ⟨hne,hs'⟩
    have hsp := Nat.prime_of_mem_primeFactors hs'
    have hrp := Nat.prime_of_mem_primeFactors hru
    have hdvd : ¬r ∣ s := by
      intro hd
      rcases (Nat.dvd_prime hsp).mp hd with h|h
      · exact hrp.ne_one h
      · exact hne h.symm
    have hrds := (hrp.coprime_iff_not_dvd.mpr hdvd).mul_dvd_of_dvd_of_dvd
      (Nat.mem_primeFactors.mp hru).2.1 (Nat.mem_primeFactors.mp hs').2.1
    have hs2 : 3 ≤ s := by
      have := hsp.two_le
      have hsne : s ≠ 2 := fun he => h2U (he ▸ hs')
      omega
    calc
      3*r ≤ s*r := Nat.mul_le_mul_right r hs2
      _ = r*s := Nat.mul_comm ..
      _ ≤ R.f (i+2) := Nat.le_of_dvd (R.pos _) hrds
  have hD := R.step i
  change D.Nonempty ∧ D ≠ C at hD
  by_cases hcase : {q} = C
  · have hneq : p ≠ q := (mem_erase.mp hpEr).1
    have hpc : {p} ≠ C := by simpa [← hcase] using hneq
    have hub := candidate p hp hpc
    have herr : D ⊆ {q} := by
      intro r hr
      rw [mem_singleton]
      by_contra hnq
      have hpr := hminp r (mem_inter.mp hr).2 hnq
      have hl := lower r hr
      have hp2 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      omega
    obtain ⟨r,hr⟩ := hD.1
    have hrq := mem_singleton.mp (herr hr)
    exact hD.2 (Subset.antisymm herr (by rw [← hrq]; exact singleton_subset_iff.mpr hr) |>.trans hcase)
  · have hub := candidate q hq hcase
    obtain ⟨r,hr⟩ := hD.1
    have hqr := hminq r (mem_inter.mp hr).2
    have hl := lower r hr
    have hq2 : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
    omega

end A394689Core.Run

namespace A394689Propagate

theorem mixed_factors {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r) (e : ℕ) :
    (q ^ (e+1) * r).primeFactors = {q,r} := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_pow_succ, hq.primeFactors, hr.primeFactors]
  ext p
  simp

theorem mixed_not_prime_power {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hqr : q ≠ r) (e : ℕ) :
    ¬ IsPrimePow (q ^ (e+1) * r) := by
  rw [isPrimePow_iff_card_primeFactors_eq_one, mixed_factors hq hr, Finset.card_insert_of_notMem]
  · simp
  · simpa using hqr

end A394689Propagate

namespace A394689Core.Run

open A394689Propagate

theorem recurrent_of_recurrent (R : Run) {q r : ℕ}
    (hqRec : R.Recurrent q) (hr : Nat.Prime r) : R.Recurrent r := by
  obtain ⟨i,_,hi⟩ := hqRec 0
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hi
  by_cases hqr : q = r
  · simpa [← hqr] using hqRec
  intro N
  let M := (Finset.range N).sup R.f
  let m := q^(M+1) * r
  have hmp : 0 < m := Nat.mul_pos (Nat.pow_pos hq.pos) hr.pos
  have hnp : ¬ IsPrimePow m := mixed_not_prime_power hq hr hqr M
  have hqmem : q ∈ m.primeFactors := by simp [m,mixed_factors hq hr]
  obtain ⟨j,hj⟩ := R.appears_of_recurrent hmp hnp hqmem hqRec
  have hmM : M < m := by
    have h₁ : M+1 < q^(M+1) := Nat.lt_pow_self hq.one_lt
    have h₂ : q^(M+1) ≤ m := by
      dsimp [m]
      calc
        q^(M+1) = q^(M+1) * 1 := by simp
        _ ≤ q^(M+1) * r := Nat.mul_le_mul_left _ hr.pos
    omega
  refine ⟨j, ?_, ?_⟩
  · by_contra hn
    have hle : R.f j ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega
  · rw [hj,show m = q^(M+1)*r from rfl,mixed_factors hq hr]
    simp

theorem surj_of_some_recurrent (R : Run) (hR : ∃ p, R.Recurrent p) :
    ∀ m, 0 < m → ¬ IsPrimePow m → ∃ i, R.f i = m := by
  rintro m hm hpow
  by_cases he : m = 1
  · exact ⟨0,R.zero.trans he.symm⟩
  obtain ⟨r,hr⟩ : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨q,hq⟩ := hR
  exact R.appears_of_recurrent hm hpow hr (R.recurrent_of_recurrent hq (Nat.prime_of_mem_primeFactors hr))

end A394689Core.Run

namespace A394689Bridge
open OMA.S_oeis_a394689

noncomputable def f (i : ℕ) : ℕ := a (i+1)

theorem f_zero : f 0 = 1 := by simp [f, a]
theorem f_one : f 1 = 2 := by simp [f, a, terms]

private theorem f_succ (i : ℕ) : f (i+1) = (terms i).headD 0 := by
  have h0 : i+1+1 ≠ 0 := by omega
  have h1 : i+1+1 ≠ 1 := by omega
  have hi : i+1+1-2 = i := by omega
  simp only [f, a, h0, h1, hi, if_false]

private theorem f_next (i : ℕ) : f (i+2) = next (terms i) := by
  rw [show i+2 = (i+1)+1 from rfl, f_succ, terms, List.headD_cons]

private theorem head_terms (i : ℕ) :
    (terms i).getD 0 0 = f (i+1) ∧ (terms i).getD 1 0 = f i := by
  refine ⟨by rw [f_succ, List.headD_eq_getD], ?_⟩
  cases i with
  | zero => simp [terms, f_zero]
  | succ i =>
    rw [terms, List.getD_cons_succ, ← List.headD_eq_getD, ← f_succ]

private theorem mem_terms {j i : ℕ} (hj : j < i+2) : f j ∈ terms i := by
  induction i with
  | zero =>
    have hh : j = 0 ∨ j = 1 := by omega
    rcases hh with rfl | rfl <;> simp [terms, f_zero, f_one]
  | succ i ih =>
    rw [terms, List.mem_cons]
    by_cases h : j = i+2
    · subst j
      exact Or.inl (f_next i)
    · exact Or.inr (ih (by omega))

private theorem idx_of_mem {m i : ℕ} (hm : m ∈ terms i) :
    ∃ j < i+2, f j = m := by
  induction i with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨1, by decide, f_one⟩
    · exact ⟨0, by decide, f_zero⟩
  | succ i ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨i+2, by omega, f_next i⟩
    · obtain ⟨j,hj,he⟩ := ih hm
      exact ⟨j,by omega,he⟩

private def allowed (l : List ℕ) : Set ℕ :=
  {k : ℕ | 0 < k ∧ k ∉ l ∧ ¬ IsPrimePow k ∧ 1 < Nat.gcd k (l.getD 0 0) ∧
    shared k (l.getD 0 0) ≠ shared (l.getD 0 0) (l.getD 1 0)}

private theorem mem_le_sum {m : ℕ} {l : List ℕ} (hm : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    rw [List.mem_cons] at hm
    rw [List.sum_cons]
    rcases hm with rfl | hm
    · omega
    · have h := ih hm
      omega

private theorem allowed_nonempty (l : List ℕ)
    (h : ∃ p ∈ (l.getD 0 0).primeFactors,
      ({p} : Finset ℕ) ≠ shared (l.getD 0 0) (l.getD 1 0)) :
    (allowed l).Nonempty := by
  obtain ⟨p,hp,hpchange⟩ := h
  let x := l.getD 0 0
  change p ∈ x.primeFactors at hp
  obtain ⟨q,hqsize,hq⟩ := Nat.exists_infinite_primes (x+l.sum+1)
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hx : x ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hqnot : q ∉ x.primeFactors := by
    intro hqx
    have := Nat.le_of_mem_primeFactors hqx
    omega
  have hpq : p ≠ q := by intro he; exact hqnot (he ▸ hp)
  have hmpos : 0 < p*q := Nat.mul_pos hpprime.pos hq.pos
  have hmfac : (p*q).primeFactors = {p} ∪ {q} := by
    rw [Nat.primeFactors_mul hpprime.ne_zero hq.ne_zero, hpprime.primeFactors, hq.primeFactors]
  have hmchange : shared (p*q) x = {p} := by
    rw [shared, Nat.primeFactors_gcd hmpos.ne' hx, hmfac]
    ext r
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hr,hrx⟩
      rcases hr with rfl | rfl
      · rfl
      · exact (hqnot hrx).elim
    · rintro rfl
      exact ⟨Or.inl rfl,hp⟩
  refine ⟨p*q,hmpos,?_,?_,?_,hmchange.trans_ne hpchange⟩
  · intro hm
    have hmle := mem_le_sum hm
    have hqle : q ≤ p*q := by
      simpa using Nat.mul_le_mul_right q hpprime.one_lt.le
    omega
  · apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le _).mpr
    · rw [hmfac]
      exact ⟨p,by simp,q,by simp,hpq⟩
    · have hqle : q ≤ p*q := by
        simpa using Nat.mul_le_mul_right q hpprime.one_lt.le
      exact hq.two_le.trans hqle
  · apply Nat.nonempty_primeFactors.mp
    change (shared (p*q) x).Nonempty
    rw [hmchange]
    exact ⟨p,Finset.mem_singleton_self p⟩

private theorem some_new_prime {x y : ℕ} (hx : 2 ≤ x) (hn : ¬ IsPrimePow x) :
    ∃ p ∈ x.primeFactors, ({p} : Finset ℕ) ≠ shared x y := by
  obtain ⟨p,hp,q,hq,hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hx).mp hn
  by_cases he : ({p} : Finset ℕ) = shared x y
  · refine ⟨q,hq,?_⟩
    rw [← he]
    exact fun h => hpq (Finset.singleton_injective h).symm
  · exact ⟨p,hp,he⟩

private theorem step_valid (i : ℕ) : next (terms i) ∈ allowed (terms i) := by
  induction i with
  | zero =>
      apply Nat.sInf_mem
      apply allowed_nonempty
      refine ⟨2, ?_, ?_⟩
      · exact Nat.prime_two.mem_primeFactors_self
      · change ({2} : Finset ℕ) ≠ shared 2 1
        simp [shared]
  | succ i ih =>
      apply Nat.sInf_mem
      apply allowed_nonempty
      apply some_new_prime
      · rcases ih with ⟨hp,_,_,hg,_⟩
        have h := Nat.le_of_dvd hp (Nat.gcd_dvd_left (next (terms i)) ((terms i).getD 0 0))
        rw [terms, List.getD_cons_zero]
        omega
      · rw [terms, List.getD_cons_zero]
        exact ih.2.2.1

theorem f_pos (i : ℕ) : 0 < f i := by
  match i with
  | 0 => rw [f_zero]; decide
  | 1 => rw [f_one]; decide
  | i+2 => rw [f_next]; exact (step_valid i).1

theorem f_nonpow (i : ℕ) : ¬ IsPrimePow (f (i+2)) := by
  rw [f_next]
  exact (step_valid i).2.2.1

theorem f_overlap (i : ℕ) :
    1 < Nat.gcd (f (i+2)) (f (i+1)) ∧
    shared (f (i+2)) (f (i+1)) ≠ shared (f (i+1)) (f i) := by
  rw [f_next, ← (head_terms i).1, ← (head_terms i).2]
  exact (step_valid i).2.2.2

theorem f_min (i m : ℕ) (hpos : 0 < m) (hfresh : ∀ j < i+2, f j ≠ m)
    (hnpp : ¬ IsPrimePow m) (hg : 1 < Nat.gcd m (f (i+1)))
    (hchg : shared m (f (i+1)) ≠ shared (f (i+1)) (f i)) :
    f (i+2) ≤ m := by
  rw [f_next]
  apply Nat.sInf_le
  rw [← (head_terms i).1] at hg hchg
  rw [← (head_terms i).2] at hchg
  refine ⟨hpos,?_,hnpp,hg,hchg⟩
  intro hm
  obtain ⟨j,hj,he⟩ := idx_of_mem hm
  exact hfresh j hj he

private theorem f_ne_of_lt {i j : ℕ} (h : i < j) : f i ≠ f j := by
  match j with
  | 0 => omega
  | 1 =>
      have hi : i = 0 := by omega
      rw [hi, f_zero, f_one]
      decide
  | j+2 =>
      intro he
      exact (step_valid j).2.1 (f_next j ▸ he ▸ mem_terms h)

theorem f_injective : Function.Injective f := by
  intro i j h
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (f_ne_of_lt hlt h).elim
  · exact he
  · exact (f_ne_of_lt hgt h.symm).elim

theorem f_overlap_finset (i : ℕ) :
    ((f (i+2)).primeFactors ∩ (f (i+1)).primeFactors).Nonempty ∧
    (f (i+2)).primeFactors ∩ (f (i+1)).primeFactors ≠
      (f (i+1)).primeFactors ∩ (f i).primeFactors := by
  have h := f_overlap i
  have hp (j : ℕ) : f j ≠ 0 := (f_pos j).ne'
  constructor
  · rw [← Nat.primeFactors_gcd (hp _) (hp _)]
    exact Nat.nonempty_primeFactors.mpr h.1
  · simpa only [shared, Nat.primeFactors_gcd (hp _) (hp _)] using h.2

theorem f_min_finset (i m : ℕ) (hpos : 0 < m) (hfresh : ∀ j < i+2, f j ≠ m)
    (hnpp : ¬ IsPrimePow m)
    (hg : (m.primeFactors ∩ (f (i+1)).primeFactors).Nonempty)
    (hchg : m.primeFactors ∩ (f (i+1)).primeFactors ≠
       (f (i+1)).primeFactors ∩ (f i).primeFactors) :
    f (i+2) ≤ m := by
  have hp (j : ℕ) : f j ≠ 0 := (f_pos j).ne'
  apply f_min i m hpos hfresh hnpp
  · apply Nat.nonempty_primeFactors.mp
    rw [Nat.primeFactors_gcd hpos.ne' (hp _)]
    exact hg
  · simpa only [shared, Nat.primeFactors_gcd hpos.ne' (hp _),
      Nat.primeFactors_gcd (hp _) (hp _)] using hchg

end A394689Bridge

namespace OMA

private noncomputable def a394689Run : A394689Core.Run where
  f := A394689Bridge.f
  zero := A394689Bridge.f_zero
  one := A394689Bridge.f_one
  pos := A394689Bridge.f_pos
  inj := A394689Bridge.f_injective
  nonpow := A394689Bridge.f_nonpow
  step := A394689Bridge.f_overlap_finset
  greedy := A394689Bridge.f_min_finset

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a394689.main := by
  intro m hm hp
  obtain ⟨i,hi⟩ := OMA.a394689Run.surj_of_some_recurrent OMA.a394689Run.someRecurrent m hm hp
  exact ⟨i+1, by omega, hi⟩
