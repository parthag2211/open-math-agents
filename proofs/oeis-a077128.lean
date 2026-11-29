import OMAStatements.S_oeis_a077128
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.Group.Nat.Even

open Finset

namespace A077128Greedy
open OMA.S_oeis_a077128

lemma triangular_succ (n : ℕ) : triangular (n+1) = triangular n + (n+1) := by
  unfold triangular
  rw [show (n+1)*(n+1+1)=n*(n+1)+(n+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

lemma triangular_mono : Monotone triangular :=
  monotone_nat_of_le_succ fun n => by rw [triangular_succ]; omega

private lemma twice_triangular (n : ℕ) : 2 * triangular n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangular_succ,mul_add,ih]
    ring

lemma prime_above_eligible {n p : ℕ} (hp : p.Prime) (h : triangular n < p) :
    coprimeToBlock n p := by
  intro j hj
  refine hp.coprime_iff_not_dvd.mpr fun hdiv => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact h.not_ge ((Nat.le_of_dvd (by omega) hdiv).trans h₂)

private lemma interval_meets (t n p : ℕ) (hp : 0 < p) (hpn : p ≤ n) :
    ∃ q ∈ Icc (t+1) (t+n), p ∣ q := by
  refine ⟨(t/p+1)*p, mem_Icc.mpr ⟨?_,?_⟩, ⟨t/p+1,mul_comm _ _⟩⟩
  all_goals
    rw [add_mul,one_mul]
    have ht := Nat.mod_add_div t p
    have hmod := Nat.mod_lt t hp
    rw [mul_comm] at ht
    omega

lemma eligible_prime_factor_gt {n k p : ℕ} (hn : 0 < n) (hk : coprimeToBlock n k)
    (hp : p.Prime) (hpk : p ∣ k) : n < p := by
  by_contra! hle
  obtain ⟨q,hq,hpq⟩ := interval_meets (triangular (n-1)) n p hp.pos hle
  have htri := triangular_succ (n-1)
  have hidx : n-1+1=n := by omega
  rw [hidx] at htri
  have hqc := hk q (htri ▸ hq)
  have hg := Nat.dvd_gcd hpk hpq
  change Nat.gcd k q = 1 at hqc
  rw [hqc] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

private lemma a_step_eq {i : ℕ} (hi : 1 ≤ i) :
    a (i+1) = sInf {k : ℕ | a i < k ∧ coprimeToBlock (i+1) k} := by
  cases i with
  | zero => omega
  | succ i => rfl

private lemma step_nonempty (i : ℕ) :
    {k : ℕ | a i < k ∧ coprimeToBlock (i+1) k}.Nonempty := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (a i) (triangular (i+1)) + 1)
  refine ⟨p, ?_⟩
  have hmax : max (a i) (triangular (i+1)) < p := hp
  exact ⟨(le_max_left _ _).trans_lt hmax, prime_above_eligible hprime ((le_max_right _ _).trans_lt hmax)⟩

lemma a_step {i : ℕ} (hi : 1 ≤ i) : a i < a (i+1) ∧ coprimeToBlock (i+1) (a (i+1)) := by
  rw [a_step_eq hi]
  exact Nat.sInf_mem (step_nonempty i)

lemma a_step_le {i p : ℕ} (hi : 1 ≤ i) (hp : a i < p) (hP : coprimeToBlock (i+1) p) :
    a (i+1) ≤ p := by
  rw [a_step_eq hi]
  exact Nat.sInf_le ⟨hp,hP⟩

private lemma a_ge_two (i : ℕ) : 2 ≤ a i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases hi : i=0
    · subst i; exact le_rfl
    · exact ih.trans (a_step (by omega : 1 ≤ i)).1.le

lemma prime_of_upper {n : ℕ} (hn : 2 ≤ n) (hupper : a n < (n+1)^2) : (a n).Prime := by
  by_contra hp
  have hstep := a_step (i:=n-1) (by omega)
  rw [show n-1+1=n by omega] at hstep
  have h2 := a_ge_two n
  have hm : (a n).minFac.Prime := Nat.minFac_prime (by omega)
  have hbound := eligible_prime_factor_gt (by omega : 0 < n) hstep.2 hm (Nat.minFac_dvd _)
  have hsq := Nat.minFac_sq_le_self (show 0 < a n by omega) hp
  have h9 : (n+1)^2 ≤ (a n).minFac^2 := Nat.pow_le_pow_left (by omega) 2
  omega

def interval (N : ℕ) : Finset ℕ := (Ioc (triangular N) (2*triangular N)).filter Nat.Prime

lemma interval_card_below (N j : ℕ) (hN : 2 ≤ N) (hj : j+1 ≤ N) :
    ((interval N).filter (fun p => p < a (j+1))).card ≤ j := by
  induction j with
  | zero =>
    have htri : 3 ≤ triangular N := triangular_mono (show 2 ≤ N from hN)
    have hempty : ((interval N).filter (fun p => p < a (0+1))) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have ⟨hp1,hp2⟩ := mem_filter.mp hp
      have hp3 := (mem_Ioc.mp (mem_filter.mp hp1).1).1
      change p < 2 at hp2
      omega
    rw [hempty,card_empty]
  | succ j ih =>
    have hsub : ((interval N).filter (fun p => p < a (j+1+1))) ⊆
        insert (a (j+1)) ((interval N).filter (fun p => p < a (j+1))) := by
      intro p hp
      have ⟨hp1,hp2⟩ := mem_filter.mp hp
      have ⟨hp3,hp4⟩ := mem_filter.mp hp1
      rw [mem_insert,mem_filter]
      rcases lt_trichotomy p (a (j+1)) with hLt | hEq | hGt
      · exact Or.inr ⟨hp1,hLt⟩
      · exact Or.inl hEq
      · have htri : triangular (j+1+1) < p :=
          (triangular_mono (by omega : j+1+1 ≤ N)).trans_lt (mem_Ioc.mp hp3).1
        exact (hp2.not_ge (a_step_le (by omega) hGt (prime_above_eligible hp4 htri))).elim
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (ih (by omega)) 1))

lemma prime_of_interval_count {n : ℕ} (hn : 2 ≤ n) (hcount : n ≤ (interval n).card) :
    (a n).Prime := by
  apply prime_of_upper hn
  have hbelow : a n ≤ 2*triangular n := by
    by_contra! hv
    have he : (interval n).filter (fun p => p < a n) = interval n :=
      filter_eq_self.mpr (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).2.trans_lt hv)
    have hcard := interval_card_below n (n-1) hn (by omega)
    rw [show n-1+1=n by omega,he] at hcard
    omega
  rw [twice_triangular] at hbelow
  exact hbelow.trans_lt (by nlinarith)

end A077128Greedy

namespace A077128Greedy

open OMA.S_oeis_a077128

private def primeChain : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | n, v, p::ps => v < p ∧ triangular n < p ∧ p < (n+1)^2 ∧ p.Prime ∧ primeChain (n+1) p ps

private theorem primeChain_correct (k v : ℕ) (L : List ℕ) (hk : 1 ≤ k)
    (hkv : a k ≤ v) (hc : primeChain (k+1) v L) :
    ∀ i : ℕ, k < i → i ≤ k + L.length → (a i).Prime := by
  induction L generalizing k v with
  | nil => intro i h1 h2; simp at h2; omega
  | cons p ps ih =>
    rcases hc with ⟨hvp,htri,hcap,hprime,hrest⟩
    have hp := a_step_le hk (hkv.trans_lt hvp) (prime_above_eligible hprime htri)
    intro i hi1 hi2
    by_cases h : i=k+1
    · subst i
      exact prime_of_upper (by omega) (hp.trans_lt hcap)
    apply ih (k+1) p (by omega) hp hrest i (by omega)
    simp only [List.length_cons] at hi2
    omega


private def smallPrimes : List ℕ := [5, 7, 11, 17, 23, 29, 37, 47, 59, 67, 79, 97, 107, 127, 137, 157, 173, 191, 211, 233, 257, 277, 307, 331, 353, 379, 409, 439, 467, 499, 541, 563, 599, 631, 673, 709, 743, 787, 821, 863, 907, 947, 991, 1039, 1087, 1129, 1181, 1229, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1831, 1901, 1973, 2017, 2081, 2153, 2213, 2281, 2347, 2417, 2503, 2557, 2633, 2707, 2777, 2851, 2927, 3011, 3083, 3163, 3251, 3323, 3407, 3491, 3571, 3659, 3761, 3833, 3917, 4007, 4099, 4201, 4283, 4373, 4481, 4561, 4657, 4759, 4861, 4951, 5051, 5153, 5261, 5381, 5471, 5569, 5683, 5779, 5897, 6007, 6113, 6217, 6329, 6449, 6563, 6673, 6791, 6907, 7027, 7151, 7283, 7393, 7507, 7639, 7753, 7877, 8009, 8147]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private lemma certified_chain : primeChain 2 2 smallPrimes := by
  norm_num [smallPrimes, primeChain, triangular]

set_option maxRecDepth 15000 in
theorem prime_before_128 (n : ℕ) (hn : 1 ≤ n) (h : n < 128) : (a n).Prime := by
  by_cases h1 : n=1
  · subst n; decide
  apply primeChain_correct 1 2 smallPrimes (by decide) (by decide) certified_chain n (by omega)
  change n ≤ 127
  omega

end A077128Greedy

/- The estimate refines the splitting argument of Mathlib.NumberTheory.Bertrand
   (Patrick Stevens and Bolton Bailey, Apache-2.0) by retaining the upper interval. -/

namespace PrimeInterval077128

def interval (T : ℕ) : Finset ℕ := (Finset.Ioc T (2*T)).filter Nat.Prime

open Nat

theorem central_le (T : ℕ) (hT : 2 < T) :
    T.centralBinom ≤ (2*T) ^ (sqrt (2*T) + (interval T).card) * 4 ^ (2*T/3) := by
  have hpos : 0 < 2*T := by omega
  let f : ℕ → ℕ := fun p => p ^ T.centralBinom.factorization p
  let small := (Finset.range (2*T/3+1)).filter Nat.Prime
  let alls := (Finset.range (2*T+1)).filter Nat.Prime
  have hfact : T.centralBinom = ∏ p ∈ alls, f p := by
    refine T.prod_pow_factorization_centralBinom.symm.trans ?_
    symm
    change ∏ p ∈ (Finset.range (2*T+1)).filter Nat.Prime, f p =
      ∏ p ∈ Finset.range (2*T+1), f p
    exact Finset.prod_filter_of_ne fun p _ hf => by
      contrapose hf
      simp [f, Nat.factorization_eq_zero_of_not_prime _ hf]
  have hmid : ∏ p ∈ small, f p = ∏ p ∈ alls.filter (· ≤ T), f p := by
    apply Finset.prod_subset
    · intro p hp
      simp only [small, alls, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, hp.2⟩, by omega⟩
    · intro p hp hn
      simp only [small, alls, Finset.mem_filter, Finset.mem_range] at hp hn
      have hb : 2*T < 3*p := by
        by_contra! he
        exact hn ⟨by omega, hp.1.2⟩
      dsimp [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hT hp.2 hb,
        pow_zero]
  have hhi : alls.filter (fun p => ¬ p ≤ T) = interval T := by
    ext p
    simp only [alls, interval, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun hp => ⟨⟨by omega, by omega⟩, hp.1.2⟩,
      fun hp => ⟨⟨by omega, hp.2⟩, by omega⟩⟩
  have hsmall : ∏ p ∈ small, f p ≤ (2*T)^sqrt (2*T) * 4^(2*T/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not small (· ≤ sqrt (2*T))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*T)).trans ?_
      · exact pow_factorization_choose_le hpos
      have hc : (Finset.Icc 1 (sqrt (2*T))).card = sqrt (2*T) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ hpos ((Finset.card_le_card fun p hp => ?_).trans hc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*T/3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  have hlarge : ∏ p ∈ interval T, f p ≤ (2*T)^(interval T).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => (pow_factorization_choose_le hpos : f p ≤ 2*T)
  rw [hfact, ← Finset.prod_filter_mul_prod_filter_not alls (· ≤ T), ← hmid, hhi, pow_add]
  calc
    _ ≤ ((2*T)^sqrt (2*T) * 4^(2*T/3)) * (2*T)^(interval T).card := mul_le_mul' hsmall hlarge
    _ = _ := by ac_rfl

theorem count_of_size (T n : ℕ) (hT : 4 ≤ T)
    (hsize : (2*T) ^ (sqrt (2*T) + n) * 4^(2*T/3) ≤ 4^T) :
    n ≤ (interval T).card := by
  by_contra! h
  have hp : 1 ≤ 2*T := by omega
  have hb : sqrt (2*T) + (interval T).card + 1 ≤ sqrt (2*T) + n := by omega
  have : T * T.centralBinom ≤ 4^T := calc
    _ ≤ T * ((2*T) ^ (sqrt (2*T) + (interval T).card) * 4^(2*T/3)) :=
      Nat.mul_le_mul_left _ (central_le T (by omega))
    _ ≤ (2*T) ^ (sqrt (2*T) + (interval T).card + 1) * 4^(2*T/3) := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm ((2*T)^_)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := (Nat.mul_le_mul_right _ (pow_right_mono₀ hp hb)).trans hsize
  exact (Nat.four_pow_lt_mul_centralBinom T hT).not_ge this

end PrimeInterval077128

namespace PrimeInterval077128

private theorem mul_grow (x : ℕ) (hx : 32 ≤ x) :
    (x+8)*(x+9) ≤ 2*(x*(x+1)) := by
  have h1 : 4*(x+8) ≤ 5*x := by omega
  have h2 : 4*(x+9) ≤ 5*(x+1) := by omega
  have h3 : 16*((x+8)*(x+9)) ≤ 25*(x*(x+1)) := by
    convert Nat.mul_le_mul h1 h2 using 1 <;> ring
  have h4 := Nat.mul_le_mul_right (x*(x+1)) (show 25 ≤ 32 by decide)
  omega

private theorem dyadic_grow (q : ℕ) (hq : 16 ≤ q) :
    (8*q+7)*(8*q+8) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    calc
      (8*(q+1)+7)*(8*(q+1)+8) = ((8*q+7)+8)*((8*q+7)+9) := by ring
      _ ≤ 2*((8*q+7)*((8*q+7)+1)) := mul_grow _ (by omega)
      _ = ((8*q+7)*(8*q+8))*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem tri_size {n : ℕ} (hn : 128 ≤ n) :
    (2*(n*(n+1)/2)) ^ (Nat.sqrt (2*(n*(n+1)/2)) + n) *
      4^(2*(n*(n+1)/2)/3) ≤ 4^(n*(n+1)/2) := by
  let T := n*(n+1)/2
  change (2*T) ^ (Nat.sqrt (2*T) + n) * 4^(2*T/3) ≤ 4^T
  have hT : 2*T = n*(n+1) := by
    rcases Nat.even_mul_succ_self n with ⟨x,hx⟩
    dsimp [T]
    omega
  have hs : Nat.sqrt (2*T) ≤ n := by
    suffices Nat.sqrt (2*T) < n+1 by omega
    apply Nat.sqrt_lt'.mpr
    rw [hT, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hg : 2*T ≤ 2^(n/8) := by
    rw [hT]
    exact (Nat.mul_le_mul (by omega) (by omega)).trans (dyadic_grow (n/8) (by omega))
  have he : 3*((n/8)*(Nat.sqrt (2*T)+n)) ≤ 2*T := by
    calc
      3*((n/8)*(Nat.sqrt (2*T)+n)) ≤ 3*((n/8)*(n+n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _))
      _ = (6*(n/8))*n := by ring
      _ ≤ (n+1)*n := Nat.mul_le_mul_right _ (by omega)
      _ = 2*T := by rw [hT, Nat.mul_comm]
  have he' : (n/8)*(Nat.sqrt (2*T)+n) + 2*(2*T/3) ≤ 2*T := by omega
  calc
    _ ≤ (2^(n/8))^(Nat.sqrt (2*T)+n) * 4^(2*T/3) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg _)
    _ = 2^((n/8)*(Nat.sqrt (2*T)+n) + 2*(2*T/3)) := by
      conv_rhs => rw [pow_add, pow_mul, pow_mul]
      rfl
    _ ≤ 2^(2*T) := pow_right_mono₀ (by decide) he'
    _ = 4^T := by rw [pow_mul]; rfl

theorem count_tri {n : ℕ} (hn : 128 ≤ n) :
    n ≤ (interval (n*(n+1)/2)).card := by
  apply count_of_size _ _ _ (tri_size hn)
  have h := Nat.mul_le_mul_right (n+1) (show 8 ≤ n by omega)
  have h' := Nat.mul_le_mul_left 8 (show 1 ≤ n+1 by omega)
  omega

end PrimeInterval077128

namespace A077128Greedy

open OMA.S_oeis_a077128

theorem finish (hlarge : ∀ n : ℕ, 128 ≤ n → n ≤ (interval n).card) :
    ∀ n : ℕ, 1 ≤ n → (a n).Prime := by
  intro n hn
  by_cases hcut : 128 ≤ n
  · exact prime_of_interval_count (by omega) (hlarge n hcut)
  exact prime_before_128 n hn (by omega)

end A077128Greedy

theorem OMA.solution : type_of% @OMA.S_oeis_a077128.main := by
  apply A077128Greedy.finish
  intro n hn
  exact PrimeInterval077128.count_tri hn
