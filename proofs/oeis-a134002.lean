import OMAStatements.S_oeis_a134002
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic

/-!
Write N=n²+(n+5)². For n not divisible by 5, the Gaussian integer
n+i(n+5) is primitive. If N is composite this Gaussian integer factors
nontrivially; conjugating one factor gives an inequivalent representation
of N by two squares. Odd norm and primitivity exclude factors on a
diagonal or on an axis. An inequivalent representation must have difference
greater than 5, giving the two required positive summands by the sum and
difference of its coordinates. Multiples of 5 instead admit an explicit
second representation.
-/

namespace A134002Gaussian

private theorem norm_sq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private theorem prime_dvd_nat_factor {z : GaussianInt} (hz : Prime z) (N : ℕ)
    (hN : N ≠ 0) (hd : z ∣ (N : GaussianInt)) :
    ∃ p : ℕ, p.Prime ∧ z ∣ (p : GaussianInt) := by
  induction N using induction_on_primes with
  | zero => exact (hN rfl).elim
  | one => exact (hz.not_dvd_one (by simpa using hd)).elim
  | prime_mul p a pp ih =>
    rw [Nat.cast_mul] at hd
    rcases hz.dvd_mul.mp hd with h | h
    · exact ⟨p, pp, h⟩
    · exact ih (fun ha => hN (by simp [ha])) h

private theorem neither_axis {z a b : GaussianInt} (h : a*b=z)
    (hc : IsCoprime z.re z.im) (ha : ¬IsUnit a) :
    a.re ≠ 0 ∧ a.im ≠ 0 := by
  have hre := congrArg Zsqrtd.re h
  have him := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
  constructor
  · intro he
    have h₁ : a.im ∣ z.re := ⟨-b.im, by rw [← hre, he]; ring⟩
    have h₂ : a.im ∣ z.im := ⟨b.re, by rw [← him, he]; ring⟩
    have hu := hc.isUnit_of_dvd' h₁ h₂
    apply ha
    apply (Zsqrtd.isUnit_iff_norm_isUnit a).mpr
    simpa [norm_sq, he, pow_two] using hu.mul hu
  · intro he
    have h₁ : a.re ∣ z.re := ⟨b.re, by rw [← hre, he]; ring⟩
    have h₂ : a.re ∣ z.im := ⟨b.im, by rw [← him, he]; ring⟩
    have hu := hc.isUnit_of_dvd' h₁ h₂
    apply ha
    apply (Zsqrtd.isUnit_iff_norm_isUnit a).mpr
    simpa [norm_sq, he, pow_two] using hu.mul hu

private theorem odd_sum (n : ℕ) : ¬ (2 : ℤ) ∣ (n : ℤ)^2 + ((n : ℤ)+5)^2 := by
  have hmod : ((n : ℤ)^2 + ((n : ℤ)+5)^2) % 2 = 1 := by
    have sqmod (x : ℤ) : x ^ 2 % 2 = x % 2 := by
      have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rw [pow_two, Int.mul_emod]
      rcases h with h | h <;> rw [h] <;> decide
    rw [Int.add_emod, sqmod, sqmod, ← Int.add_emod]
    omega
  exact fun hd => by have := Int.emod_eq_zero_of_dvd hd; omega

theorem primitive_alternative {n : ℕ} (hn : 0 < n) (h5 : ¬ 5 ∣ n)
    (hN : ¬Nat.Prime (n^2+(n+5)^2)) :
    ∃ u v : ℕ, u^2+v^2=n^2+(n+5)^2 ∧ u ≠ n ∧ u ≠ n+5 := by
  let z : GaussianInt := ⟨n, (n : ℤ)+5⟩
  let N := n^2+(n+5)^2
  have hN1 : 1 < N := by dsimp [N]; nlinarith
  have hZ : z.norm = (N : ℤ) := by
    rw [norm_sq]
    simp [z,N]
  have hc5 : n.Coprime 5 :=
    Nat.coprime_comm.mp ((show Nat.Prime 5 from by decide).coprime_iff_not_dvd.mpr h5)
  have hc' : n.Coprime (n+5) := by simpa using hc5
  have hc : IsCoprime z.re z.im := by simpa [z] using hc'.isCoprime
  have hzn : ¬ IsUnit z := by
    intro hu
    have hu' := (Zsqrtd.norm_eq_one_iff' (d:=(-1 : ℤ)) (by decide) z).mpr hu
    rw [hZ] at hu'
    omega
  have hznot : ¬ Irreducible z := by
    intro hz
    have hp := irreducible_iff_prime.mp hz
    have hdiv : z ∣ (N : GaussianInt) := by
      refine ⟨star z, ?_⟩
      have hk := Zsqrtd.norm_eq_mul_conj z
      rw [hZ] at hk
      exact_mod_cast hk
    obtain ⟨p, hpp, w, hw⟩ := prime_dvd_nat_factor hp N (by omega) hdiv
    have hnorm := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, hZ] at hnorm
    have hnw : (z*w).norm.natAbs = N * w.norm.natAbs := by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, hZ, Int.natAbs_natCast]
    have hNp : N ∣ p^2 := by
      refine ⟨w.norm.natAbs, ?_⟩
      simp only [← hnw, ← hw, Zsqrtd.norm_natCast, Int.natAbs_mul,
        Int.natAbs_natCast, pow_two]
    obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow hpp).mp hNp
    have hj2 : j = 2 := by
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjc with rfl | rfl | rfl
      · simp at hj'; omega
      · exfalso
        rw [pow_one] at hj'
        exact hN (show Nat.Prime N from hj' ▸ hpp)
      · rfl
    have hP : N=p^2 := by simpa [hj2] using hj'
    have hw1 : w.norm = 1 := by
      rw [hP, Int.natCast_pow] at hnorm
      have hzero : (p : ℤ)^2*(w.norm-1)=0 := by
        linear_combination -hnorm
      rcases mul_eq_zero.mp hzero with hh | hh
      · have hpp' : (p:ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
        exact ((pow_ne_zero 2 hpp') hh).elim
      · omega
    obtain ⟨unit, hu⟩ := (Zsqrtd.norm_eq_one_iff' (d:=(-1 : ℤ)) (by decide) w).mp hw1
    have hpz : (p : GaussianInt) ∣ z := by
      refine ⟨↑unit⁻¹, ?_⟩
      rw [hw, ← hu, mul_assoc]
      simp
    obtain ⟨c,hc'⟩ := hpz
    have he := congrArg Zsqrtd.re hc'
    have hf := congrArg Zsqrtd.im hc'
    have he' : (p:ℤ) ∣ z.re := ⟨c.re, by simpa [Zsqrtd.re_mul] using he⟩
    have hf' : (p:ℤ) ∣ z.im := ⟨c.im, by simpa [Zsqrtd.im_mul] using hf⟩
    have hu2 := hc.isUnit_of_dvd' he' hf'
    have hp1 := Int.isUnit_iff_natAbs_eq.mp hu2
    have := hpp.two_le
    simp at hp1
    omega
  have hnot : ¬ ∀ a b : GaussianInt, z = a*b → IsUnit a ∨ IsUnit b :=
    fun h => hznot ⟨hzn,h⟩
  push Not at hnot
  obtain ⟨a,b,hab,ha,hb⟩ := hnot
  have hA := neither_axis hab.symm hc ha
  have hB := neither_axis (by rw [mul_comm]; exact hab.symm) hc hb
  let t := a * star b
  have hnm : a.norm*b.norm=(N:ℤ) := by rw [← Zsqrtd.norm_mul, ← hab, hZ]
  have ht : t.norm=(N:ℤ) := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hnm]
  have hod : ¬ (2:ℤ) ∣ (N:ℤ) := by simpa [N] using odd_sum n
  have hAd : a.re^2 ≠ a.im^2 := by
    intro h
    apply hod
    refine ⟨a.im^2*b.norm, ?_⟩
    rw [← hnm, norm_sq a, h]
    ring
  have hBd : b.re^2 ≠ b.im^2 := by
    intro h
    apply hod
    refine ⟨a.norm*b.im^2, ?_⟩
    rw [← hnm, norm_sq b, h]
    ring
  have hre : z.re = a.re*b.re-a.im*b.im := by
    rw [hab, Zsqrtd.re_mul]
    ring
  have him : z.im = a.re*b.im+a.im*b.re := by rw [hab, Zsqrtd.im_mul]
  have htre : t.re = a.re*b.re+a.im*b.im := by
    rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    ring
  have hne1 : t.re^2 ≠ z.re^2 := by
    rw [htre,hre]
    intro he
    have he0 : 4*(a.re*a.im*b.re*b.im)=0 := by linear_combination he
    exact (mul_ne_zero (by decide) (mul_ne_zero (mul_ne_zero (mul_ne_zero hA.1 hA.2) hB.1) hB.2)) he0
  have hne2 : t.re^2 ≠ z.im^2 := by
    rw [htre,him]
    intro he
    have he0 : (a.re^2-a.im^2)*(b.re^2-b.im^2)=0 := by linear_combination he
    exact (mul_ne_zero (sub_ne_zero.mpr hAd) (sub_ne_zero.mpr hBd)) he0
  refine ⟨t.re.natAbs,t.im.natAbs, ?_, ?_, ?_⟩
  · calc
      t.re.natAbs ^ 2 + t.im.natAbs ^ 2 = t.norm.natAbs := by
        rw [GaussianInt.natAbs_norm_eq, pow_two, pow_two]
      _ = N := by rw [ht, Int.natAbs_natCast]
      _ = _ := rfl
  · intro he
    apply hne1
    have hc := congrArg (fun x : ℕ => ((x*x : ℕ) : ℤ)) he
    change ((t.re.natAbs*t.re.natAbs : ℕ) : ℤ) = ((n*n : ℕ) : ℤ) at hc
    rw [Int.natAbs_mul_self] at hc
    simpa [z,pow_two] using hc
  · intro he
    apply hne2
    have hc := congrArg (fun x : ℕ => ((x*x : ℕ) : ℤ)) he
    change ((t.re.natAbs*t.re.natAbs : ℕ) : ℤ) = (((n+5)*(n+5) : ℕ) : ℤ) at hc
    rw [Int.natAbs_mul_self] at hc
    simpa [z,pow_two] using hc

end A134002Gaussian

namespace A134002Convert

def Decomp (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n*(n+5) = a*(a+5)+b*(b+5)

private theorem sq_mod_two (x : ℤ) : x^2 % 2 = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h <;> rw [h] <;> decide

private theorem add_sq_mod (x y : ℤ) : (x^2+y^2)%2 = (x+y)%2 := by
  rw [Int.add_emod (x^2) (y^2), Int.add_emod x y, sq_mod_two, sq_mod_two]

private theorem parities {n u v : ℤ} (h : u^2+v^2 = n^2+(n+5)^2) :
    (u+v)%2 = 1 ∧ (u-v)%2 = 1 := by
  have hs : (u+v)%2 = 1 := calc
    _ = (u^2+v^2)%2 := (add_sq_mod u v).symm
    _ = (n^2+(n+5)^2)%2 := congrArg (· % 2) h
    _ = (n+(n+5))%2 := add_sq_mod _ _
    _ = 1 := by omega
  exact ⟨hs,by omega⟩

private theorem diff_gt (n : ℕ) {u v : ℤ} (hn : 0 < n)
    (hv : 0 ≤ v) (huv : v ≤ u)
    (h : u^2+v^2 = (n:ℤ)^2+((n:ℤ)+5)^2)
    (hneq : ¬ (u = (n:ℤ)+5 ∧ v = n)) : 5 < u-v := by
  have ⟨hs,hd⟩ := parities h
  have hbase : (u+v)^2+(u-v)^2 = (2*(n:ℤ)+5)^2+25 := by nlinarith only [h]
  have hs0 : 0 ≤ u+v := by omega
  have hn0 : (1:ℤ) ≤ n := by omega
  by_contra! hh
  have casesD : u-v = 1 ∨ u-v = 3 ∨ u-v = 5 := by omega
  rcases casesD with he | he | he
  · rw [he] at hbase
    have hlo : (2*(n:ℤ)+5)^2 < (u+v)^2 := by nlinarith only [hbase]
    have hhi : (u+v)^2 < (2*(n:ℤ)+7)^2 := by nlinarith only [hbase, hn0]
    have h1 := (sq_lt_sq₀ (by omega) hs0).mp hlo
    have h2 := (sq_lt_sq₀ hs0 (by omega)).mp hhi
    omega
  · rw [he] at hbase
    have hlo : (2*(n:ℤ)+5)^2 < (u+v)^2 := by nlinarith only [hbase]
    have hhi : (u+v)^2 < (2*(n:ℤ)+7)^2 := by nlinarith only [hbase, hn0]
    have h1 := (sq_lt_sq₀ (by omega) hs0).mp hlo
    have h2 := (sq_lt_sq₀ hs0 (by omega)).mp hhi
    omega
  · rw [he] at hbase
    have hse : (u+v)^2 = (2*(n:ℤ)+5)^2 := by nlinarith only [hbase]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hse with he' | he'
    · exact hneq ⟨by omega,by omega⟩
    · omega

private theorem decomp_of_diff (n : ℕ) {u v : ℤ}
    (hv : 0 ≤ v) (hd : 5 < u-v)
    (h : u^2+v^2=(n:ℤ)^2+((n:ℤ)+5)^2) : Decomp n := by
  have ⟨hsmod,hdmod⟩ := parities h
  let A : ℤ := (u+v-5)/2
  let B : ℤ := (u-v-5)/2
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hs : 2*A+5 = u+v := by dsimp [A]; omega
  have hd' : 2*B+5 = u-v := by dsimp [B]; omega
  have he : (2*A+5)^2+(2*B+5)^2=(2*(n:ℤ)+5)^2+25 := by
    rw [hs,hd']
    nlinarith only [h]
  have heq : (n:ℤ)*((n:ℤ)+5) = A*(A+5)+B*(B+5) := by nlinarith only [he]
  refine ⟨A.toNat,B.toNat,by omega,by omega,?_⟩
  have hc : ((A.toNat:ℕ):ℤ) = A := Int.toNat_of_nonneg hA.le
  have hd : ((B.toNat:ℕ):ℤ) = B := Int.toNat_of_nonneg hB.le
  exact_mod_cast (show (n:ℤ)*((n:ℤ)+5) =
    (A.toNat:ℤ)*((A.toNat:ℤ)+5)+(B.toNat:ℤ)*((B.toNat:ℤ)+5) by rwa [hc,hd])

theorem decomp_of_sumSq {n u v : ℕ} (hn : 0 < n)
    (h : u^2+v^2=n^2+(n+5)^2) (h1 : u ≠ n) (h2 : u ≠ n+5) : Decomp n := by
  have H : (u:ℤ)^2+(v:ℤ)^2=(n:ℤ)^2+((n:ℤ)+5)^2 := by exact_mod_cast h
  by_cases hv : v ≤ u
  · have he : ¬ ((u:ℤ) = (n:ℤ)+5 ∧ (v:ℤ) = n) := by
      intro h'
      exact h2 (by exact_mod_cast h'.1)
    exact decomp_of_diff n (by omega) (diff_gt n hn (by omega) (by omega) H he) H
  · have H' : (v:ℤ)^2+(u:ℤ)^2=(n:ℤ)^2+((n:ℤ)+5)^2 := by rwa [add_comm ((v:ℤ)^2)]
    have he : ¬ ((v:ℤ) = (n:ℤ)+5 ∧ (u:ℤ) = n) := by
      intro h'
      exact h1 (by exact_mod_cast h'.2)
    exact decomp_of_diff n (by omega) (diff_gt n hn (by omega) (by omega) H' he) H'

theorem decomp_of_dvd_five {n : ℕ} (hn : 0 < n) (hd : 5 ∣ n) : Decomp n := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := by omega
  let u : ℤ := 7*(k:ℤ)+4
  let v : ℤ := |(k:ℤ)-3|
  have hv : 0 ≤ v := abs_nonneg _
  have hnorm : u^2+v^2=((5*k:ℕ):ℤ)^2+(((5*k:ℕ):ℤ)+5)^2 := by
    dsimp [u,v]
    by_cases h : (0:ℤ) ≤ (k:ℤ)-3
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_neg (by omega : (k:ℤ)-3 < 0)]
      ring
  have hdiff : 5 < u-v := by
    dsimp [u,v]
    by_cases h : (0:ℤ) ≤ (k:ℤ)-3
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_neg (by omega : (k:ℤ)-3 < 0)]
      omega
  exact decomp_of_diff _ hv hdiff hnorm

end A134002Convert

theorem OMA.solution : type_of% @OMA.S_oeis_a134002.main := by
  intro n hn hno
  by_contra hnp
  apply hno
  by_cases h5 : 5 ∣ n
  · exact A134002Convert.decomp_of_dvd_five hn h5
  · obtain ⟨u,v,h,h₁,h₂⟩ := A134002Gaussian.primitive_alternative hn h5 hnp
    exact A134002Convert.decomp_of_sumSq hn h h₁ h₂
