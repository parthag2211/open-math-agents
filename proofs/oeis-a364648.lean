import OMAStatements.S_oeis_a364648
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
The two whole-Fibonacci clauses were previously proved by Trureturing
(https://www.trureturing.org/research/joshi-rust-fibonacci-map-first-start/).
The present proof rederives them, and establishes the halved-Fibonacci clauses.
Joshi--Rust, arXiv:2501.05830, gives the halved-step maximum lengths; the
least-start calculation here uses the alternating rotation windows and a
parity restriction on the integral Cassini coordinates of a near-half phase.
-/
namespace A364648Work

lemma fr_eq_of_range {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : Int.fract x = x := by
  have hf : ⌊x⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro hx0 hx1)
  rw [Int.fract, hf, Int.cast_zero, sub_zero]

lemma fr_eq_sub_one_of_range {x : ℝ} (hx0 : 1 ≤ x) (hx1 : x < 2) :
    Int.fract x = x - 1 := by
  have hf : ⌊x⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hx0, hx1⟩)
  rw [Int.fract, hf, Int.cast_one]

lemma fr_add (x y : ℝ) : Int.fract (Int.fract x + y) = Int.fract (x + y) := by
  rw [show Int.fract x + y = x + y - (⌊x⌋ : ℤ) by rw [Int.fract]; ring,
    Int.fract_sub_intCast]

/-- A pair of consecutive long-window letters has one of two permitted starting clusters. -/
lemma in_pair_iff (a δ x : ℝ) (ha : 0 ≤ a) (hd0 : 0 < δ) (hd1 : δ < 1) :
    ((a < x ∧ x < 1) ∧ (a < Int.fract (x + δ) ∧ Int.fract (x + δ) < 1)) ↔
      ((a < x ∧ x < 1 - δ) ∨ (a + (1 - δ) < x ∧ x < 1)) := by
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    by_cases h : x + δ < 1
    · left; constructor <;> linarith
    · have h' : Int.fract (x + δ) = x + δ - 1 := fr_eq_sub_one_of_range (by linarith) (by linarith)
      rw [h'] at hy0
      right; constructor <;> linarith
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · rw [fr_eq_of_range (x := x + δ) (by linarith) (by linarith)]
      constructor <;> constructor <;> linarith
    · rw [fr_eq_sub_one_of_range (x := x + δ) (by linarith) (by linarith)]
      constructor <;> constructor <;> linarith

/-- No run of two can lie in the complementary small window. -/
lemma no_short_pair (a δ x : ℝ) (_ha : 0 < a) (hdL : a ≤ δ) (hdR : δ ≤ 1 - a)
    (hx0 : 0 < x) (hx1 : x < a) : ¬ (Int.fract (x + δ) < a) := by
  rw [fr_eq_of_range (x := x + δ) (by linarith) (by linarith)]
  linarith

lemma pair_shift (a b e x : ℝ) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (heL : -a ≤ e) (heR : e ≤ a)
    (hx : (a < x ∧ x < b) ∨ (a + b < x ∧ x < 1))
    (hy : (a < Int.fract (x + e) ∧ Int.fract (x + e) < b) ∨
      (a + b < Int.fract (x + e) ∧ Int.fract (x + e) < 1)) :
    Int.fract (x + e) = x + e ∧ ((x < b) ↔ (Int.fract (x + e) < b)) := by
  have hxa : a < x := hx.elim And.left (fun h => by linarith [h.1])
  have hx1 : x < 1 := hx.elim (fun h => by linarith [h.2]) And.right
  have hr0 : 0 ≤ x + e := by linarith
  have hr1 : x + e < 1 := by
    by_contra! h
    have hF := fr_eq_sub_one_of_range h (by linarith : x + e < 2)
    rw [hF] at hy
    rcases hy with hy | hy <;> linarith [hy.1]
  rw [fr_eq_of_range hr0 hr1] at hy ⊢
  refine ⟨rfl, ?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> constructor <;> intro hX <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

/-- A run of an even number of long-window letters stays in one pair cluster. -/
lemma even_window (a δ : ℝ) (t : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (ha : 0 ≤ a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (heL : -a ≤ 2*δ-1) (heR : 2*δ-1 ≤ a)
    (ht : ∀ j, t (j+1) = Int.fract (t j + δ)) :
    (∀ j < 2*m, a < t j ∧ t j < 1) ↔
      ((a < t 0 ∧ t 0 < 1-δ ∧ a < t 0 + ((m-1 : ℕ) : ℝ)*(2*δ-1) ∧
          t 0 + ((m-1 : ℕ) : ℝ)*(2*δ-1) < 1-δ) ∨
       (a + (1-δ) < t 0 ∧ t 0 < 1 ∧ a + (1-δ) < t 0 + ((m-1 : ℕ) : ℝ)*(2*δ-1) ∧
          t 0 + ((m-1 : ℕ) : ℝ)*(2*δ-1) < 1)) := by
  let b := 1 - δ
  let e := 2 * δ - 1
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hstep : ∀ k, t (2*(k+1)) = Int.fract (t (2*k) + e) := by
    intro k
    rw [show 2*(k+1) = 2*k+1+1 by omega, ht (2*k+1), ht (2*k), fr_add]
    have h : t (2*k) + δ + δ = t (2*k) + e + (1 : ℤ) := by dsimp [e]; push_cast; ring
    rw [h, Int.fract_add_intCast]
  constructor
  · intro h
    have hp : ∀ k < m, (a < t (2*k) ∧ t (2*k) < b) ∨ (a + b < t (2*k) ∧ t (2*k) < 1) := by
      intro k hk
      apply (in_pair_iff a δ (t (2*k)) ha hδ0 hδ1).1
      rw [← ht]
      exact ⟨h _ (by omega), h _ (by omega)⟩
    have hh : ∀ k < m, t (2*k) = t 0 + (k : ℝ)*e ∧ (t (2*k) < b ↔ t 0 < b) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hK : k < m := by omega
        obtain ⟨hk1,hk2⟩ := ih hK
        have hC := hp (k+1) hk
        rw [hstep] at hC
        obtain ⟨hlin, hwhich⟩ := pair_shift a b e (t (2*k)) ha hb0 hb1 heL heR (hp k hK) hC
        rw [hstep, hlin]
        refine ⟨?_, ?_⟩
        · rw [hk1]; push_cast; ring
        · rw [← hlin, ← hwhich, hk2]
    have hk : m - 1 < m := by omega
    obtain ⟨hlin, hwhich⟩ := hh (m - 1) hk
    rcases hp 0 hm with h0 | h0
    · simp only [Nat.mul_zero] at h0
      rcases hp (m - 1) hk with h1 | h1
      · left; rw [hlin] at h1; exact ⟨h0.1,h0.2,h1.1,h1.2⟩
      · have := hwhich.mpr h0.2; linarith [h1.1]
    · simp only [Nat.mul_zero] at h0
      rcases hp (m - 1) hk with h1 | h1
      · have := hwhich.mp h1.2; linarith [h0.1]
      · right; rw [hlin] at h1; exact ⟨h0.1,h0.2,h1.1,h1.2⟩
  · intro h j hj
    have linear_in (l u : ℝ)
        (h1 : l < t 0) (h2 : t 0 < u)
        (h3 : l < t 0 + ((m-1 : ℕ) : ℝ)*e) (h4 : t 0 + ((m-1 : ℕ) : ℝ)*e < u)
        (k : ℕ) (hk : k < m) : l < t 0 + (k : ℝ)*e ∧ t 0 + (k : ℝ)*e < u := by
      have h0k : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have hKm : (k : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ m-1)
      by_cases he : 0 ≤ e
      · constructor <;> linarith [mul_nonneg h0k he, mul_le_mul_of_nonneg_right hKm he]
      · have he' : e ≤ 0 := by linarith
        constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos h0k he', mul_le_mul_of_nonpos_right hKm he']
    have hpred : ∀ k < m,
        (a < t 0 + (k : ℝ)*e ∧ t 0 + (k : ℝ)*e < b) ∨
        (a+b < t 0 + (k : ℝ)*e ∧ t 0 + (k : ℝ)*e < 1) := by
      intro k hk
      rcases h with h | h
      · exact Or.inl (linear_in a b h.1 h.2.1 h.2.2.1 h.2.2.2 k hk)
      · exact Or.inr (linear_in (a+b) 1 h.1 h.2.1 h.2.2.1 h.2.2.2 k hk)
    have hlin : ∀ k < m, t (2*k) = t 0 + (k : ℝ)*e := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hstep, ih (by omega)]
        have h0 : t 0 + (k : ℝ)*e + e = t 0 + ((k+1 : ℕ) : ℝ)*e := by push_cast; ring
        rw [h0]
        rcases hpred (k+1) hk with hX | hX <;>
          rw [fr_eq_of_range (by linarith [hX.1]) (by linarith [hX.2])]
    let k := j / 2
    have hk : k < m := by dsimp [k]; omega
    have hp := hpred k hk
    rw [← hlin k hk] at hp
    obtain ⟨h1, h2⟩ := (in_pair_iff a δ (t (2*k)) ha hδ0 hδ1).2 hp
    rw [← ht] at h2
    have hjk : j = 2*k ∨ j = 2*k+1 := by dsimp [k]; omega
    rcases hjk with heq | heq
    · rw [heq]; exact h1
    · rw [heq]; exact h2


lemma even_fr (δ : ℝ) (t : ℕ → ℝ) (h0 : 0 ≤ t 0) (h1 : t 0 < 1)
    (ht : ∀ j, t (j+1) = Int.fract (t j + δ)) (k : ℕ) :
    t (2*k) = Int.fract (t 0 + (k : ℝ)*(2*δ-1)) := by
  induction k with
  | zero => simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero, fr_eq_of_range h0 h1]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, ht (2*k+1), ht (2*k), ih, fr_add, add_assoc (Int.fract _), fr_add, ← add_assoc]
    have h : t 0 + (k : ℝ)*(2*δ-1) + δ + δ =
        t 0 + ((k+1 : ℕ) : ℝ)*(2*δ-1) + (1 : ℤ) := by push_cast; ring
    rw [h, Int.fract_add_intCast]

lemma maximal_neg (a δ ε : ℝ) (t : ℕ → ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (he0 : 0 < ε) (hea : ε ≤ a) (hδ : 2*δ-1 = -ε)
    (ht : ∀ j, t (j+1) = Int.fract (t j + δ))
    (hsh : δ-a ≤ (m : ℝ)*ε) :
    ((∀ j < 2*(m+1), a < t j ∧ t j < 1) ↔
      (a + (m : ℝ)*ε < t 0 ∧ t 0 < 1-δ)) ∧
    ¬ (∀ j < 2*(m+1)+1, a < t j ∧ t j < 1) := by
  have heWin := even_window a δ t (m+1) (by omega) ha hδ0 hδ1
    (by rw [hδ]; linarith) (by rw [hδ]; linarith) ht
  rw [Nat.add_sub_cancel, hδ] at heWin
  have hme0 := mul_nonneg (Nat.cast_nonneg m) he0.le
  have hW : (∀ j < 2*(m+1), a < t j ∧ t j < 1) ↔
      (a + (m : ℝ)*ε < t 0 ∧ t 0 < 1-δ) := by
    rw [heWin]
    constructor
    · rintro (⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩)
      · constructor <;> linarith
      · exfalso; linarith
    · rintro ⟨h1,h2⟩
      left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨hW, ?_⟩
  intro h
  obtain ⟨h1,h2⟩ := hW.mp fun j hj => h _ (by omega)
  obtain ⟨hA,hB⟩ := h (2*(m+1)) (by omega)
  rw [even_fr δ t (by linarith) (by linarith) ht, hδ] at hA
  push_cast at hA
  have hw0 : 0 ≤ t 0 + ((m : ℝ)+1)*(-ε) := by linarith
  have hw1 : t 0 + ((m : ℝ)+1)*(-ε) < 1 := by linarith
  rw [fr_eq_of_range hw0 hw1] at hA
  linarith

lemma maximal_pos (a δ ε : ℝ) (t : ℕ → ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (he0 : 0 < ε) (hea : ε ≤ a) (hδ : 2*δ-1 = ε)
    (ht : ∀ j, t (j+1) = Int.fract (t j + δ))
    (hsh : 1-δ-a ≤ (m : ℝ)*ε) :
    ((∀ j < 2*(m+1), a < t j ∧ t j < 1) ↔
      (a+1-δ < t 0 ∧ t 0 < 1-(m : ℝ)*ε)) ∧
    ¬ (∀ j < 2*(m+1)+1, a < t j ∧ t j < 1) := by
  have heWin := even_window a δ t (m+1) (by omega) ha hδ0 hδ1
    (by rw [hδ]; linarith) (by rw [hδ]; linarith) ht
  rw [Nat.add_sub_cancel, hδ] at heWin
  have hme0 := mul_nonneg (Nat.cast_nonneg m) he0.le
  have hW : (∀ j < 2*(m+1), a < t j ∧ t j < 1) ↔
      (a+1-δ < t 0 ∧ t 0 < 1-(m : ℝ)*ε) := by
    rw [heWin]
    constructor
    · rintro (⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩)
      · exfalso; linarith
      · constructor <;> linarith
    · rintro ⟨h1,h2⟩
      right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨hW, ?_⟩
  intro h
  obtain ⟨h1,h2⟩ := hW.mp fun j hj => h _ (by omega)
  obtain ⟨hA,hB⟩ := h (2*(m+1)) (by omega)
  rw [even_fr δ t (by linarith) (by linarith) ht, hδ] at hA
  push_cast at hA
  have hw0 : 1 ≤ t 0 + ((m : ℝ)+1)*ε := by linarith
  have hw1 : t 0 + ((m : ℝ)+1)*ε < 2 := by linarith [show a < 1 by linarith]
  rw [fr_eq_sub_one_of_range hw0 hw1] at hA
  linarith


noncomputable abbrev g : ℝ := Real.goldenRatio
noncomputable abbrev r : ℝ := Real.goldenRatio⁻¹

lemma g_pos : 0 < g := Real.goldenRatio_pos
lemma r_pos : 0 < r := inv_pos.mpr g_pos
lemma r_lt : r < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
lemma gr : g * r = 1 := mul_inv_cancel₀ g_pos.ne'
lemma g_eq : g = 1 + r := by
  change Real.goldenRatio = 1 + Real.goldenRatio⁻¹
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]
lemma r_sq : r^2 = 1-r := by nlinarith [gr, g_eq]
lemma r_cube : r^3 = 2*r-1 := by
  calc
    r^3 = r^2 * r := by ring
    _ = (1-r)*r := by rw [r_sq]
    _ = 2*r-1 := by nlinarith [r_sq]
lemma r_half : 1/2 < r := by nlinarith [pow_pos r_pos 3, r_cube]
lemma a_eq_g : r^2 = 2-g := by linarith [r_sq, g_eq]
lemma a_half : r^2 < 1/2 := by linarith [r_sq, r_half]
lemma a_span : r^2 + r^3/2 = 1/2 := by linarith [r_sq, r_cube]
lemma rpow_pos (n : ℕ) : 0 < r^n := pow_pos r_pos n
lemma rpow_lt {m n : ℕ} (h : m < n) : r^n < r^m := pow_lt_pow_right_of_lt_one₀ r_pos r_lt h
lemma rpow_le {m n : ℕ} (h : m ≤ n) : r^n ≤ r^m := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (rpow_lt h).le

noncomputable def phase (q : ℕ) : ℝ := Int.fract ((q : ℝ)*g)

lemma phase_add (i j : ℕ) : phase (i+j) = Int.fract (phase i + phase j) := by
  unfold phase
  rw [Nat.cast_add, add_mul]
  symm
  calc
    Int.fract (Int.fract ((i : ℝ)*g) + Int.fract ((j : ℝ)*g)) =
        Int.fract ((i : ℝ)*g + Int.fract ((j : ℝ)*g)) := fr_add _ _
    _ = Int.fract (Int.fract ((j : ℝ)*g) + (i : ℝ)*g) := by rw [add_comm]
    _ = Int.fract ((j : ℝ)*g + (i : ℝ)*g) := fr_add _ _
    _ = _ := by rw [add_comm]

lemma phase_lt (q : ℕ) : phase q < 1 := Int.fract_lt_one _
lemma phase_nonneg (q : ℕ) : 0 ≤ phase q := Int.fract_nonneg _
lemma phase_pos {q : ℕ} (hq : 0 < q) : 0 < phase q := by
  rw [phase, Int.fract_pos]
  exact (Real.goldenRatio_irrational.natCast_mul (by omega : q ≠ 0)).ne_int _

lemma phase_avoid {q : ℕ} (hq : 0 < q) : phase q ≠ r^2 := by
  intro h
  have hh := Int.floor_add_fract ((q : ℝ)*g)
  rw [← phase, h, a_eq_g] at hh
  have hI := (Real.goldenRatio_irrational.natCast_mul (by omega : q+1 ≠ 0)).ne_int
    (⌊(q : ℝ)*g⌋ + 2)
  apply hI
  push_cast
  linarith

lemma signed_fib (n : ℕ) : (Nat.fib n : ℝ)*g - Nat.fib (n+1) = -(-r)^n := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib n
  have hc : Real.goldenConj = -r := by
    change Real.goldenConj = -Real.goldenRatio⁻¹
    rw [Real.inv_goldenRatio, neg_neg]
  rw [hc] at h
  linarith

lemma signed_fib_even {n : ℕ} (hn : Even n) :
    (Nat.fib n : ℝ)*g - Nat.fib (n+1) = -r^n := by
  rw [signed_fib, hn.neg_pow]

lemma signed_fib_odd {n : ℕ} (hn : Odd n) :
    (Nat.fib n : ℝ)*g - Nat.fib (n+1) = r^n := by
  rw [signed_fib, hn.neg_pow, neg_neg]

lemma fib_mod_three (n : ℕ) : (Nat.fib (n+3)) % 2 = Nat.fib n % 2 := by
  rw [Nat.fib_add_two (n := n+1), Nat.fib_add_two (n := n)]
  omega

lemma fib_triple_mod (n : ℕ) :
    Nat.fib (3*n) % 2 = 0 ∧ Nat.fib (3*n+1) % 2 = 1 ∧ Nat.fib (3*n+2) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h0 := fib_mod_three (3*n)
    have h1 := fib_mod_three (3*n+1)
    have h2 := fib_mod_three (3*n+2)
    rw [show 3*(n+1) = 3*n+3 by omega,
      show 3*n+3+1 = 3*n+1+3 by omega, show 3*n+3+2 = 3*n+2+3 by omega]
    exact ⟨h0.trans ih.1, h1.trans ih.2.1, h2.trans ih.2.2⟩

lemma fib_det (n : ℕ) : (Nat.fib n : ℤ)*Nat.fib (n+2) - (Nat.fib (n+1) : ℤ)^2 = (-1 : ℤ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.fib_add_two (n := n+1), Nat.cast_add, pow_succ (-1 : ℤ) (n+1)]
    have h : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by norm_cast; exact Nat.fib_add_two
    rw [h] at ih ⊢
    linear_combination -ih

lemma coordinates (n : ℕ) (m p : ℤ) :
    ∃ A B : ℤ, m = A*Nat.fib n + B*Nat.fib (n+1) ∧
      p = A*Nat.fib (n+1) + B*Nat.fib (n+2) := by
  let u : ℤ := Nat.fib n
  let v : ℤ := Nat.fib (n+1)
  let w : ℤ := Nat.fib (n+2)
  let s : ℤ := (-1)^(n+1)
  have hDet : u*w-v^2 = s := fib_det n
  have hs : s*s = 1 := by dsimp [s]; rw [← mul_pow]; norm_num
  use s*(m*w-p*v), s*(p*u-m*v)
  change m = s*(m*w-p*v)*u + s*(p*u-m*v)*v ∧
    p = s*(m*w-p*v)*v + s*(p*u-m*v)*w
  constructor
  · linear_combination -m*s*hDet - m*hs
  · linear_combination -p*s*hDet - p*hs

/-- The sole even denominator below the next even Fibonacci number with even-window-sized
error around an odd numerator is the original even Fibonacci number. -/
lemma half_record (n : ℕ) (hn : 0 < n) (m p : ℤ) (hm : 0 < m)
    (hmF : m < (Nat.fib (3*n+3) : ℤ)) (hmEven : m % 2 = 0) (hpOdd : p % 2 = 1)
    (hclose : |(m : ℝ)*g - p| ≤ r^(3*n)) :
    m = (Nat.fib (3*n) : ℤ) ∧ p = (Nat.fib (3*n+1) : ℤ) := by
  let k := 3*n
  set u : ℤ := (Nat.fib k : ℤ)
  set v : ℤ := (Nat.fib (k+1) : ℤ)
  set w : ℤ := (Nat.fib (k+2) : ℤ)
  have hu : 0 < u := by dsimp [u]; exact_mod_cast (Nat.fib_pos.mpr (show 0 < k by dsimp [k]; omega))
  have hv : 0 < v := by dsimp [v]; exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos k))
  have hW : w = u+v := by dsimp [u,v,w]; exact_mod_cast Nat.fib_add_two (n := k)
  have hmB : m < u+2*v := by
    have hh : (Nat.fib (k+3) : ℤ) = u+2*v := by
      rw [Nat.fib_add_two (n := k+1), Nat.cast_add]
      change v+w = u+2*v
      omega
    exact hh ▸ hmF
  obtain ⟨A,B,hM,hP⟩ := coordinates k m p
  change m = A*u+B*v at hM
  change p = A*v+B*w at hP
  obtain ⟨hum,hvm,hwm⟩ := fib_triple_mod n
  have hu2 : u % 2 = 0 := by dsimp [u,k]; exact_mod_cast hum
  have hv2 : v % 2 = 1 := by dsimp [v,k]; exact_mod_cast hvm
  have hw2 : w % 2 = 1 := by dsimp [w,k]; exact_mod_cast hwm
  rw [hM, Int.add_emod, Int.mul_emod A u, Int.mul_emod B v, hu2, hv2] at hmEven
  have hB : B % 2 = 0 := by omega
  rw [hP, Int.add_emod, Int.mul_emod A v, Int.mul_emod B w, hv2, hw2, hB] at hpOdd
  have hA : A % 2 = 1 := by omega
  have H : (m : ℝ)*g - (p : ℝ) = -(-r)^k * ((A : ℝ) - (B : ℝ)*r) := by
    have hMu : (m : ℝ) = (A : ℝ)*(u : ℝ)+(B : ℝ)*(v : ℝ) := by exact_mod_cast hM
    have hPu : (p : ℝ) = (A : ℝ)*(v : ℝ)+(B : ℝ)*(w : ℝ) := by exact_mod_cast hP
    have hu1 : (u : ℝ)*g - (v : ℝ) = -(-r)^k := by simpa [u,v] using signed_fib k
    have hv1 : (v : ℝ)*g - (w : ℝ) = -(-r)^(k+1) := by simpa [v,w] using signed_fib (k+1)
    rw [pow_succ] at hv1
    rw [hMu, hPu]
    linear_combination (A : ℝ)*hu1 + (B : ℝ)*hv1
  have hAr : |(A : ℝ)-(B : ℝ)*r| ≤ 1 := by
    rw [H, abs_mul, abs_neg, abs_pow, abs_neg, abs_of_pos r_pos] at hclose
    have hh := rpow_pos k
    exact (le_of_mul_le_mul_left (show r^k * |(A : ℝ) - (B : ℝ)*r| ≤ r^k*1 by simpa [k] using hclose) hh)
  obtain ⟨hAr1,hAr2⟩ := abs_le.mp hAr
  have hBZ : B = 0 := by
    rcases lt_trichotomy B 0 with hneg | hzin | hpos
    · exfalso
      have hBm2 : (B : ℝ) ≤ -2 := by exact_mod_cast (by omega : B ≤ -2)
      have hAr0 : (A : ℝ) < 0 := by
        linarith [mul_le_mul_of_nonneg_right hBm2 r_pos.le, r_half]
      have hAi : A < 0 := by exact_mod_cast hAr0
      have hAu := mul_neg_of_neg_of_pos hAi hu
      have hBv := mul_neg_of_neg_of_pos hneg hv
      omega
    · exact hzin
    · exfalso
      have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (by omega : 2 ≤ B)
      have hAr0 : 0 < (A : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hB2 r_pos.le, r_half]
      have hAi : 0 < A := by exact_mod_cast hAr0
      have hAu := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ A by omega) hu.le
      have hBv := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ B by omega) hv.le
      omega
  rw [hBZ] at hAr2 hM hP
  have hA1 : A = 1 := by
    have hAl : A ≤ 1 := by
      have hR : (A : ℝ) ≤ 1 := by simpa using hAr2
      exact_mod_cast hR
    by_contra! hne
    have hAn : A ≤ 0 := by omega
    have hAu := mul_nonpos_of_nonpos_of_nonneg hAn hu.le
    omega
  simp [hA1, u, v, k] at hM hP ⊢
  exact ⟨hM,hP⟩


def LL : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | s+2 => LL s + LL (s+1)

lemma LL_formula (s : ℕ) : (LL s : ℝ) = g^s + (-r)^s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rcases s with _ | _ | s
    · norm_num [LL]
    · simp only [Nat.zero_add, LL, Nat.cast_one, pow_one]
      linarith only [g_eq]
    · change ((LL (s+2)) : ℝ) = g^(s+2) + (-r)^(s+2)
      rw [LL, Nat.cast_add, ih s (by omega), ih (s+1) (by omega),
        pow_add g s 2, pow_add (-r) s 2, pow_succ g s, pow_succ (-r) s]
      have hg : g^2 = 1+g := by linarith [Real.goldenRatio_sq]
      have hr : (-r)^2 = 1+(-r) := by nlinarith [r_sq]
      rw [hg, hr]
      ring

lemma LL_mod_three (n : ℕ) : LL (n+3) % 2 = LL n % 2 := by
  change (LL (n+1) + (LL n + LL (n+1))) % 2 = LL n % 2
  omega

lemma LL_triple_mod (n : ℕ) : LL (3*n) % 2 = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+3 by omega, LL_mod_three]
    exact ih

lemma LL_mul (s : ℕ) : (LL s : ℝ)*r^(s+3) = r^3 + (-r)^s*r^(s+3) := by
  rw [LL_formula, add_mul]
  have H : g^s*r^(s+3) = r^3 := by
    rw [pow_add, ← mul_assoc, ← mul_pow, gr, one_pow, one_mul]
  rw [H]

lemma phase_half (n : ℕ) (hn : 0 < n) :
    phase (Nat.fib (3*n)/2) = (1-(-r)^(3*n))/2 := by
  let k := 3*n
  obtain ⟨hM,hP,_⟩ := fib_triple_mod n
  change Nat.fib k % 2 = 0 at hM
  change Nat.fib (k+1) % 2 = 1 at hP
  have hM' : (Nat.fib k : ℝ) = 2*((Nat.fib k/2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Nat.fib k = 2*(Nat.fib k/2))
  have hP' : (Nat.fib (k+1) : ℝ) = 2*((Nat.fib (k+1)/2 : ℕ) : ℝ)+1 := by
    exact_mod_cast (by omega : Nat.fib (k+1) = 2*(Nat.fib (k+1)/2)+1)
  have hS := signed_fib k
  rw [hM', hP'] at hS
  have hab : |(-r)^k| < 1 := by
    rw [abs_pow, abs_neg, abs_of_pos r_pos]
    have hh := rpow_lt (by dsimp [k]; omega : 0 < k)
    simpa using hh
  obtain ⟨h1,h2⟩ := abs_lt.mp hab
  change Int.fract ((↑(Nat.fib k/2) : ℝ)*g) = (1-(-r)^k)/2
  apply Int.fract_eq_iff.mpr
  let p : ℕ := Nat.fib (k+1)/2
  refine ⟨by linarith, by linarith, (p : ℤ), ?_⟩
  push_cast
  change (↑(Nat.fib k/2) : ℝ)*g - (1-(-r)^k)/2 = ((Nat.fib (k+1)/2 : ℕ) : ℝ)
  linarith

lemma phase_half_even (n : ℕ) (hn : 0 < n) (he : Even (3*n)) :
    phase (Nat.fib (3*n)/2) = (1-r^(3*n))/2 := by
  rw [phase_half n hn, he.neg_pow]

lemma phase_half_odd (n : ℕ) (hn : 0 < n) (he : Odd (3*n)) :
    phase (Nat.fib (3*n)/2) = (1+r^(3*n))/2 := by
  rw [phase_half n hn, he.neg_pow, sub_neg_eq_add]

lemma twice_phase_error (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hqF : q < Nat.fib (3*n+3)/2) :
    r^(3*n) ≤ |2*phase q-1| := by
  by_contra! h
  let p : ℤ := 2 * ⌊(q : ℝ)*g⌋ + 1
  have hh : ((2*q : ℕ) : ℝ)*g - (p : ℝ) = 2*phase q-1 := by
    dsimp [p,phase]; rw [Int.fract]; push_cast; ring
  have hf : (2*q : ℤ) < Nat.fib (3*n+3) := by
    have h' : 2*q < Nat.fib (3*n+3) := by omega
    exact_mod_cast h'
  have hc : |((2*q : ℤ) : ℝ)*g - (p : ℝ)| ≤ r^(3*n) := by
    have hh' : (((2*q : ℤ) : ℝ) * g - (p : ℝ)) = 2*phase q-1 := by exact_mod_cast hh
    rw [hh']; exact h.le
  obtain ⟨hm,hP⟩ := half_record n (by omega) (2*q) p (by omega) hf (by omega)
    (by dsimp [p]; omega) hc
  rw [← hh] at h
  have H : ((2*q : ℕ) : ℝ) = Nat.fib (3*n) := by
    have hR : ((2*q : ℤ) : ℝ) = Nat.fib (3*n) := by exact_mod_cast hm
    exact_mod_cast hR
  rw [H, show (p : ℝ) = Nat.fib (3*n+1) by exact_mod_cast hP, signed_fib,
    abs_neg, abs_pow, abs_neg, abs_of_pos r_pos] at h
  exact (lt_irrefl _) h

lemma phase_orbit (q d j : ℕ) :
    phase (q+(j+1)*d) = Int.fract (phase (q+j*d) + phase d) := by
  rw [Nat.add_mul, one_mul, ← Nat.add_assoc, phase_add]

def Long (d q l : ℕ) : Prop := ∀ j < l, r^2 < phase (q+j*d) ∧ phase (q+j*d) < 1

def Short (d q l : ℕ) : Prop := ∀ j < l, 0 < phase (q+j*d) ∧ phase (q+j*d) < r^2

lemma no_short (d q l : ℕ) (hl : 2 ≤ l) (hd1 : r^2 ≤ phase d)
    (hd2 : phase d ≤ 1-r^2) : ¬ Short d q l := by
  intro h
  obtain ⟨h0,h1⟩ := h 0 (by omega)
  obtain ⟨_,h2⟩ := h 1 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at h0 h1
  rw [show (1:ℕ) = 0+1 by decide, phase_orbit q d 0, Nat.zero_mul, Nat.add_zero] at h2
  exact no_short_pair (r^2) (phase d) (phase q) (pow_pos r_pos 2) hd1 hd2 h0 h1 h2

lemma shift_half (q : ℕ) : phase (q+1) = Int.fract (phase q-r^2) := by
  unfold phase at ⊢
  rw [Nat.cast_add, add_mul, Nat.cast_one, one_mul, ← fr_add]
  have H : Int.fract ((q:ℝ)*g) + g = Int.fract ((q:ℝ)*g)-r^2+(2 : ℤ) := by
    push_cast
    linarith [a_eq_g]
  rw [H, Int.fract_add_intCast]

lemma shift_half_small (q : ℕ) (h : phase (q+1) < 1/2) :
    phase (q+1) = phase q-r^2 := by
  rw [shift_half] at h ⊢
  have h0 := phase_nonneg q
  have h1 := phase_lt q
  have ha := a_half
  have ha0 := pow_pos r_pos 2
  by_cases H : r^2 ≤ phase q
  · exact fr_eq_of_range (by linarith) (by linarith)
  · have H0 : 0 ≤ phase q-r^2+1 := by linarith
    have H1 : phase q-r^2+1 < 1 := by linarith
    rw [← Int.fract_add_one, fr_eq_of_range H0 H1] at h
    linarith

lemma shift_half_large (q : ℕ) (h : r^2 ≤ phase q) :
    phase (q+1) = phase q-r^2 := by
  rw [shift_half, fr_eq_of_range (by linarith) (by linarith [phase_lt q, pow_pos r_pos 2])]


def Run (d q l : ℕ) : Prop := Long d q l ∨ Short d q l

structure Cert (d q l : ℕ) : Prop where
  q_pos : 0 < q
  l_pos : 0 < l
  attained : Run d q l
  maximal : ∀ x, 0 < x → ∀ k, Run d x k → k ≤ l
  earliest : ∀ x, 0 < x → x < q → ¬Run d x l

/-- The normalized arc bounds already imply the exact longest and earliest claims. -/
lemma cert_from_long (d q l : ℕ) (hq : 0 < q) (hl : 2 ≤ l)
    (hat : Long d q l)
    (hs : ∀ x k, 2 ≤ k → ¬Short d x k)
    (hlong : ∀ x, ¬Long d x (l+1))
    (hear : ∀ x, 0 < x → x < q → ¬Long d x l) : Cert d q l := by
  refine ⟨hq, by omega, Or.inl hat, ?_, ?_⟩
  · intro x hx k hk
    by_contra! hn
    rcases hk with ht | ht
    · exact hlong x fun j hj => ht j (by omega)
    · exact hs x k (by omega) ht
  · intro x hx hlt ht
    exact ht.elim (hear x hx hlt) (hs x l hl)

def halfPairs (n : ℕ) : ℕ := LL (3*(n-1))/2

lemma halfPairs_span (n : ℕ) (hn : 2 ≤ n) :
    (halfPairs n : ℝ)*r^(3*n) =
      (r^3 + (-r)^(3*(n-1))*r^(3*n))/2 := by
  have hLo := LL_triple_mod (n-1)
  have hM' : (LL (3*(n-1)) : ℝ) = 2*(halfPairs n : ℝ) := by
    exact_mod_cast (show LL (3*(n-1)) = 2*halfPairs n by unfold halfPairs; omega)
  have hS := LL_mul (3*(n-1))
  rw [show 3*(n-1)+3 = 3*n by omega, hM'] at hS
  linarith

lemma halfEps_data (n : ℕ) (hn : 2 ≤ n) :
    0 < r^(3*n) ∧ r^(3*n) ≤ r^3 ∧ r^(3*n) ≤ r^2 ∧
      0 < r^(3*(n-1))*r^(3*n) ∧
      r^(3*(n-1))*r^(3*n) < r^(3*n) := by
  refine ⟨rpow_pos _,rpow_le (by omega),rpow_le (by omega),mul_pos (rpow_pos _) (rpow_pos _),?_⟩
  have H : r^(3*(n-1)) < 1 := by simpa using rpow_lt (show 0 < 3*(n-1) by omega)
  simpa using mul_lt_mul_of_pos_right H (rpow_pos (3*n))

lemma half_start_large (n : ℕ) (hn : 2 ≤ n) : 2 ≤ Nat.fib (3*n+3)/2 := by
  have H := Nat.fib_mono (show 6 ≤ 3*n+3 by omega)
  have hh : Nat.fib 6 = 8 := by decide
  omega

lemma half_even_window (n : ℕ) (hn : 2 ≤ n) (he : Even (3*n)) (q : ℕ) :
    (Long (Nat.fib (3*n)/2) q (2*(halfPairs n+1)) ↔
      ((1-r^(3*(n-1))*r^(3*n))/2 < phase q ∧ phase q < (1+r^(3*n))/2)) ∧
    ¬Long (Nat.fib (3*n)/2) q (2*(halfPairs n+1)+1) := by
  let d := Nat.fib (3*n)/2
  let eps := r^(3*n)
  let β := r^(3*(n-1))*eps
  let t := fun j => phase (q+j*d)
  let m := halfPairs n
  obtain ⟨he0,he3,hea,hb0,hbe⟩ := halfEps_data n hn
  have hδ := phase_half_even n (by omega) he
  change phase d = (1-eps)/2 at hδ
  have hOdd : Odd (3*(n-1)) := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j-2,by omega⟩
  have H := halfPairs_span n hn
  rw [hOdd.neg_pow] at H
  have hM : (m : ℝ)*eps = (r^3-β)/2 := by dsimp [m,eps,β]; linarith
  have ha0 := pow_pos r_pos 2
  have hor := maximal_neg (r^2) (phase d) eps t m ha0.le
      (by rw [hδ]; change eps ≤ r^3 at he3; linarith [a_span, pow_pos r_pos 2]) (phase_lt d) he0 hea (by rw [hδ]; ring)
      (phase_orbit q d)
      (by rw [hδ, hM]; change eps ≤ r^3 at he3; change β < eps at hbe; linarith [a_span])
  have hZero : t 0 = phase q := by simp [t]
  have hW : r^2 + (m : ℝ)*eps = (1-β)/2 := by rw [hM]; linarith [a_span]
  have hU : 1-phase d = (1+eps)/2 := by rw [hδ]; ring
  rw [hZero, hW, hU] at hor
  exact hor

lemma half_odd_window (n : ℕ) (hn : 2 ≤ n) (ho : Odd (3*n)) (q : ℕ) :
    (Long (Nat.fib (3*n)/2) q (2*(halfPairs n+1)) ↔
      (r^2+(1-r^(3*n))/2 < phase q ∧ phase q < r^2+(1-r^(3*(n-1))*r^(3*n))/2)) ∧
    ¬Long (Nat.fib (3*n)/2) q (2*(halfPairs n+1)+1) := by
  let d := Nat.fib (3*n)/2
  let eps := r^(3*n)
  let β := r^(3*(n-1))*eps
  let t := fun j => phase (q+j*d)
  let m := halfPairs n
  obtain ⟨he0,he3,hea,hb0,hbe⟩ := halfEps_data n hn
  have hδ := phase_half_odd n (by omega) ho
  change phase d = (1+eps)/2 at hδ
  have hEven : Even (3*(n-1)) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j-1,by omega⟩
  have H := halfPairs_span n hn
  rw [hEven.neg_pow] at H
  have hM : (m : ℝ)*eps = (r^3+β)/2 := by dsimp [m,eps,β]; linarith
  have ha0 := pow_pos r_pos 2
  have hor := maximal_pos (r^2) (phase d) eps t m ha0.le
      (by rw [hδ]; change 0 < eps at he0; linarith) (phase_lt d) he0 hea (by rw [hδ]; ring)
      (phase_orbit q d)
      (by rw [hδ, hM]; change 0 < eps at he0; change 0 < β at hb0; linarith [a_span])
  have hZero : t 0 = phase q := by simp [t]
  have hW : 1 - (m : ℝ)*eps = r^2+(1-β)/2 := by rw [hM]; linarith [a_span]
  have hU : r^2+1-phase d = r^2+(1-eps)/2 := by rw [hδ]; ring
  rw [hZero, hW, hU] at hor
  exact hor

lemma half_even_cert (n : ℕ) (hn : 2 ≤ n) (he : Even (3*n)) :
    Cert (Nat.fib (3*n)/2) (Nat.fib (3*n+3)/2) (2*(halfPairs n+1)) := by
  let d := Nat.fib (3*n)/2
  let q := Nat.fib (3*n+3)/2
  let l := 2*(halfPairs n+1)
  let eps := r^(3*n)
  let β := r^(3*(n-1))*eps
  let h := r^(3*n+3)
  obtain ⟨he0,he3,hea,hβ0,hβe⟩ := halfEps_data n hn
  have hd := phase_half_even n (by omega) he
  change phase d = (1-eps)/2 at hd
  have hQ : phase q = (1+h)/2 := by
    have hp : Odd (3*(n+1)) := by obtain ⟨j,hj⟩ := he; exact ⟨j+1,by omega⟩
    have hg := phase_half_odd (n+1) (by omega) hp
    simpa only [show 3*(n+1) = 3*n+3 by omega] using hg
  have hh0 : 0 < h := rpow_pos _
  have hhe : h < eps := rpow_lt (by omega)
  have hWin (x : ℕ) : (Long d x l ↔ ((1-β)/2 < phase x ∧ phase x < (1+eps)/2)) ∧
      ¬Long d x (l+1) := half_even_window n hn he x
  have hδa : r^2 ≤ phase d := by rw [hd]; change eps ≤ r^3 at he3; linarith [a_span]
  have hδA : phase d ≤ 1-r^2 := by rw [hd]; change 0 < eps at he0; linarith [a_half]
  apply cert_from_long d q l (by have := half_start_large n hn; omega) (by dsimp [l]; omega)
  · apply (hWin q).1.mpr
    rw [hQ]
    change 0 < β at hβ0
    constructor <;> linarith
  · intro x k hk
    exact no_short d x k hk hδa hδA
  · intro x; exact (hWin x).2
  · intro x hx hlt hLong
    obtain ⟨hX1,hX2⟩ := (hWin x).1.mp hLong
    have hErr : |2*phase x-1| < eps := by
      apply abs_lt.mpr
      change β < eps at hβe
      constructor <;> linarith
    exact (not_lt_of_ge (twice_phase_error n x (by omega) hx hlt)) hErr

lemma half_odd_cert (n : ℕ) (hn : 2 ≤ n) (ho : Odd (3*n)) :
    Cert (Nat.fib (3*n)/2) (Nat.fib (3*n+3)/2-1) (2*(halfPairs n+1)) := by
  let d := Nat.fib (3*n)/2
  let q := Nat.fib (3*n+3)/2-1
  let l := 2*(halfPairs n+1)
  let eps := r^(3*n)
  let β := r^(3*(n-1))*eps
  let h := r^(3*n+3)
  obtain ⟨he0,he3,hea,hβ0,hβe⟩ := halfEps_data n hn
  have hd := phase_half_odd n (by omega) ho
  change phase d = (1+eps)/2 at hd
  have hB := half_start_large n hn
  have hqF : q+1 = Nat.fib (3*n+3)/2 := by dsimp [q]; omega
  have hQ : phase (q+1) = (1-h)/2 := by
    rw [hqF]
    have hp : Even (3*(n+1)) := by obtain ⟨j,hj⟩ := ho; exact ⟨j+2,by omega⟩
    have hg := phase_half_even (n+1) (by omega) hp
    simpa only [show 3*(n+1) = 3*n+3 by omega] using hg
  have hh0 : 0 < h := rpow_pos _
  have hhe : h < eps := rpow_lt (by omega)
  have hβh : β < h := by
    dsimp [β,h,eps]; rw [← pow_add]
    exact rpow_lt (by obtain ⟨j,hj⟩ := ho; omega)
  have hWin (x : ℕ) : (Long d x l ↔ (r^2+(1-eps)/2 < phase x ∧ phase x < r^2+(1-β)/2)) ∧
      ¬Long d x (l+1) := half_odd_window n hn ho x
  have hδa : r^2 ≤ phase d := by rw [hd]; change 0 < eps at he0; linarith [a_half]
  have hδA : phase d ≤ 1-r^2 := by rw [hd]; change eps ≤ r^3 at he3; linarith [a_span]
  apply cert_from_long d q l (by dsimp [q]; omega) (by dsimp [l]; omega)
  · apply (hWin q).1.mpr
    have hS := shift_half_small q (by rw [hQ]; linarith)
    constructor <;> linarith
  · intro x k hk
    exact no_short d x k hk hδa hδA
  · intro x; exact (hWin x).2
  · intro x hx hlt hLong
    obtain ⟨hX1,hX2⟩ := (hWin x).1.mp hLong
    have hEp1 : eps < 1 := by
      dsimp [eps]; simpa using rpow_lt (show 0 < 3*n by omega)
    have hS := shift_half_large x (by linarith)
    have hErr : |2*phase (x+1)-1| < eps := by
      apply abs_lt.mpr
      rw [hS]
      change 0 < β at hβ0
      change 0 < eps at he0
      constructor <;> linarith
    have hL : x+1 < Nat.fib (3*n+3)/2 := by dsimp [q] at hlt; omega
    exact (not_lt_of_ge (twice_phase_error n (x+1) (by omega) (by omega) hL)) hErr


/-- A small step cannot wrap across the complement of a window and remain in the window. -/
lemma small_step_in (lo hi e x : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (heL : -(1-(hi-lo)) ≤ e) (heR : e ≤ 1-(hi-lo))
    (hx : lo < x ∧ x < hi) (hy : lo < Int.fract (x+e) ∧ Int.fract (x+e) < hi) :
    Int.fract (x+e) = x+e := by
  by_cases H0 : 0 ≤ x+e
  · by_cases H1 : x+e < 1
    · exact fr_eq_of_range H0 H1
    · rw [fr_eq_sub_one_of_range (by linarith) (by linarith [hx.1,hx.2])] at hy
      linarith [hx.2,hy.1]
  · have hf := fr_eq_of_range (x := x+e+1) (by linarith [hx.1]) (by linarith)
    rw [← Int.fract_add_one, hf] at hy
    linarith [hx.1,hy.2]

lemma small_window (lo hi e : ℝ) (t : ℕ → ℝ) (m : ℕ)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (heL : -(1-(hi-lo)) ≤ e) (heR : e ≤ 1-(hi-lo))
    (ht : ∀ j, t (j+1) = Int.fract (t j+e)) :
    (∀ j < m+1, lo < t j ∧ t j < hi) ↔
      (lo < t 0 ∧ t 0 < hi ∧ lo < t 0+(m : ℝ)*e ∧ t 0+(m : ℝ)*e < hi) := by
  constructor
  · intro h
    have hlin : ∀ j ≤ m, t j = t 0+(j : ℝ)*e := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hX := h j (by omega)
        have hY := h (j+1) (by omega)
        rw [ht] at hY
        rw [ht, small_step_in lo hi e (t j) hlo hhi heL heR hX hY, ih (by omega)]
        push_cast
        ring
    obtain ⟨h1,h2⟩ := h 0 (by omega)
    obtain ⟨h3,h4⟩ := h m (by omega)
    rw [hlin m le_rfl] at h3 h4
    exact ⟨h1,h2,h3,h4⟩
  · rintro ⟨h1,h2,h3,h4⟩ j hj
    have hpred (k : ℕ) (hk : k ≤ m) : lo < t 0+(k : ℝ)*e ∧ t 0+(k : ℝ)*e < hi := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have hkM : (k : ℝ) ≤ m := by exact_mod_cast hk
      by_cases hE : 0 ≤ e
      · constructor <;> linarith [mul_nonneg hk0 hE,mul_le_mul_of_nonneg_right hkM hE]
      · have hE' : e ≤ 0 := by linarith
        constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hk0 hE',mul_le_mul_of_nonpos_right hkM hE']
    have hlin : ∀ k ≤ m, t k = t 0+(k : ℝ)*e := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ht, ih (by omega)]
        have H : t 0+(k : ℝ)*e+e = t 0+((k+1 : ℕ) : ℝ)*e := by push_cast; ring
        rw [H]
        obtain ⟨hX1,hX2⟩ := hpred (k+1) hk
        exact fr_eq_of_range (by linarith) (by linarith)
    rw [hlin j (by omega)]
    exact hpred j (by omega)

lemma signed_phase_odd {n : ℕ} (ho : Odd n) :
    phase (Nat.fib n) = r^n := by
  have hN : 0 < n := by obtain ⟨j,hj⟩ := ho; omega
  have hE := signed_fib_odd ho
  have hp := rpow_pos n
  have hl : r^n < 1 := by simpa using rpow_lt hN
  unfold phase
  refine Int.fract_eq_iff.mpr ⟨hp.le, hl, (Nat.fib (n+1) : ℕ), ?_⟩
  exact_mod_cast (show (Nat.fib n : ℝ)*g - r^n = Nat.fib (n+1) by linarith)

lemma signed_phase_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    phase (Nat.fib n) = 1-r^n := by
  have hE := signed_fib_even he
  have hp := rpow_pos n
  have hl : r^n < 1 := by simpa using rpow_lt hn
  unfold phase
  refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, (Nat.fib (n+1) : ℤ)-1, ?_⟩
  push_cast
  linarith

lemma one_sided_basis (k : ℕ) (hk : 0 < k) (m : ℤ)
    (hm : 0 < m) (hmF : m < (Nat.fib (k+2) : ℤ))
    (A B : ℤ) (hM : m = A*Nat.fib k+B*Nat.fib (k+1))
    (hErr0 : 0 < (A : ℝ)-(B : ℝ)*r) (hErr1 : (A : ℝ)-(B : ℝ)*r < 1) : False := by
  let u : ℤ := Nat.fib k
  let v : ℤ := Nat.fib (k+1)
  have hU : 0 < u := by dsimp [u]; exact_mod_cast Nat.fib_pos.mpr hk
  have hV : 0 < v := by dsimp [v]; exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos k)
  change m = A*u+B*v at hM
  rw [Nat.fib_add_two, Nat.cast_add] at hmF
  change m < u+v at hmF
  have hA : 0 < A := by
    by_contra! H
    have hAu := mul_nonpos_of_nonpos_of_nonneg H hU.le
    have hBv : 0 < B*v := by omega
    have hB := (mul_pos_iff.mp hBv).resolve_right (by omega)
    have hAR : (A : ℝ) ≤ 0 := by exact_mod_cast H
    have hBR : 0 < (B : ℝ) := by exact_mod_cast hB.1
    linarith [mul_pos hBR r_pos]
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have hB : 0 ≤ B := by
    by_contra! H
    have hBr : (B : ℝ) < 0 := by exact_mod_cast H
    linarith [mul_neg_of_neg_of_pos hBr r_pos]
  by_cases hb : B = 0
  · rw [hb] at hErr1
    norm_num at hErr1
    linarith
  · have hAu := mul_le_mul_of_nonneg_right (by omega : (1:ℤ) ≤ A) hU.le
    have hBv := mul_le_mul_of_nonneg_right (by omega : (1:ℤ) ≤ B) hV.le
    omega

lemma scaled_error (k : ℕ) (m p A B : ℤ)
    (hM : m = A*Nat.fib k+B*Nat.fib (k+1))
    (hP : p = A*Nat.fib (k+1)+B*Nat.fib (k+2)) :
    (m : ℝ)*g - (p : ℝ) = -(-r)^k * ((A : ℝ)-(B : ℝ)*r) := by
  have hMr : (m : ℝ) = (A : ℝ)*Nat.fib k+(B : ℝ)*Nat.fib (k+1) := by exact_mod_cast hM
  have hPr : (p : ℝ) = (A : ℝ)*Nat.fib (k+1)+(B : ℝ)*Nat.fib (k+2) := by exact_mod_cast hP
  have hU := signed_fib k
  have hV := signed_fib (k+1)
  rw [pow_succ] at hV
  rw [hMr,hPr]
  linear_combination (A : ℝ)*hU + (B : ℝ)*hV

lemma one_sided_odd (k q : ℕ) (hk : Odd k) (hq : 0 < q) (hqF : q < Nat.fib (k+2)) :
    r^k ≤ phase q := by
  by_contra! H
  let p : ℤ := ⌊(q:ℝ)*g⌋
  obtain ⟨A,B,hM,hP⟩ := coordinates k (q:ℤ) p
  have hr := scaled_error k (q:ℤ) p A B hM hP
  rw [hk.neg_pow, neg_neg] at hr
  change phase q = r^k * ((A : ℝ)-(B : ℝ)*r) at hr
  have h0 := phase_pos hq
  rw [hr] at h0 H
  have hp := rpow_pos k
  have hK : 0 < k := by obtain ⟨j,hj⟩ := hk; omega
  exact one_sided_basis k hK q (by exact_mod_cast hq) (by exact_mod_cast hqF) A B hM
    (pos_of_mul_pos_right h0 hp.le) (by by_contra! Hle; nlinarith only [H,mul_le_mul_of_nonneg_left Hle hp.le])

lemma one_sided_even (k q : ℕ) (hk : Even k) (hk0 : 0 < k)
    (hq : 0 < q) (hqF : q < Nat.fib (k+2)) :
    r^k ≤ 1-phase q := by
  by_contra! H
  let p : ℤ := ⌊(q:ℝ)*g⌋+1
  obtain ⟨A,B,hM,hP⟩ := coordinates k (q:ℤ) p
  have hr := scaled_error k (q:ℤ) p A B hM hP
  rw [hk.neg_pow] at hr
  have hh : ((q : ℤ) : ℝ)*g - (p : ℝ) = phase q-1 := by
    dsimp only [p,phase]
    rw [Int.fract]
    push_cast
    ring
  rw [hh] at hr
  have hEq : 1-phase q = r^k * ((A : ℝ)-(B : ℝ)*r) := by linarith
  have h0 : 0 < 1-phase q := by linarith [phase_lt q]
  rw [hEq] at h0 H
  have hp := rpow_pos k
  exact one_sided_basis k hk0 q (by exact_mod_cast hq) (by exact_mod_cast hqF) A B hM
    (pos_of_mul_pos_right h0 hp.le) (by by_contra! Hle; nlinarith only [H,mul_le_mul_of_nonneg_left Hle hp.le])

lemma LL_pos (n : ℕ) : 0 < LL n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · rw [LL]; exact Nat.add_pos_left (ih n (by omega)) _

lemma LL_span_full (k : ℕ) (hk : 0 < k) :
    (LL (k-1) : ℝ)*r^k = r+(-r)^(k-1)*r^k := by
  rw [LL_formula, add_mul]
  have H : g^(k-1)*r^k = r := by
    have hr : r^k = r^(k-1)*r := by
      calc
        r^k = r^(k-1+1) := congrArg (fun n : ℕ => r^n) (by omega)
        _ = _ := pow_succ r _
    rw [hr, ← mul_assoc, ← mul_pow, gr, one_pow, one_mul]
  rw [H]

lemma cert_from_span (d q l : ℕ) (hq : 0 < q) (hl : 0 < l)
    (hat : Long d q l)
    (hs : ∀ x, ¬Short d x l)
    (hlong : ∀ x, ¬Long d x (l+1))
    (hear : ∀ x, 0 < x → x < q → ¬Long d x l) : Cert d q l := by
  refine ⟨hq, hl, Or.inl hat, ?_, ?_⟩
  · intro x _ k hk
    by_contra! hn
    rcases hk with ht | ht
    · exact hlong x fun j hj => ht j (by omega)
    · exact hs x fun j hj => ht j (by omega)
  · intro x hx hlt ht
    exact ht.elim (hear x hx hlt) (hs x)

lemma full_even_cert (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    Cert (Nat.fib k) (Nat.fib (2*k)) (LL (k-1)+1) := by
  let d := Nat.fib k
  let q := Nat.fib (2*k)
  let ε := r^k
  let β := r^(k-1)*ε
  let m := LL (k-1)
  have ha0 : 0 < r^2 := pow_pos r_pos 2
  have he0 : 0 < ε := rpow_pos _
  have hea : ε ≤ r^2 := rpow_le hk
  have hb0 : 0 < β := mul_pos (rpow_pos _) he0
  have hbe : β < ε := by
    have H : r^(k-1) < 1 := by simpa using rpow_lt (show 0 < k-1 by omega)
    change r^(k-1)*ε < ε
    simpa using mul_lt_mul_of_pos_right H he0
  have hOdd : Odd (k-1) := by obtain ⟨i,hi⟩ := he; exact ⟨i-1,by omega⟩
  have hM := LL_span_full k (by omega)
  rw [hOdd.neg_pow] at hM
  have hM' : (m : ℝ)*ε = r-β := by dsimp [m,ε,β]; linarith
  have hS : ∀ x j, phase (x+(j+1)*d) = Int.fract (phase (x+j*d) + -ε) := by
    intro x j
    rw [phase_orbit, signed_phase_even (by omega) he]
    change Int.fract (phase (x+j*d)+(1-ε)) = _
    rw [show phase (x+j*d)+(1-ε) = phase (x+j*d)+(-ε)+1 by ring, Int.fract_add_one]
  have hWin (x : ℕ) (z : ℕ) : Long d x (z+1) ↔
      (r^2+(z : ℝ)*ε < phase x ∧ phase x < 1) := by
    have H := small_window (r^2) 1 (-ε) (fun j => phase (x+j*d)) z ha0.le le_rfl
      (by linarith) (by linarith) (hS x)
    simp only [Nat.zero_mul,Nat.add_zero] at H
    rw [Long, H]
    have hpz := mul_nonneg (Nat.cast_nonneg z) he0.le
    constructor <;> intro h
    · obtain ⟨h1,h2,h3,h4⟩ := h
      constructor <;> linarith
    · obtain ⟨h1,h2⟩ := h
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
  have hSmall (x : ℕ) : ¬Short d x (m+1) := by
    intro H
    have H' := (small_window 0 (r^2) (-ε) (fun j => phase (x+j*d)) m le_rfl (by linarith [a_half])
      (by linarith [a_half]) (by linarith [a_half]) (hS x)).mp H
    simp only [Nat.zero_mul,Nat.add_zero] at H'
    obtain ⟨h1,h2,h3,h4⟩ := H'
    have hB : β ≤ r^3 := by
      dsimp [β,ε]; rw [← pow_add]; exact rpow_le (by omega)
    linarith [r_sq,r_cube]
  have hQ : phase q = 1-r^(2*k) := signed_phase_even (by omega) ⟨k,by omega⟩
  have hβ : β = r^(2*k-1) := by dsimp [β,ε]; rw [← pow_add]; congr 1; omega
  apply cert_from_span d q (m+1) (Nat.fib_pos.mpr (by omega)) (by omega)
  · apply (hWin q m).mpr
    have hl : r^(2*k) < β := by rw [hβ]; exact rpow_lt (by omega)
    rw [hQ,hM']
    constructor <;> linarith [r_sq,rpow_pos (2*k)]
  · exact hSmall
  · intro x H
    obtain ⟨h1,h2⟩ := (hWin x (m+1)).mp (show Long d x ((m+1)+1) from H)
    push_cast at h1
    linarith [r_sq]
  · intro x hx hlt H
    obtain ⟨h1,h2⟩ := (hWin x m).mp H
    rw [hM'] at h1
    have hF : x < Nat.fib (2*k-2+2) := by rw [show 2*k-2+2=2*k by omega]; exact hlt
    have hRec := one_sided_even (2*k-2) x ⟨k-1,by omega⟩ (by omega) hx hF
    have hBp : β < r^(2*k-2) := by rw [hβ]; exact rpow_lt (by omega)
    linarith [r_sq]

lemma full_odd_cert (k : ℕ) (hk : 3 ≤ k) (ho : Odd k) :
    Cert (Nat.fib k) (Nat.fib (k+2)-1) (LL (k-1)) := by
  let d := Nat.fib k
  let q := Nat.fib (k+2)-1
  let ε := r^k
  let β := r^(k-1)*ε
  let m := LL (k-1)-1
  have hm : m+1 = LL (k-1) := by dsimp [m]; have := LL_pos (k-1); omega
  have ha0 : 0 < r^2 := pow_pos r_pos 2
  have he0 : 0 < ε := rpow_pos _
  have hea : ε ≤ r^2 := rpow_le (by omega)
  have hb0 : 0 < β := mul_pos (rpow_pos _) he0
  have hbe : β < ε := by
    have H : r^(k-1) < 1 := by simpa using rpow_lt (show 0 < k-1 by omega)
    change r^(k-1)*ε < ε
    simpa using mul_lt_mul_of_pos_right H he0
  have hEven : Even (k-1) := by obtain ⟨i,hi⟩ := ho; exact ⟨i,by omega⟩
  have hM := LL_span_full k (by omega)
  rw [hEven.neg_pow] at hM
  have hM' : (m : ℝ)*ε = r+β-ε := by
    have hR : ((m : ℝ)+1) = (LL (k-1) : ℝ) := by exact_mod_cast hm
    rw [← hR] at hM
    change ((m : ℝ)+1)*ε = r+β at hM
    linarith
  have hS : ∀ x j, phase (x+(j+1)*d) = Int.fract (phase (x+j*d) + ε) := by
    intro x j
    rw [phase_orbit, signed_phase_odd ho]
  have hWin (x : ℕ) (z : ℕ) : Long d x (z+1) ↔
      (r^2 < phase x ∧ phase x+(z : ℝ)*ε < 1) := by
    have H := small_window (r^2) 1 ε (fun j => phase (x+j*d)) z ha0.le le_rfl
      (by linarith) (by linarith) (hS x)
    simp only [Nat.zero_mul,Nat.add_zero] at H
    rw [Long, H]
    have hpz := mul_nonneg (Nat.cast_nonneg z) he0.le
    constructor <;> intro h
    · obtain ⟨h1,h2,h3,h4⟩ := h
      exact ⟨h1,h4⟩
    · obtain ⟨h1,h2⟩ := h
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
  have hSmall (x : ℕ) : ¬Short d x (m+1) := by
    intro H
    have H' := (small_window 0 (r^2) ε (fun j => phase (x+j*d)) m le_rfl (by linarith [a_half])
      (by linarith [a_half]) (by linarith [a_half]) (hS x)).mp H
    simp only [Nat.zero_mul,Nat.add_zero] at H'
    obtain ⟨h1,h2,h3,h4⟩ := H'
    have hE : ε ≤ r^3 := rpow_le hk
    linarith [r_sq,r_cube]
  have hF : 2 ≤ Nat.fib (k+2) := by
    have hR := Nat.fib_mono (show 3 ≤ k+2 by omega)
    have hD : Nat.fib 3 = 2 := by decide
    omega
  have hp : q+1 = Nat.fib (k+2) := by dsimp [q]; omega
  have hQ : phase (q+1) = r^(k+2) := by
    rw [hp]
    apply signed_phase_odd
    obtain ⟨i,hi⟩ := ho
    exact ⟨i+1,by omega⟩
  have hHS : r^(k+2)+β < ε := by
    have h1 : r^(k-1) ≤ r^2 := rpow_le (by omega)
    have h2 : r^2 + r^(k-1) < 1 := by linarith [a_half]
    have h3 := mul_lt_mul_of_pos_right h2 he0
    change (r^2+r^(k-1))*ε < 1*ε at h3
    rw [add_mul, one_mul, show r^2*ε = r^(k+2) by dsimp [ε]; rw [←pow_add]; congr 1; omega] at h3
    exact h3
  rw [← hm]
  apply cert_from_span d q (m+1) (by dsimp [q]; omega) (by omega)
  · apply (hWin q m).mpr
    have hsmall : phase (q+1) < 1/2 := by rw [hQ]; exact (rpow_lt (show 2 < k+2 by omega)).trans a_half
    have hShift := shift_half_small q hsmall
    rw [hM']
    constructor <;> linarith [r_sq,rpow_pos (k+2)]
  · exact hSmall
  · intro x H
    obtain ⟨h1,h2⟩ := (hWin x (m+1)).mp (show Long d x ((m+1)+1) from H)
    push_cast at h2
    linarith [r_sq]
  · intro x hx hlt H
    obtain ⟨h1,h2⟩ := (hWin x m).mp H
    have hShift := shift_half_large x h1.le
    have hF' : x+1 < Nat.fib (k+2) := by omega
    have hRec := one_sided_odd k (x+1) ho (by omega) hF'
    linarith [r_sq]


open scoped goldenRatio

private noncomputable def mech_a : ℝ := φ - 1

private noncomputable def mech_b : ℝ := (φ⁻¹) ^ 2

private theorem mech_a_pos : 0 < mech_a := sub_pos.mpr Real.one_lt_goldenRatio

private theorem mech_a_lt : mech_a < 1 := by
  unfold mech_a
  linarith [Real.goldenRatio_lt_two]

private theorem mech_b_eq : mech_b = 1 - mech_a := by
  unfold mech_b mech_a
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
  linarith [Real.goldenRatio_add_goldenConj]

private theorem mech_a_sq : mech_a ^ 2 = mech_b := by
  rw [mech_b_eq]
  unfold mech_a
  nlinarith [Real.goldenRatio_sq]

private noncomputable def mech_w (i : ℕ) : ℕ :=
  if mech_b < Int.fract (((i + 1 : ℕ) : ℝ) * φ) then 0 else 1

private noncomputable def mech_l (n : ℕ) : ℕ :=
  ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊

private noncomputable def mech_cut (n : ℕ) : ℕ := mech_l n - 1

private noncomputable def mech_r (n : ℕ) : ℝ :=
  Int.fract (((n + 1 : ℕ) : ℝ) * φ)

private theorem mech_l_pos (n : ℕ) : 1 ≤ mech_l n := by
  unfold mech_l
  rw [Nat.le_floor_iff (by positivity)]
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) Real.goldenRatio_pos.le,
    Real.one_lt_goldenRatio]

private theorem mech_l_r (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * φ = (mech_l n : ℝ) + mech_r n := by
  unfold mech_l mech_r
  rw [natCast_floor_eq_intCast_floor (by positivity), Int.fract]
  ring

private theorem mech_irr (k : ℕ) (hk : k ≠ 0) :
    Irrational ((k : ℝ) * φ) :=
  irrational_natCast_mul_iff.mpr ⟨hk, Real.goldenRatio_irrational⟩

private theorem mech_r_pos (n : ℕ) : 0 < mech_r n := by
  apply lt_of_le_of_ne (Int.fract_nonneg _)
  intro h
  obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp h.symm
  exact (mech_irr (n + 1) (by omega)).ne_int k hk.symm

private theorem mech_r_lt (n : ℕ) : mech_r n < 1 := Int.fract_lt_one _

private theorem mech_l_succ_r (n : ℕ) :
    ((n + 1 + 1 : ℕ) : ℝ) * φ = (mech_l n : ℝ) + (mech_r n + φ) := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, mech_l_r]
  ring

private theorem mech_r_ne_b (n : ℕ) : mech_r n ≠ mech_b := by
  intro h
  rw [mech_b_eq] at h
  apply (mech_irr (n + 1 + 1) (by omega)).ne_nat (mech_l n + 2)
  rw [mech_l_succ_r, h]
  push_cast
  unfold mech_a
  ring

private theorem mech_l_step (n : ℕ) :
    mech_l (n + 1) = mech_l n + if mech_b < mech_r n then 2 else 1 := by
  by_cases h : mech_b < mech_r n
  · rw [if_pos h]
    change ⌊((n + 1 + 1 : ℕ) : ℝ) * φ⌋₊ = mech_l n + 2
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [mech_l_succ_r]
    push_cast
    rw [mech_b_eq] at h
    unfold mech_a at h
    constructor <;> linarith [mech_r_lt n, Real.goldenRatio_lt_two]
  · rw [if_neg h]
    change ⌊((n + 1 + 1 : ℕ) : ℝ) * φ⌋₊ = mech_l n + 1
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [mech_l_succ_r]
    push_cast
    have hh := lt_of_le_of_ne (le_of_not_gt h) (mech_r_ne_b n)
    rw [mech_b_eq] at hh
    unfold mech_a at hh
    constructor <;> linarith [mech_r_pos n, Real.one_lt_goldenRatio]

private theorem mech_floor_mul (n : ℕ) :
    (mech_l n : ℝ) * φ = ((n + 1 : ℕ) : ℝ) + (mech_l n : ℝ) - mech_r n * mech_a := by
  have h := mech_l_r n
  calc
    (mech_l n : ℝ) * φ = (((n + 1 : ℕ) : ℝ) * φ - mech_r n) * φ := by
      rw [h]; ring
    _ = ((n + 1 : ℕ) : ℝ) * φ ^ 2 - mech_r n * φ := by ring
    _ = ((n + 1 : ℕ) : ℝ) + (mech_l n : ℝ) - mech_r n * mech_a := by
      rw [Real.goldenRatio_sq, mul_add, mul_one, h]
      unfold mech_a
      ring

private theorem mech_first_frac (n : ℕ) :
    Int.fract ((mech_l n : ℝ) * φ) = 1 - mech_r n * mech_a := by
  have hm := mul_lt_mul_of_pos_right (mech_r_lt n) mech_a_pos
  have hp := mul_pos (mech_r_pos n) mech_a_pos
  apply Int.fract_eq_iff.mpr
  refine ⟨by linarith [mech_a_lt], by linarith, ((n : ℤ) + (mech_l n : ℤ)), ?_⟩
  rw [mech_floor_mul]
  push_cast
  ring

private theorem mech_second_frac (n : ℕ) :
    Int.fract (((mech_l n + 1 : ℕ) : ℝ) * φ) = mech_a * (1 - mech_r n) := by
  have hn := mul_nonneg mech_a_pos.le (sub_nonneg.mpr (mech_r_lt n).le)
  have hm := mul_le_mul_of_nonneg_left (show 1 - mech_r n ≤ 1 by linarith [mech_r_pos n]) mech_a_pos.le
  apply Int.fract_eq_iff.mpr
  refine ⟨hn, by linarith [mech_a_lt], (n : ℤ) + (mech_l n : ℤ) + 2, ?_⟩
  push_cast
  rw [add_mul, one_mul, mech_floor_mul]
  unfold mech_a
  push_cast
  ring

private theorem mech_cut_succ (n : ℕ) :
    mech_cut (n + 1) = mech_cut n + if mech_w n = 0 then 2 else 1 := by
  unfold mech_cut
  rw [mech_l_step]
  have hp := mech_l_pos n
  change mech_l n + (if mech_b < mech_r n then 2 else 1) - 1 =
    mech_l n - 1 + (if (if mech_b < mech_r n then 0 else 1) = 0 then 2 else 1)
  split <;> simp <;> omega

private theorem mech_cut_zero : mech_cut 0 = 0 := by
  have h : mech_l 0 = 1 := by
    unfold mech_l
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor
    · simpa using Real.one_lt_goldenRatio.le
    · norm_num
      exact Real.goldenRatio_lt_two
  simp [mech_cut, h]

private theorem mech_w_cut (n : ℕ) : mech_w (mech_cut n) = 0 := by
  unfold mech_w
  apply if_pos
  have he : mech_cut n + 1 = mech_l n := by
    unfold mech_cut
    have := mech_l_pos n
    omega
  rw [he, mech_first_frac, mech_b_eq]
  have ht := mul_lt_mul_of_pos_right (mech_r_lt n) mech_a_pos
  linarith

private theorem mech_w_cut_next (n : ℕ) (h : mech_w n = 0) :
    mech_w (mech_cut n + 1) = 1 := by
  have hr : mech_b < mech_r n := by
    change (if mech_b < mech_r n then 0 else 1) = 0 at h
    split at h <;> omega
  unfold mech_w
  apply if_neg
  have he : mech_cut n + 1 + 1 = mech_l n + 1 := by
    unfold mech_cut
    have := mech_l_pos n
    omega
  rw [he, mech_second_frac]
  have ht : 1 - mech_r n < mech_a := by linarith [mech_b_eq]
  have hm := mul_lt_mul_of_pos_left ht mech_a_pos
  rw [← pow_two, mech_a_sq] at hm
  exact not_lt_of_ge hm.le

private def mech_atom (x : ℕ) : List ℕ := if x = 0 then [0, 1] else [0]

private noncomputable def mech_pref (n : ℕ) : List ℕ := (List.range n).map mech_w

private theorem mech_pref_succ (n : ℕ) :
    mech_pref (n + 1) = mech_pref n ++ [mech_w n] := by
  simp [mech_pref, List.range_succ]

private theorem mech_morph_pref (n : ℕ) :
    (mech_pref n).flatMap mech_atom = mech_pref (mech_cut n) := by
  induction n with
  | zero => simp [mech_pref, mech_cut_zero]
  | succ n ih =>
    rw [mech_pref_succ, List.flatMap_append, ih, mech_cut_succ, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases h : mech_w n = 0
    · rw [if_pos h, mech_pref_succ (mech_cut n + 1), mech_pref_succ (mech_cut n)]
      simp [mech_atom, h, mech_w_cut, mech_w_cut_next n h, List.append_assoc]
    · rw [if_neg h, mech_pref_succ]
      simp [mech_atom, h, mech_w_cut]

private theorem mech_s_sub : ∀ k, (OMA.S_oeis_a364648.s k).flatMap mech_atom =
      OMA.S_oeis_a364648.s (k + 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    change (OMA.S_oeis_a364648.s (k + 1) ++ OMA.S_oeis_a364648.s k).flatMap mech_atom =
      OMA.S_oeis_a364648.s (k + 2) ++ OMA.S_oeis_a364648.s (k + 1)
    rw [List.flatMap_append, mech_s_sub (k + 1), mech_s_sub k]

private theorem mech_s_pref (k : ℕ) : ∃ n, OMA.S_oeis_a364648.s k = mech_pref n := by
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    have h : mech_w 0 = 0 := by simpa [mech_cut_zero] using mech_w_cut 0
    simp [OMA.S_oeis_a364648.s, mech_pref, h]
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨mech_cut n, (mech_s_sub k).symm.trans (hn ▸ mech_morph_pref n)⟩

private theorem mech_s_len : ∀ k, k + 1 ≤ (OMA.S_oeis_a364648.s k).length
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have h₀ := mech_s_len k
    have h₁ := mech_s_len (k + 1)
    rw [OMA.S_oeis_a364648.s, List.length_append]
    omega

theorem f_mechanical (i : ℕ) :
    OMA.S_oeis_a364648.f i =
      if (Real.goldenRatio⁻¹)^2 < Int.fract (((i + 1 : ℕ) : ℝ) * Real.goldenRatio)
      then 0 else 1 := by
  change (OMA.S_oeis_a364648.s (i + 1)).getD i 0 = mech_w i
  obtain ⟨n, hn⟩ := mech_s_pref (i + 1)
  have hlen := mech_s_len (i + 1)
  rw [hn] at *
  have hi : i < n := by
    simpa [mech_pref] using (show i < (mech_pref n).length by omega)
  rw [List.getD_eq_getElem?_getD]
  have hh : i < (mech_pref n).length := by simpa [mech_pref]
  rw [List.getElem?_eq_getElem hh]
  simp [mech_pref]


open OMA.S_oeis_a364648

lemma f_if_phase (i : ℕ) :
    f i = if r^2 < phase (i+1) then 0 else 1 := f_mechanical i

lemma mono_iff_run (d i l : ℕ) : mono d i l ↔ Run d (i+1) l := by
  have hidx (j : ℕ) : i + j*d + 1 = i+1+j*d := by omega
  constructor
  · intro h
    by_cases hI : r^2 < phase (i+1)
    · apply Or.inl
      intro j hj
      have he := h j hj
      rw [f_if_phase, f_if_phase, hidx j, if_pos hI] at he
      have hh : r^2 < phase (i+1+j*d) := by
        by_contra! hn
        rw [if_neg (not_lt_of_ge hn)] at he
        omega
      exact ⟨hh, phase_lt _⟩
    · apply Or.inr
      intro j hj
      have he := h j hj
      rw [f_if_phase, f_if_phase, hidx j, if_neg hI] at he
      have hp : 0 < i+1+j*d := by omega
      have hn : ¬r^2 < phase (i+1+j*d) := by
        intro hh
        rw [if_pos hh] at he
        omega
      exact ⟨phase_pos hp, lt_of_le_of_ne (le_of_not_gt hn) (phase_avoid hp)⟩
  · intro h j hj
    have hL : 0 < l := by omega
    rcases h with h | h
    · obtain ⟨hh,_⟩ := h j hj
      obtain ⟨hi,_⟩ := h 0 hL
      simp only [Nat.zero_mul,Nat.add_zero] at hi
      rw [f_if_phase, f_if_phase, hidx j, if_pos hi, if_pos hh]
    · obtain ⟨_,hh⟩ := h j hj
      obtain ⟨_,hi⟩ := h 0 hL
      simp only [Nat.zero_mul,Nat.add_zero] at hi
      rw [f_if_phase, f_if_phase, hidx j, if_neg (not_lt_of_ge hi.le), if_neg (not_lt_of_ge hh.le)]

lemma a_eq_of_cert (d q l : ℕ) (hc : Cert d q l) : a d = q-1 := by
  have hq : 0 < q := hc.q_pos
  have hq' : q-1+1=q := by omega
  have hatt : mono d (q-1) l := by
    rw [mono_iff_run, hq']
    exact hc.attained
  have hMax : ∀ k : ℕ, (∃ i, mono d i k) → k ≤ l := by
    rintro k ⟨i,hi⟩
    exact hc.maximal (i+1) (by omega) k ((mono_iff_run _ _ _).mp hi)
  have hl : longest d = l := by
    unfold longest
    have hh : l ∈ {k : ℕ | ∃ i, mono d i k} := ⟨q-1, hatt⟩
    exact le_antisymm (csSup_le ⟨l,hh⟩ hMax) (le_csSup ⟨l,hMax⟩ hh)
  rw [a, hl]
  have hmem : q-1 ∈ {i : ℕ | mono d i l} := hatt
  have hMay : sInf {i : ℕ | mono d i l} ∈ {i : ℕ | mono d i l} := Nat.sInf_mem ⟨_,hmem⟩
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! h
  let x := sInf {i : ℕ | mono d i l}
  change x < q-1 at h
  have hx : Run d (x+1) l := (mono_iff_run _ _ _).mp hMay
  exact hc.earliest (x+1) (by omega) (by omega) hx

lemma target (n : ℕ) (hn : 0 < n) :
    a (Nat.fib (2 * n)) = Nat.fib (4 * n) - 1 ∧
    a (Nat.fib (2 * n + 1)) = Nat.fib (2 * n + 3) - 2 ∧
    a (Nat.fib (6 * n) / 2) = Nat.fib (6 * n + 3) / 2 - 1 ∧
    a (Nat.fib (6 * n - 3) / 2) = Nat.fib (6 * n) / 2 - 2 := by
  have hEven : Even (2*n) := ⟨n, by omega⟩
  have hOdd : Odd (2*n+1) := ⟨n, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := a_eq_of_cert _ _ _ (full_even_cert (2*n) (by omega) hEven)
    simpa only [show 2*(2*n)=4*n by omega] using hh
  · have hh := a_eq_of_cert _ _ _ (full_odd_cert (2*n+1) (by omega) hOdd)
    simpa only [show 2*n+1+2=2*n+3 by omega, Nat.sub_sub] using hh
  · have he : Even (3*(2*n)) := ⟨3*n,by omega⟩
    have hh := a_eq_of_cert _ _ _ (half_even_cert (2*n) (by omega) he)
    simpa only [show 3*(2*n)=6*n by omega] using hh
  · by_cases hN : n = 1
    · subst n
      change a 1 = 2
      have hh := a_eq_of_cert _ _ _ (full_even_cert 2 (by omega) ⟨1,by omega⟩)
      change a 1 = 2 at hh
      exact hh
    · have ho : Odd (3*(2*n-1)) := ⟨3*n-2,by omega⟩
      have hh := a_eq_of_cert _ _ _ (half_odd_cert (2*n-1) (by omega) ho)
      simpa only [show 3*(2*n-1)+3=6*n by omega,
        show 3*(2*n-1)=6*n-3 by omega, show 6*n-3+3=6*n by omega, Nat.sub_sub] using hh


end A364648Work

-- Coordinated by @parthag2211 with AI proof assistance.
theorem OMA.solution : type_of% @OMA.S_oeis_a364648.main :=
  A364648Work.target
