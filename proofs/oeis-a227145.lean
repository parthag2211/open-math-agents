import OMAStatements.S_oeis_a227145
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Fib.Basic

/-!
The substitution description follows Celaya and Ruskey, arXiv:1307.0153, §5.2.
The Fibonacci-index identity was also proved by Burcsi, Celaya and Ruskey, Corollary 2.2
(https://sites.math.rutgers.edu/~zeilberg/akherim/ruskey15.pdf). Here the odd-indexed identity
follows by removing the final zero at each prefix expansion. For Shallit’s asymptotic
conjecture, the deviation from the dominant eigendirection contracts at each expansion,
up to the length of an incomplete substitution block.
-/
namespace A227145Work

def atom (x : ℕ) : List ℕ := (x + 1) :: List.replicate (x + 1) 0

def morph (W : List ℕ) := W.flatMap atom

def word : ℕ → List ℕ
  | 0 => []
  | k + 1 => 0 :: morph (word k)

def count (W : List ℕ) := W.countP (fun x => 0 < x)

lemma morph_app (P Q : List ℕ) : morph (P ++ Q) = morph P ++ morph Q :=
  List.flatMap_append

lemma morph_cons (x : ℕ) (W : List ℕ) : morph (x :: W) = atom x ++ morph W := rfl

lemma atom_len (x : ℕ) : (atom x).length = x + 2 := by
  simp [atom, Nat.add_assoc]

lemma morph_len_ge (W : List ℕ) : W.length ≤ (morph W).length := by
  induction W with
  | nil => simp
  | cons x W ih =>
    rw [morph_cons, List.length_append, atom_len, List.length_cons]
    omega

lemma word_prefix_succ (k : ℕ) : (word k).IsPrefix (word (k + 1)) := by
  induction k with
  | zero => exact ⟨word 1, rfl⟩
  | succ k ih =>
    obtain ⟨rest, h⟩ := ih
    refine ⟨morph rest, ?_⟩
    change (0 :: morph (word k)) ++ morph rest = 0 :: morph (word (k + 1))
    rw [← h, morph_app, List.cons_append]

lemma word_prefix {i j : ℕ} (h : i ≤ j) : (word i).IsPrefix (word j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih => exact ih.trans (word_prefix_succ j)

lemma word_length_ge (n : ℕ) : n ≤ (word n).length := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h := morph_len_ge (word n)
    change n + 1 ≤ (morph (word n)).length + 1
    omega

lemma word_take_eq (n i j : ℕ) (h : n ≤ (word i).length) (hij : i ≤ j) :
    (word i).take n = (word j).take n := by
  obtain ⟨rest, hr⟩ := word_prefix hij
  rw [← hr, List.take_append_of_le_length h]

lemma word_take_eq_of_length (n i j : ℕ) (hi : n ≤ (word i).length)
    (hj : n ≤ (word j).length) : (word i).take n = (word j).take n := by
  rcases le_total i j with h | h
  · exact word_take_eq n i j hi h
  · exact (word_take_eq n j i hj h).symm

def C (n : ℕ) : ℕ := count ((word n).take n)

def Z (n : ℕ) : ℕ := (word n).getD (n - 1) 0

lemma count_eq (n N : ℕ) (h : n ≤ N) :
    count ((word n).take n) = count ((word N).take n) := by
  rw [word_take_eq n n N (word_length_ge n) h]

lemma C_eq (n N : ℕ) (h : n ≤ (word N).length) :
    C n = count ((word N).take n) :=
  congrArg count (word_take_eq_of_length n n N (word_length_ge n) h)

lemma Z_eq (n N : ℕ) (hp : 0 < n) (h : n ≤ (word N).length) :
    Z n = (word N).getD (n - 1) 0 := by
  simp only [Z, List.getD_eq_getElem?_getD]
  rcases le_total n N with hnn | hnn
  · obtain ⟨rest, hr⟩ := word_prefix hnn
    rw [← hr, List.getElem?_append_left (by have := word_length_ge n; omega)]
  · obtain ⟨rest, hr⟩ := word_prefix hnn
    rw [← hr, List.getElem?_append_left (by omega)]

lemma count_app (P Q : List ℕ) : count (P ++ Q) = count P + count Q :=
  List.countP_append

lemma count_cons (x : ℕ) (P : List ℕ) : count (x :: P) = count P + if 0 < x then 1 else 0 := by
  simp [count, List.countP_cons]

lemma count_zeros (n : ℕ) : count (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, count_cons, ih]

lemma count_atom (x : ℕ) : count (atom x) = 1 := by
  simp [atom, count_cons, count_zeros]

lemma count_morph (W : List ℕ) : count (morph W) = W.length := by
  induction W with
  | nil => rfl
  | cons x W ih => rw [morph_cons, count_app, count_atom, ih, List.length_cons, Nat.add_comm]

lemma C_zero : C 0 = 0 := rfl
lemma C_one : C 1 = 0 := rfl
lemma Z_one : Z 1 = 0 := rfl

lemma C_step (n : ℕ) : C (n + 1) = C n + if 0 < Z (n + 1) then 1 else 0 := by
  let W := word (n + 1)
  have hW : n < W.length := word_length_ge (n + 1)
  have ht := List.take_add_one (l := W) (i := n)
  have hget : W[n]? = some (Z (n + 1)) := by
    simp [W, Z, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hW]
  rw [hget] at ht
  change count (W.take (n + 1)) = _
  rw [C_eq n (n + 1) (Nat.le_trans (Nat.le_succ n) (word_length_ge _)), ht, Option.toList_some, count_app]
  simp [W, count]

lemma C_le (n : ℕ) : C n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [C_step]
    split <;> omega

lemma C_lt {n : ℕ} (hn : 0 < n) : C n < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [C_one]
    | succ n => rw [C_step]; specialize ih (Nat.succ_pos n); split <;> omega

lemma block_exists (W : List ℕ) (i : ℕ) (hi : i < (morph W).length) :
    ∃ (P S : List ℕ) (x r : ℕ),
      W = P ++ x :: S ∧ i = (morph P).length + r ∧ r < x + 2 := by
  induction W generalizing i with
  | nil => simp [morph] at hi
  | cons x W ih =>
    rw [morph_cons, List.length_append, atom_len] at hi
    by_cases h : i < x + 2
    · exact ⟨[], W, x, i, rfl, by simp [morph], h⟩
    · obtain ⟨P, S, y, r, he, hj, hr⟩ := ih (i - (x + 2)) (by omega)
      refine ⟨x :: P, S, y, r, by simp [he], ?_, hr⟩
      rw [morph_cons, List.length_append, atom_len]
      omega

lemma take_atom_count (x r : ℕ) : count ((atom x).take (r + 1)) = 1 := by
  simp [atom, List.take_succ_cons, count_cons, List.take_replicate, count_zeros]

lemma get_atom (x r : ℕ) (hr : r < x + 2) :
    (atom x).getD r 0 = if r = 0 then x + 1 else 0 := by
  cases r with
  | zero => simp [atom]
  | succ r =>
    have h : r < x + 1 := by omega
    rw [List.getD_eq_getElem?_getD]
    simp [atom, h]

lemma block_data (d : ℕ) (P S : List ℕ) (x r : ℕ)
    (hw : word d = P ++ x :: S) (hr : r < x + 2) :
    let n := (morph P).length + r + 2
    C n = P.length + 1 ∧ Z n = (if r = 0 then x + 1 else 0) ∧ Z (P.length + 1) = x := by
  dsimp
  have hW : word (d + 1) = 0 :: (morph P ++ atom x ++ morph S) := by
    rw [word, hw, morph_app, morph_cons, List.append_assoc]
  have hbound : (morph P).length + r + 2 ≤ (word (d + 1)).length := by
    rw [hW, List.length_cons, List.length_append, List.length_append, atom_len]; omega
  have hbound' : P.length + 1 ≤ (word d).length := by
    rw [hw, List.length_append, List.length_cons]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [C_eq _ _ hbound, hW]
    have hstep : (morph P).length + r + 2 = ((morph P).length + r + 1) + 1 := by omega
    rw [hstep, List.take_succ_cons, count_cons]
    simp only [lt_self_iff_false, ↓reduceIte, Nat.add_zero]
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      show (morph P).length + r + 1 - (morph P).length = r + 1 by omega,
      List.take_append_of_le_length (by rw [atom_len]; omega),
      count_app, count_morph, take_atom_count]
  · rw [Z_eq _ _ (by omega) hbound, hW]
    have hstep : (morph P).length + r + 2 - 1 = ((morph P).length + r) + 1 := by omega
    rw [hstep, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.append_assoc,
      List.getElem?_append_right (by omega),
      show (morph P).length + r - (morph P).length = r by omega,
      List.getElem?_append_left (by rw [atom_len]; exact hr),
      ← List.getD_eq_getElem?_getD, get_atom x r hr]
  · rw [Z_eq _ _ (by omega) hbound', hw, show P.length + 1 - 1 = P.length by omega,
      List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    simp

lemma position_data (d n : ℕ) (hn : 2 ≤ n) (hbound : n ≤ (word (d + 1)).length) :
    ∃ (P S : List ℕ) (x r : ℕ), word d = P ++ x :: S ∧
      n = (morph P).length + r + 2 ∧ r < x + 2 := by
  have hW : (word (d + 1)).length = (morph (word d)).length + 1 := rfl
  obtain ⟨P, S, x, r, hw, hi, hr⟩ := block_exists (word d) (n - 2) (by omega)
  exact ⟨P, S, x, r, hw, by omega, hr⟩

lemma Z_parent {n : ℕ} (h : 0 < Z n) : Z (C n) + 1 = Z n := by
  have hn : 2 ≤ n := by
    by_contra! hn
    have hp : n = 0 ∨ n = 1 := by omega
    rcases hp with rfl | rfl
    · exact (by decide : ¬ 0 < Z 0) h
    · exact (by decide : ¬ 0 < Z 1) h
  obtain ⟨P, S, x, r, hw, hi, hr⟩ :=
    position_data n n hn (Nat.le_trans (Nat.le_succ n) (word_length_ge (n + 1)))
  obtain ⟨hc, hz, hparent⟩ := block_data n P S x r hw hr
  rw [← hi] at hc hz
  rw [hc, hparent, hz]
  split <;> simp_all

lemma Iterate_step (j n : ℕ) :
    (C^[j + 1]) (n + 1) = (C^[j + 1]) n + if j + 1 ≤ Z (n + 1) then 1 else 0 := by
  induction j generalizing n with
  | zero =>
    simpa [Nat.succ_le_iff] using C_step n
  | succ j ih =>
    rw [Function.iterate_succ_apply C (j + 1) (n + 1),
      Function.iterate_succ_apply C (j + 1) n]
    by_cases h : 0 < Z (n + 1)
    · have hC : C (n + 1) = C n + 1 := by rw [C_step, if_pos h]
      have hz := Z_parent h
      rw [hC] at hz ⊢
      rw [ih]
      have heq : (j + 1 ≤ Z (C n + 1)) ↔ (j + 1 + 1 ≤ Z (n + 1)) := by omega
      simp only [heq]
    · have hC : C (n + 1) = C n := by simp [C_step, h]
      rw [hC, if_neg (by omega)]
      simp

lemma equal_prefix_of_len {P Q S T : List ℕ} (h : P ++ S = Q ++ T)
    (hL : P.length = Q.length) : P = Q := by
  have hh := congrArg (List.take P.length) h
  rwa [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl,
    List.take_append_of_le_length hL.le, List.take_of_length_le hL.ge] at hh

lemma block_hit_iff (d n : ℕ) (P S : List ℕ) (x r : ℕ)
    (hw : word d = P ++ x :: S) (hi : n = (morph P).length + r + 2)
    (hr : r < x + 2) (j : ℕ) (hj0 : 0 < j) (hjn : j < n) :
    j ≤ Z (n - j) ↔ j = r := by
  constructor
  · intro hJ
    have hnj : 2 ≤ n - j := by
      by_contra! hh
      have hh' : n - j = 1 := by omega
      rw [hh', Z_one] at hJ
      omega
    have hbound : n - j ≤ (word (d + 1)).length := by
      rw [word, hw, morph_app, morph_cons, List.length_cons,
        List.length_append, List.length_append, atom_len]
      omega
    obtain ⟨Q, T, y, s, hQ, hm, hs⟩ := position_data d (n - j) hnj hbound
    obtain ⟨_, hz, _⟩ := block_data d Q T y s hQ hs
    rw [← hm] at hz
    by_cases hS : s = 0
    · subst s
      simp only [↓reduceIte] at hz
      have hjB : j < y + 2 := by omega
      have hjN : n = (morph Q).length + j + 2 := by omega
      obtain ⟨hcj, _, _⟩ := block_data d Q T y j hQ hjB
      obtain ⟨hcr, _, _⟩ := block_data d P S x r hw hr
      rw [← hi] at hcr
      rw [← hjN, hcr] at hcj
      have hPQ : P = Q := equal_prefix_of_len (hw.symm.trans hQ) (by omega)
      subst Q
      omega
    · rw [if_neg hS] at hz
      omega
  · intro h
    subst j
    have hM : n - r = (morph P).length + 0 + 2 := by omega
    obtain ⟨_, hz, _⟩ := block_data d P S x 0 hw (by omega)
    rw [hM, hz]
    simp only [↓reduceIte]
    omega

open scoped BigOperators

def B (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (C^[j + 1]) (n - (j + 1))

lemma iter_C_zero (j : ℕ) : (C^[j]) 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, C_zero, ih]

lemma B_step (n : ℕ) : B (n + 1) = B n +
    ∑ j ∈ Finset.range n, (if j + 1 ≤ Z (n - j) then 1 else 0) := by
  unfold B
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, iter_C_zero, Nat.add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hJ := Finset.mem_range.mp hj
  have h : n + 1 - (j + 1) = n - (j + 1) + 1 := by omega
  rw [h, Iterate_step, show n - (j + 1) + 1 = n - j by omega]

lemma CB (n : ℕ) (hn : 1 ≤ n) : C n + B n + 1 = n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hN ih =>
    obtain ⟨P, S, x, r, hw, hi, hr⟩ := position_data n (n + 1) (by omega) (word_length_ge _)
    obtain ⟨_, hz, _⟩ := block_data n P S x r hw hr
    rw [← hi] at hz
    have hIndicator : ∑ j ∈ Finset.range n, (if j + 1 ≤ Z (n - j) then 1 else 0)
        = if r = 0 then 0 else 1 := by
      calc
        _ = ∑ j ∈ Finset.range n, (if j + 1 = r then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hJ := Finset.mem_range.mp hj
          have he := block_hit_iff n (n + 1) P S x r hw hi hr (j + 1) (by omega) (by omega)
          simp only [show n - j = n + 1 - (j + 1) by omega, he]
        _ = _ := by
          by_cases hR : r = 0
          · simp [hR]
          · have hR' : r - 1 < n := by omega
            rw [if_neg hR]
            rw [Finset.sum_eq_single (r - 1)]
            · simp [show r - 1 + 1 = r by omega]
            · intro b hb hbne
              simp [show b + 1 ≠ r by omega]
            · intro hf
              exact (hf (Finset.mem_range.mpr hR')).elim
    rw [C_step, hz, B_step, hIndicator]
    by_cases h : r = 0 <;> simp [h] <;> omega


open OMA.S_oeis_a227145
open scoped BigOperators

lemma seqList_len (n : ℕ) : (seqList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seqList, List.length_append, ih]
    rfl

lemma iteration_eq_of_local (f : ℕ → ℕ) (lim : ℕ) (h : ∀ i, i ≤ lim → f i = C i)
    (j i : ℕ) (hi : i ≤ lim) : (f^[j]) i = (C^[j]) i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply f, Function.iterate_succ_apply C, h i hi]
    exact ih (C i) ((C_le i).trans hi)

lemma CB_short (n : ℕ) :
    C (n + 1) + (∑ j ∈ Finset.range n, (C^[j+1]) (n + 1 - (j + 1))) + 1 = n + 1 := by
  have h := CB (n + 1) (by omega)
  simpa only [B, Finset.sum_range_succ, Nat.sub_self, iter_C_zero, Nat.add_zero] using h

lemma seqList_matches (n i : ℕ) (hi : i ≤ n) :
    (seqList n).getD i 0 = (C i : ℤ) := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    have hLen := seqList_len n
    by_cases hn : i ≤ n
    · rw [seqList, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih i hn
    · have h : i = n + 1 := by omega
      subst i
      rw [seqList, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hLen, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      by_cases h0 : n = 0
      · subst n
        rfl
      · rw [if_neg (by omega), show n + 1 - 1 = n by omega]
        have hs :
            (∑ j ∈ Finset.range n,
              ((((fun y : ℕ => ((seqList n).getD y 0).toNat)^[j + 1]) (n + 1 - (j + 1))) : ℤ))
            = (∑ j ∈ Finset.range n, (C^[j + 1]) (n + 1 - (j + 1)) : ℕ) := by
          push_cast
          apply Finset.sum_congr rfl
          intro j hj
          exact congrArg (fun k : ℕ => (k : ℤ))
            (iteration_eq_of_local (fun y : ℕ => ((seqList n).getD y 0).toNat) n (by
              intro i hi
              rw [ih i hi, Int.toNat_natCast]) (j + 1) (n - j) (by omega))
        rw [hs]
        have hh : ((C (n + 1) : ℤ) + (∑ j ∈ Finset.range n, (C^[j+1]) (n + 1 - (j + 1)) : ℕ))
            + 1 = (n : ℤ) + 1 := by exact_mod_cast CB_short n
        omega

lemma a_eq_C (n : ℕ) : OMA.S_oeis_a227145.a n = (C n : ℤ) :=
  seqList_matches n n le_rfl


lemma morph_len_sum (W : List ℕ) : (morph W).length = 2 * W.length + W.sum := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    rw [morph_cons, List.length_append, atom_len, List.length_cons, List.sum_cons, ih]
    omega

lemma morph_sum (W : List ℕ) : (morph W).sum = W.length + W.sum := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    rw [morph_cons, List.sum_append, ih, List.length_cons, List.sum_cons]
    have h : (atom x).sum = x + 1 := by simp [atom]
    rw [h]
    omega

lemma word_len_sum (k : ℕ) :
    (word k).length = Nat.fib (2*k) ∧
      (word k).sum + 1 + Nat.fib (2*k) = Nat.fib (2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h₁ : Nat.fib (2*k+2) = Nat.fib (2*k) + Nat.fib (2*k+1) := Nat.fib_add_two
    have h₂ : Nat.fib (2*k+1+2) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := Nat.fib_add_two
    rw [show 2*(k+1) = 2*k+2 by omega, show 2*k+2+1 = 2*k+1+2 by omega,
      word, List.length_cons, morph_len_sum, List.sum_cons, morph_sum, Nat.zero_add]
    omega

lemma C_word (k : ℕ) : C ((word (k+1)).length) = (word k).length := by
  rw [C_eq _ (k + 1) le_rfl, List.take_of_length_le le_rfl,
    word, count_cons, count_morph]
  simp

lemma morph_zero_tail {W : List ℕ} (h : W ≠ []) :
    ∃ V, morph W = V ++ [0] := by
  induction W with
  | nil => contradiction
  | cons x W ih =>
    cases W with
    | nil =>
      refine ⟨(x + 1) :: List.replicate x 0, ?_⟩
      unfold morph
      simp [atom, List.replicate_succ']
    | cons y S =>
      obtain ⟨V, hv⟩ := ih (by simp)
      refine ⟨atom x ++ V, ?_⟩
      rw [morph_cons, hv, List.append_assoc]

lemma morph_trim_len_sum_count {W : List ℕ} (h : W ≠ []) :
    ((morph W).dropLast).length + 1 = 2 * W.length + W.sum ∧
    ((morph W).dropLast).sum = W.length + W.sum ∧
    count ((morph W).dropLast) = W.length := by
  obtain ⟨V, hv⟩ := morph_zero_tail h
  have h1 := morph_len_sum W
  have h2 := morph_sum W
  have h3 := count_morph W
  rw [hv, List.length_append] at h1
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1
  rw [hv, List.sum_append] at h2
  simp at h2
  rw [hv, count_app] at h3
  have hZero : count [0] = 0 := rfl
  rw [hZero, Nat.add_zero] at h3
  simpa only [hv, List.dropLast_concat] using And.intro h1 (And.intro h2 h3)

def oddWord : ℕ → List ℕ
  | 0 => [0]
  | k+1 => 0 :: (morph (oddWord k)).dropLast

lemma oddWord_ne (k : ℕ) : oddWord k ≠ [] := by cases k <;> simp [oddWord]

lemma oddWord_prefix (k : ℕ) : (oddWord k).IsPrefix (word (k+1)) := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨V, hV⟩ := morph_zero_tail (oddWord_ne k)
    refine ⟨[0] ++ morph R, ?_⟩
    change (0 :: (morph (oddWord k)).dropLast) ++ ([0] ++ morph R) =
      0 :: morph (word (k+1))
    rw [← hR, morph_app, hV, List.dropLast_concat, List.cons_append, List.append_assoc]

lemma oddWord_len_sum (k : ℕ) : (oddWord k).length = Nat.fib (2*k+1) ∧
    (oddWord k).sum + Nat.fib (2*k+1) = Nat.fib (2*k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h₁ : Nat.fib (2*k+1+2) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := Nat.fib_add_two
    have h₂ : Nat.fib (2*k+2+2) = Nat.fib (2*k+2) + Nat.fib (2*k+2+1) := Nat.fib_add_two
    have htrim := morph_trim_len_sum_count (oddWord_ne k)
    rw [show 2*k+2+1 = 2*k+1+2 by omega] at h₂
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, show 2*(k+1)+2 = 2*k+2+2 by omega,
      oddWord, List.length_cons, List.sum_cons, Nat.zero_add]
    omega

lemma C_oddWord (k : ℕ) : C ((oddWord (k+1)).length) = (oddWord k).length := by
  obtain ⟨S, hS⟩ := oddWord_prefix (k + 1)
  have hd : (oddWord (k + 1)).length ≤ (word ((k + 1) + 1)).length := by
    rw [← hS, List.length_append]; omega
  rw [C_eq _ _ hd, ← hS, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
  have h := (morph_trim_len_sum_count (oddWord_ne k)).2.2
  simp [oddWord, count_cons, h]

lemma C_fib (n : ℕ) (hn : 1 < n) : C (Nat.fib n) = Nat.fib (n - 2) := by
  let k := (n - 2) / 2
  have h : n = 2*(k+1) ∨ n = 2*(k+1)+1 := by dsimp [k]; omega
  rcases h with h | h
  · rw [h, ← (word_len_sum (k+1)).1, C_word, (word_len_sum k).1,
      show 2*(k+1)-2 = 2*k by omega]
  · rw [h, ← (oddWord_len_sum (k+1)).1, C_oddWord, (oddWord_len_sum k).1,
      show 2*(k+1)+1-2 = 2*k+1 by omega]


private theorem asym_atom_len (x : ℕ) : (atom x).length = x + 2 := by simp [atom]

private theorem asym_atom_sum (x : ℕ) : (atom x).sum = x + 1 := by simp [atom]

private theorem asym_atom_count (x : ℕ) : count (atom x) = 1 := by
  simp [count, atom, List.countP_replicate]

private theorem asym_morph_cons (x : ℕ) (W : List ℕ) :
    morph (x :: W) = atom x ++ morph W := by simp [morph]

private theorem asym_morph_len (W : List ℕ) : (morph W).length = W.sum + 2 * W.length := by
  induction W with
  | nil => simp [morph]
  | cons x W ih =>
    rw [asym_morph_cons, List.length_append, asym_atom_len, ih]
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem asym_morph_sum (W : List ℕ) : (morph W).sum = W.sum + W.length := by
  induction W with
  | nil => simp [morph]
  | cons x W ih =>
    rw [asym_morph_cons, List.sum_append_nat, asym_atom_sum, ih]
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem asym_morph_count (W : List ℕ) : count (morph W) = W.length := by
  induction W with
  | nil => simp [morph, count]
  | cons x W ih =>
    rw [asym_morph_cons]
    unfold count at *
    rw [List.countP_append]
    change count (atom x) + count (morph W) = (x :: W).length
    change count (morph W) = W.length at ih
    rw [asym_atom_count, ih, List.length_cons, Nat.add_comm]

private theorem asym_word_digit (k : ℕ) : ∀ x ∈ word k, x ≤ k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    intro x hx
    rw [word, List.mem_cons] at hx
    rcases hx with rfl | h
    · omega
    · change x ∈ (word k).flatMap atom at h
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp h
      have hb := ih y hy
      simp only [atom, List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have h0 := (List.mem_replicate.mp hx).2
        omega

private theorem asym_take_sum (W : List ℕ) (n : ℕ) : (W.take n).sum ≤ W.sum := by
  have h := congrArg List.sum (List.take_append_drop n W)
  rw [List.sum_append_nat] at h
  omega

private theorem asym_split (L : List ℕ) (k n : ℕ) (hb : ∀ x ∈ L, x ≤ k) :
    ∃ Q R : List ℕ, Q.IsPrefix L ∧ (morph L).take n = morph Q ++ R ∧
      R.length ≤ k + 2 ∧ R.sum ≤ k + 1 := by
  induction L generalizing n with
  | nil => exact ⟨[], [], List.nil_prefix, by simp [morph], by simp, by simp⟩
  | cons x L ih =>
    have hx := hb x (by simp)
    by_cases hn : n ≤ (atom x).length
    · refine ⟨[], (atom x).take n, List.nil_prefix, ?_, ?_, ?_⟩
      · rw [asym_morph_cons, List.take_append_of_le_length hn]
        simp [morph]
      · have h := List.length_take_le' n (atom x)
        rw [asym_atom_len] at h
        omega
      · have h := asym_take_sum (atom x) n
        rw [asym_atom_sum] at h
        omega
    · have hb' (y : ℕ) (h : y ∈ L) : y ≤ k := hb y (by simp [h])
      obtain ⟨Q, R, hp, he, hl, hs⟩ := ih (n - (atom x).length) hb'
      refine ⟨x :: Q, R, (List.cons_prefix_cons.mpr ⟨rfl, hp⟩), ?_, hl, hs⟩
      rw [asym_morph_cons, List.take_append, List.take_of_length_le (by omega), he,
        asym_morph_cons, List.append_assoc]

private noncomputable def asym_a : ℝ := (Real.sqrt 5 - 1) / 2
private noncomputable def asym_b : ℝ := 1 - asym_a

private theorem asym_consts :
    0 < asym_a ∧ asym_a ≤ 1 ∧ 0 < asym_b ∧ asym_b ≤ 1 / 2 ∧
      asym_a ^ 2 = asym_b := by
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hlo : 2 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < 3 := by nlinarith
  unfold asym_b asym_a
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  nlinarith

private noncomputable def asym_D (W : List ℕ) : ℝ := (W.sum : ℝ) - asym_a * (W.length : ℝ)
private noncomputable def asym_C (W : List ℕ) : ℝ := (count W : ℝ) - asym_b * (W.length : ℝ)

private theorem asym_D_append (U V : List ℕ) : asym_D (U ++ V) = asym_D U + asym_D V := by
  simp only [asym_D, List.sum_append_nat, List.length_append, Nat.cast_add]
  ring

private theorem asym_count_append (U V : List ℕ) : count (U ++ V) = count U + count V := by
  exact List.countP_append

private theorem asym_C_append (U V : List ℕ) : asym_C (U ++ V) = asym_C U + asym_C V := by
  simp only [asym_C, asym_count_append, List.length_append, Nat.cast_add]
  ring

private theorem asym_D_morph (W : List ℕ) : asym_D (morph W) = asym_b * asym_D W := by
  have ha := asym_consts.2.2.2.2
  have hb : asym_b = 1 - asym_a := rfl
  have hc : 1 - 2 * asym_a = -(asym_b * asym_a) := by
    rw [hb]; nlinarith
  simp only [asym_D, asym_morph_sum, asym_morph_len, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    (W.sum : ℝ) + (W.length : ℝ) - asym_a * ((W.sum : ℝ) + 2 * (W.length : ℝ)) =
        (1 - asym_a) * (W.sum : ℝ) + (1 - 2 * asym_a) * (W.length : ℝ) := by ring
    _ = asym_b * ((W.sum : ℝ) - asym_a * (W.length : ℝ)) := by rw [hc]; unfold asym_b; ring

private theorem asym_C_morph (W : List ℕ) : asym_C (morph W) = -asym_b * asym_D W := by
  have ha := asym_consts.2.2.2.2
  have hb : asym_b = 1 - asym_a := rfl
  have hc : 1 - 2 * asym_b = asym_b * asym_a := by
    rw [hb]; nlinarith
  simp only [asym_C, asym_D, asym_morph_count, asym_morph_len, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    (W.length : ℝ) - asym_b * ((W.sum : ℝ) + 2 * (W.length : ℝ)) =
        -asym_b * (W.sum : ℝ) + (1 - 2 * asym_b) * (W.length : ℝ) := by ring
    _ = -asym_b * ((W.sum : ℝ) - asym_a * (W.length : ℝ)) := by rw [hc]; ring

private theorem asym_D_zero : |asym_D [0]| ≤ 1 := by
  have ha := asym_consts
  have hh : asym_D [0] = -asym_a := by simp [asym_D]
  rw [hh, abs_neg, abs_of_nonneg ha.1.le]
  exact ha.2.1

private theorem asym_C_zero : |asym_C [0]| ≤ 1 := by
  have hb := asym_consts
  have hh : asym_C [0] = -asym_b := by simp [asym_C, count]
  rw [hh, abs_neg, abs_of_nonneg hb.2.2.1.le]
  linarith [hb.2.2.2.1]

private theorem asym_tail (R : List ℕ) (k : ℕ) (hl : R.length ≤ k + 2)
    (hs : R.sum ≤ k + 1) :
    |asym_D R| ≤ 2 * (k : ℝ) + 4 ∧ |asym_C R| ≤ 2 * (k : ℝ) + 4 := by
  have ha := asym_consts
  have hl' : (R.length : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hl
  have hs' : (R.sum : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hs
  have hc' : (count R : ℝ) ≤ R.length := by exact_mod_cast (List.countP_le_length (p := fun x : ℕ => 0 < x) (l := R))
  have hh : 0 ≤ (R.length : ℝ) := by positivity
  have hk : 0 ≤ (k : ℝ) := by positivity
  constructor
  · unfold asym_D
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg ha.1.le hh,
      mul_nonneg (sub_nonneg.mpr ha.2.1) hh, show 0 ≤ (R.sum : ℝ) by positivity]
  · unfold asym_C
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg ha.2.2.1.le hh,
      mul_nonneg (show 0 ≤ 1 - asym_b by linarith [ha.2.2.2.1]) hh,
      show 0 ≤ (count R : ℝ) by positivity]

private theorem asym_bounds (k n : ℕ) :
    |asym_D ((word k).take n)| ≤ 6 * (k : ℝ) ∧
      |asym_C ((word k).take n)| ≤ 6 * (k : ℝ) := by
  induction k generalizing n with
  | zero => simp [word, asym_D, asym_C, count]
  | succ k ih =>
    cases n with
    | zero =>
      simp only [List.take_zero, asym_D, asym_C, List.sum_nil, List.length_nil, count,
        List.countP_nil, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
      constructor <;> positivity
    | succ n =>
      obtain ⟨Q, R, hp, he, hl, hs⟩ := asym_split (word k) k n (asym_word_digit k)
      have hp' : Q = (word k).take Q.length := List.prefix_iff_eq_take.mp hp
      have hQ : |asym_D Q| ≤ 6 * (k : ℝ) := by rw [hp']; exact (ih _).1
      have hda := (asym_tail R k hl hs).1
      have hca := (asym_tail R k hl hs).2
      have heq : (word (k + 1)).take (n + 1) = [0] ++ (morph Q ++ R) := by
        simp [word, he]
      rw [heq, asym_D_append, asym_D_append, asym_D_morph, asym_C_append, asym_C_append, asym_C_morph]
      have hb := asym_consts.2.2.1.le
      have hbb := asym_consts.2.2.2.1
      have hprod : asym_b * |asym_D Q| ≤ 3 * (k : ℝ) := by
        calc
          asym_b * |asym_D Q| ≤ (1 / 2 : ℝ) * (6 * (k : ℝ)) :=
            mul_le_mul hbb hQ (abs_nonneg _) (by norm_num)
          _ = 3 * (k : ℝ) := by ring
      constructor
      · calc
          |asym_D [0] + (asym_b * asym_D Q + asym_D R)| ≤
              |asym_D [0]| + (|asym_b * asym_D Q| + |asym_D R|) :=
            (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
          _ ≤ 6 * ((k + 1 : ℕ) : ℝ) := by
            rw [abs_mul, abs_of_nonneg hb, Nat.cast_succ]
            linarith [asym_D_zero, show 0 ≤ (k : ℝ) by positivity]
      · calc
          |asym_C [0] + (-asym_b * asym_D Q + asym_C R)| ≤
              |asym_C [0]| + (|-asym_b * asym_D Q| + |asym_C R|) :=
            (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
          _ ≤ 6 * ((k + 1 : ℕ) : ℝ) := by
            rw [abs_mul, abs_neg, abs_of_nonneg hb, Nat.cast_succ]
            linarith [asym_C_zero, show 0 ≤ (k : ℝ) by positivity]

private theorem asym_word_prefix_succ (k : ℕ) : (word k).IsPrefix (word (k + 1)) := by
  induction k with
  | zero => exact List.nil_prefix
  | succ k ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨morph W, ?_⟩
    change (0 :: morph (word k)) ++ morph W = 0 :: morph (word (k + 1))
    simp only [List.cons_append, List.cons.injEq, true_and]
    change (word k).flatMap atom ++ W.flatMap atom = (word (k + 1)).flatMap atom
    rw [← List.flatMap_append, hW]

private theorem asym_word_prefix {a b : ℕ} (h : a ≤ b) : (word a).IsPrefix (word b) := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (asym_word_prefix_succ _)

private theorem asym_word_length_pow (k : ℕ) : 2 ^ k ≤ (word (k + 1)).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, word, List.length_cons, asym_morph_len]
    omega

private theorem asym_sq_le_pow (t : ℕ) (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 4 ≤ t
    · have hi := ih h
      have hmul := Nat.mul_le_mul_right t h
      have hsq : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
      rw [pow_succ 2 t]
      omega
    · have h3 : t = 3 := by omega
      subst t
      decide

private theorem asym_discrepancy (n : ℕ) (hn : 16 ≤ n) :
    |(count ((word n).take n) : ℝ) - (n : ℝ) * asym_b| ≤ 6 * ((Nat.sqrt n : ℝ) + 2) := by
  let t := Nat.sqrt n
  have ht : 4 ≤ t := Nat.le_sqrt'.2 hn
  have hmul := Nat.mul_le_mul_right t ht
  have hlow : t + 2 ≤ n := by
    have hsq : t ^ 2 ≤ n := Nat.sqrt_le' n
    have hle : t + 2 ≤ t ^ 2 := by nlinarith
    exact hle.trans hsq
  have hhigh : n ≤ (word (t + 2)).length := by
    have hsq : n < (t + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have h4 : 4 ≤ t + 1 := by omega
    exact (hsq.le.trans (asym_sq_le_pow (t + 1) h4)).trans (asym_word_length_pow (t + 1))
  obtain ⟨W, hW⟩ := asym_word_prefix hlow
  have he : (word n).take n = (word (t + 2)).take n := by
    rw [← hW, List.take_append_of_le_length hhigh]
  have hlen : ((word (t + 2)).take n).length = n := List.length_take_of_le hhigh
  have h := (asym_bounds (t + 2) n).2
  rw [asym_C, hlen, ← he] at h
  push_cast at h
  rwa [mul_comm asym_b] at h

open Filter
open scoped Topology

theorem prefix_asymptotic :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (count ((word n).take n) : ℝ))
      (fun n : ℕ => (n : ℝ) * (3 - Real.sqrt 5) / 2) := by
  have hb : 0 < asym_b := asym_consts.2.2.1
  have hform (n : ℕ) : (n : ℝ) * (3 - Real.sqrt 5) / 2 = (n : ℝ) * asym_b := by
    unfold asym_b asym_a
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => (count ((word n).take n) : ℝ) /
    ((n : ℝ) * (3 - Real.sqrt 5) / 2)) atTop (𝓝 1)
  simp_rw [hform]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (18 / (ε * asym_b) : ℝ)
  refine ⟨max (M ^ 2) 16, ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  let t := Nat.sqrt n
  have hMle : M ≤ t := Nat.le_sqrt'.2 ((le_max_left _ _).trans hn)
  have ht : 4 ≤ t := Nat.le_sqrt'.2 hn16
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have htr : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hMler : (M : ℝ) ≤ (t : ℝ) := by exact_mod_cast hMle
  have hcut : 18 < (t : ℝ) * (ε * asym_b) :=
    (div_lt_iff₀ (mul_pos hε hb)).mp (hM.trans_le hMler)
  have ht2 : (t : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hbig : 18 * (t : ℝ) < ε * ((n : ℝ) * asym_b) := by
    calc
      18 * (t : ℝ) < ((t : ℝ) * (ε * asym_b)) * (t : ℝ) :=
        mul_lt_mul_of_pos_right hcut htpos
      _ = ε * asym_b * (t : ℝ) ^ 2 := by ring
      _ ≤ ε * asym_b * (n : ℝ) := mul_le_mul_of_nonneg_left ht2 (mul_pos hε hb).le
      _ = ε * ((n : ℝ) * asym_b) := by ring
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 < (n : ℝ) * asym_b := mul_pos hnpos hb
  have herr := asym_discrepancy n hn16
  have hlev : 6 * ((Nat.sqrt n : ℝ) + 2) ≤ 18 * (t : ℝ) := by
    change 6 * ((t : ℝ) + 2) ≤ 18 * (t : ℝ)
    linarith
  have hsub : (count ((word n).take n) : ℝ) / ((n : ℝ) * asym_b) - 1 =
      ((count ((word n).take n) : ℝ) - (n : ℝ) * asym_b) / ((n : ℝ) * asym_b) := by
    rw [sub_div, div_self (ne_of_gt hden)]
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hden]
  exact (div_lt_iff₀ hden).mpr ((herr.trans hlev).trans_lt hbig)

end A227145Work

-- Coordinated by @parthag2211 with AI proof assistance.
theorem OMA.solution : type_of% @OMA.S_oeis_a227145.main := by
  constructor
  · intro n hn
    rw [A227145Work.a_eq_C, A227145Work.C_fib n hn]
  · simpa only [A227145Work.a_eq_C, Int.cast_natCast, A227145Work.C] using
      A227145Work.prefix_asymptotic
