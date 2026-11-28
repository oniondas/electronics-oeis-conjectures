import Mathlib

/-!
# A215020: leftmost changed digit of a skew-binary counter

OEIS A215020 (Joerg Arndt, May 27 2016): "Apparently the leftmost positions of change
with incrementing skew-binary numbers (A169683), see example."

We model the skew-binary counter concretely: a number is a little-endian `List ℕ` of digits,
digit `i` having weight `2^(i+1) - 1`.  The increment `inc` is the usual O(1) skew-binary
increment:
* if the lowest nonzero digit is a `2` at position `i`, it becomes `0` and digit `i+1`
  gets `+1`; the leftmost changed position is `i+1`;
* otherwise digit `0` gets `+1`; the changed position is `0`.

We prove (`skewChange_eq_t`) that the sequence of leftmost changed positions, produced by
simulating the counter from zero, equals the table "row k = 0, 1, ..., v2(k)" (Wechsler's
description of A215020), via the recursion `P_{m+1} = P_m ++ P_m ++ [m+1]`.
-/

namespace SkewBinary

/-! ## The 2-adic valuation and the table `t` -/

/-- 2-adic valuation, defined by recursion (`v2 0 = 0`). -/
def v2 (k : ℕ) : ℕ :=
  if h : k ≠ 0 ∧ k % 2 = 0 then v2 (k / 2) + 1 else 0
termination_by k
decreasing_by omega

lemma v2_odd {k : ℕ} (h : k % 2 = 1) : v2 k = 0 := by
  rw [v2]; simp; omega

lemma v2_double {j : ℕ} (h : j ≠ 0) : v2 (2 * j) = v2 j + 1 := by
  rw [v2, dite_eq_left_of_eq_true (by simp; omega)]; congr 2; omega

/-- Our `v2` agrees with Mathlib's `Nat.factorization k 2`. -/
lemma v2_eq_factorization (k : ℕ) : v2 k = k.factorization 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [v2]
      · rw [v2_double hj.ne', ih j (by omega), Nat.factorization_mul (by norm_num) hj.ne',
          Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]; ring
    · rw [v2_odd (by omega), Nat.factorization_eq_zero_of_not_dvd]; omega

lemma v2_two_pow (m : ℕ) : v2 (2 ^ m) = m := by
  induction m with
  | zero => simp [v2]
  | succ m ih => rw [pow_succ, mul_comm, v2_double (by positivity), ih]

lemma v2_two_pow_add (m j : ℕ) (h0 : 0 < j) (hj : j < 2 ^ m) : v2 (2 ^ m + j) = v2 j := by
  induction m generalizing j with
  | zero => simp at hj; omega
  | succ m ih =>
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have : 2 ^ (m + 1) + 2 * i = 2 * (2 ^ m + i) := by ring
      rw [this, v2_double (by positivity), v2_double (by omega), ih i (by omega)]
      rw [pow_succ] at hj; omega
    · rw [v2_odd (by rw [pow_succ]; omega), v2_odd (by omega)]

/-- Row `k` of the table: `0, 1, ..., v2 k`. -/
def row (k : ℕ) : List ℕ := List.range (v2 k + 1)

/-- The concatenation of rows `1, ..., n`. -/
def tab (n : ℕ) : List ℕ := (List.range' 1 n).flatMap row

/-- The table sequence (1-indexed): `t n` is the `n`-th entry of the concatenated rows. -/
def t (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

lemma length_tab_ge (n : ℕ) : n ≤ (tab n).length := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab, ← List.range'_append_1, List.flatMap_append, List.length_append, ← tab]
    simp [row]; omega

lemma tab_prefix {a b : ℕ} (h : a ≤ b) : tab a <+: tab b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tab, tab, ← List.range'_append_1, List.flatMap_append]
  exact List.prefix_append _ _

/-- `C m` = rows `1 .. 2^m - 1`. -/
def C (m : ℕ) : List ℕ := tab (2 ^ m - 1)

lemma tab_two_pow (m : ℕ) : tab (2 ^ m) = C m ++ List.range (m + 1) := by
  have h : 2 ^ m = (2 ^ m - 1) + 1 := by have := Nat.one_le_two_pow (n := m); omega
  rw [C, tab, h, ← List.range'_append_1, List.flatMap_append, ← tab]
  have e : 1 + (2 ^ m - 1) = 2 ^ m := by omega
  simp [row, e, v2_two_pow]

/-- Self-similarity of the table: `C_{m+1} = C_m ++ (0..m) ++ C_m`. -/
lemma C_succ (m : ℕ) : C (m + 1) = C m ++ List.range (m + 1) ++ C m := by
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by rw [pow_succ]; omega
  rw [← tab_two_pow, C, h, tab, ← List.range'_append, List.flatMap_append, ← tab]
  congr 1
  rw [C, tab, show 1 + 1 * 2 ^ m = 2 ^ m + 1 by ring, ← List.map_add_range', List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_range'_1] at hj
  simp only [row, v2_two_pow_add m j (by omega) (by omega)]

/-! ## The skew-binary counter -/

/-- Add one to the lowest digit. -/
def addHead : List ℕ → List ℕ
  | [] => [1]
  | d :: ds => (d + 1) :: ds

/-- If the lowest nonzero digit is a `2` (at position `i`), perform the carry
and return the new digits and the leftmost changed position `i+1`. -/
def carry : List ℕ → Option (List ℕ × ℕ)
  | [] => none
  | 0 :: ds => (carry ds).map fun r => (0 :: r.1, r.2 + 1)
  | 2 :: ds => some (0 :: addHead ds, 1)
  | _ :: _ => none

lemma carry_zero (ds : List ℕ) :
    carry (0 :: ds) = (carry ds).map fun r => (0 :: r.1, r.2 + 1) := rfl
lemma carry_one (ds : List ℕ) : carry (1 :: ds) = none := rfl
lemma carry_two (ds : List ℕ) : carry (2 :: ds) = some (0 :: addHead ds, 1) := rfl

/-- Skew-binary increment: returns the new digits and the leftmost changed position. -/
def inc (ds : List ℕ) : List ℕ × ℕ :=
  match carry ds with
  | some r => r
  | none => (addHead ds, 0)

/-- Value of a little-endian skew-binary digit list whose first digit sits at position `k`
(digit at position `i` has weight `2^(i+1) - 1`). -/
def valueAux : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, d :: ds => d * (2 ^ (k + 1) - 1) + valueAux (k + 1) ds

/-- Value of a skew-binary digit list. -/
def value (ds : List ℕ) : ℕ := valueAux 0 ds

lemma valueAux_addHead (k : ℕ) (ds : List ℕ) :
    valueAux k (addHead ds) = valueAux k ds + (2 ^ (k + 1) - 1) := by
  cases ds <;> simp [addHead, valueAux]; ring

lemma valueAux_carry : ∀ (ds : List ℕ) (k : ℕ) (r : List ℕ × ℕ), carry ds = some r →
    valueAux k r.1 = valueAux k ds + 1
  | [], _, _, h => by simp [carry] at h
  | 0 :: ds, k, r, h => by
    simp only [carry, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    simp [valueAux, valueAux_carry ds (k + 1) r' h']
  | 2 :: ds, k, r, h => by
    simp only [carry, Option.some.injEq] at h
    subst h
    simp only [valueAux, valueAux_addHead]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (k + 1)]; omega
  | (d + 3) :: ds, _, _, h => by simp [carry] at h
  | 1 :: ds, _, _, h => by simp [carry] at h

/-- `inc` really is an increment: it adds exactly one to the value. -/
theorem value_inc (ds : List ℕ) : value (inc ds).1 = value ds + 1 := by
  unfold inc value
  split
  · rename_i r h; exact valueAux_carry ds 0 r h
  · simp [valueAux_addHead]

/-! ## Running a counter -/

/-- Run a machine `f : σ → ℕ × σ` (output, next state) for `n` steps,
collecting the outputs. -/
def runM {σ : Type} (f : σ → ℕ × σ) : ℕ → σ → List ℕ × σ
  | 0, s => ([], s)
  | n + 1, s => ((f s).1 :: (runM f n (f s).2).1, (runM f n (f s).2).2)

lemma runM_add {σ : Type} (f : σ → ℕ × σ) (a b : ℕ) (s : σ) :
    runM f (a + b) s = ((runM f a s).1 ++ (runM f b (runM f a s).2).1,
      (runM f b (runM f a s).2).2) := by
  induction a generalizing s with
  | zero => simp [runM]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by ring, runM, ih, runM]; simp

lemma length_runM {σ : Type} (f : σ → ℕ × σ) (n : ℕ) (s : σ) : (runM f n s).1.length = n := by
  induction n generalizing s with
  | zero => simp [runM]
  | succ n ih => simp [runM, ih]

lemma runM_prefix {σ : Type} (f : σ → ℕ × σ) {a b : ℕ} (h : a ≤ b) (s : σ) :
    (runM f a s).1 <+: (runM f b s).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [runM_add]; exact List.prefix_append _ _

/-- Skew-binary counter as a machine: output = leftmost changed position. -/
def skewStep (ds : List ℕ) : ℕ × List ℕ := ((inc ds).2, (inc ds).1)

/-- The first `n` leftmost changed positions when counting up from zero (`[]`). -/
def skewChanges (n : ℕ) : List ℕ := (runM skewStep n []).1

/-- The leftmost changed position at the `n`-th increment (`n ≥ 1`), i.e. when going
from `n-1` to `n`. -/
def skewChange (n : ℕ) : ℕ := (skewChanges n).getD (n - 1) 0

/-- `P m` = changes while counting from `0` to `W_m = 2^(m+1) - 1`. -/
def P : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => P m ++ P m ++ [m + 1]

lemma carry_replicate_zero (m : ℕ) (ds : List ℕ) :
    carry (List.replicate m 0 ++ ds) = (carry ds).map fun r => (List.replicate m 0 ++ r.1, r.2 + m) := by
  induction m with
  | zero => cases h : carry ds <;> simp [h]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, carry_zero, ih]
    cases carry ds <;> simp; ring

lemma addHead_replicate (m : ℕ) (d : ℕ) (ds : List ℕ) (hm : 0 < m) :
    addHead (List.replicate m 0 ++ d :: ds) = (1 :: List.replicate (m - 1) 0 ++ d :: ds) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  simp [List.replicate_succ, addHead]

/-- Key lemma. Start at digits `0^m, d, s` (so the low `m` digits are zero) with `d ≤ 1`
and no pending carry (`carry (d :: s) = none`). After `W_m = 2^(m+1) - 1` increments
the changed positions are `P m` and the digits are `0^m, d+1, s`. -/
lemma run_block (m : ℕ) : ∀ (d : ℕ) (s : List ℕ), d ≤ 1 → carry (d :: s) = none →
    runM skewStep (2 ^ (m + 1) - 1) (List.replicate m 0 ++ d :: s) =
      (P m, List.replicate m 0 ++ (d + 1) :: s) := by
  induction m with
  | zero =>
    intro d s _ hc
    simp [runM, skewStep, inc, hc, addHead, P]
  | succ m ih =>
    intro d s hd hc
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hW : 2 ^ (m + 1 + 1) - 1 = (2 ^ (m + 1) - 1) + (2 ^ (m + 1) - 1) + 1 := by
      rw [pow_succ 2 (m + 1)]; omega
    have hc0 : carry (0 :: d :: s) = none := by simp [carry, hc]
    have hc1 : carry (1 :: d :: s) = none := by simp [carry]
    have e : List.replicate (m + 1) 0 ++ d :: s = List.replicate m 0 ++ 0 :: d :: s := by
      simp [List.replicate_succ']
    rw [hW, runM_add, runM_add, e, ih 0 (d :: s) (by omega) hc0]
    simp only [zero_add]
    rw [ih 1 (d :: s) le_rfl hc1]
    have h2 : carry (List.replicate m 0 ++ (1 + 1) :: d :: s) =
        some (List.replicate m 0 ++ 0 :: addHead (d :: s), 1 + m) := by
      rw [carry_replicate_zero, show (1 + 1 : ℕ) = 2 from rfl, carry_two]; rfl
    simp only [runM, skewStep, inc, h2]
    simp [P, addHead, List.replicate_succ', Nat.add_comm 1 m]

/-- `P m` is the table prefix `C_m ++ (0..m)`. -/
lemma P_eq (m : ℕ) : P m = C m ++ List.range (m + 1) := by
  induction m with
  | zero => simp [P, C, tab]
  | succ m ih => rw [P, ih, C_succ, List.range_succ (n := m + 1)]; simp

/-- Counting from zero (`[]`) to `W_m = 2^(m+1) - 1`. -/
lemma run_from_zero (m : ℕ) :
    runM skewStep (2 ^ (m + 1) - 1) [] = (P m, List.replicate m 0 ++ [1]) := by
  induction m with
  | zero => simp [runM, skewStep, inc, carry, addHead, P]
  | succ m ih =>
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hW : 2 ^ (m + 1 + 1) - 1 = (2 ^ (m + 1) - 1) + (2 ^ (m + 1) - 1) + 1 := by
      rw [pow_succ 2 (m + 1)]; omega
    rw [hW, runM_add, runM_add, ih]
    simp only
    rw [run_block m 1 [] le_rfl (by simp [carry])]
    have h2 : carry (List.replicate m 0 ++ [1 + 1]) =
        some (List.replicate m 0 ++ 0 :: addHead [], 1 + m) := by
      rw [carry_replicate_zero, show (1 + 1 : ℕ) = 2 from rfl, carry_two]; rfl
    simp only [runM, skewStep, inc, h2]
    simp [P, addHead, List.replicate_succ', Nat.add_comm 1 m]

lemma skewChanges_block (m : ℕ) : skewChanges (2 ^ (m + 1) - 1) = tab (2 ^ m) := by
  rw [tab_two_pow, ← P_eq, skewChanges, run_from_zero]

lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (lt_of_lt_of_le hi h.length_le),
    h.getElem]

/-- **A215020 (Arndt's conjecture).** The leftmost changed position at the `n`-th
skew-binary increment equals `t n`, the `n`-th entry of the table whose row `k`
is `0, 1, ..., v2(k)`. -/
theorem skewChange_eq_t (n : ℕ) (hn : 1 ≤ n) : skewChange n = t n := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hN : n ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; omega
  rw [skewChange, t, skewChanges, getD_of_prefix (runM_prefix skewStep hN []) (by
      rw [length_runM]; omega)]
  rw [← skewChanges, skewChanges_block]
  exact (getD_of_prefix (tab_prefix hlt.le) (by have := length_tab_ge n; omega)).symm

/-- Finite form: the first `2^(m+1)-1` changes are exactly rows `1..2^m` of the table,
and they satisfy `P_{m+1} = P_m ++ P_m ++ [m+1]`. -/
theorem skewChanges_eq (m : ℕ) :
    skewChanges (2 ^ (m + 1) - 1) = P m ∧ P m = C m ++ List.range (m + 1) ∧
      P (m + 1) = P m ++ P m ++ [m + 1] :=
  ⟨by rw [skewChanges, run_from_zero], P_eq m, rfl⟩

/-- Sanity check against the OEIS data of A215020 (first 40 terms). -/
example : (List.range' 1 40).map t =
    [0,0,1,0,0,1,2,0,0,1,0,0,1,2,3,0,0,1,0,0,1,2,0,0,1,0,0,1,2,3,4,0,0,1,
     0,0,1,2,0,0] := by decide +kernel

#eval (List.range' 1 40).map skewChange

#print axioms skewChange_eq_t
#print axioms skewChanges_eq
#print axioms value_inc

end SkewBinary
