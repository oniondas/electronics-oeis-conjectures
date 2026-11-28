import Mathlib

/-!
# A045412 / A182105: positions of the terms greater than 1

Conjecture (Carl Joshua Quines, Apr 07 2017, in A182105 and A045412):
"It appears that A045412 gives the indices of the terms [of A182105] which are greater than 1."

* A045412 (Cloitre's (0,3,1,3) hiccup sequence): `a(1) = 3`; for `n > 1`,
  `a(n) = a(n-1) + 1` if `n` is already in the sequence, `a(n) = a(n-1) + 3` otherwise.
  We model it by simulation (`hl n = [a 1, ..., a n]`, `a 0 = 0`).
* A182105 is the triangle whose row `j` lists the first `A001511(j) = v2(j) + 1` powers of 2,
  i.e. `A182105(n) = 2^(t n)` with `t` the table "row k = 0, 1, ..., v2(k)" (see
  `SkewBinary.lean`, `A339451.lean`).

Main theorem `mem_A045412_iff`: for `p ≥ 1`, `p` is a term of A045412 iff `A182105(p) > 1`.
Since `a` is strictly increasing (`a_strictMono`), A045412 lists exactly these indices in order.
-/

namespace A045412

def v2 (k : ℕ) : ℕ :=
  if h : k ≠ 0 ∧ k % 2 = 0 then v2 (k / 2) + 1 else 0
termination_by k
decreasing_by omega

lemma v2_odd {k : ℕ} (h : k % 2 = 1) : v2 k = 0 := by
  rw [v2]; simp; omega

lemma v2_double {j : ℕ} (h : j ≠ 0) : v2 (2 * j) = v2 j + 1 := by
  rw [v2, dite_eq_left_of_eq_true (by simp; omega)]; congr 2; omega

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

/-- Row `k`: `0, 1, ..., v2 k`. -/
def row (k : ℕ) : List ℕ := List.range (v2 k + 1)

/-- Rows `1, ..., n` concatenated. -/
def tab (n : ℕ) : List ℕ := (List.range' 1 n).flatMap row

/-- The table sequence (1-indexed), = A215020. -/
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

lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (lt_of_lt_of_le hi h.length_le),
    h.getElem]


/-! ## Row boundaries -/

/-- `L k` = total length of rows `1..k`. -/
def L (k : ℕ) : ℕ := (tab k).length

lemma L_succ (k : ℕ) : L (k + 1) = L k + v2 (k + 1) + 1 := by
  rw [L, L, tab, ← List.range'_append_1, List.flatMap_append, List.length_append, ← tab]
  simp [row, Nat.add_comm 1 k]; omega

lemma L_mono {a b : ℕ} (h : a ≤ b) : L a ≤ L b := (tab_prefix h).length_le

lemma L_ge (k : ℕ) : k ≤ L k := length_tab_ge k

lemma L_odd (m : ℕ) : L (2 * m + 1) = L (2 * m) + 1 := by
  rw [L_succ, v2_odd (by omega)]

lemma L_even (m : ℕ) : L (2 * m + 2) = L (2 * m + 1) + v2 (m + 1) + 2 := by
  have h := L_succ (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, v2_double (by omega)] at h
  rw [show 2 * m + 2 = 2 * (m + 1) by ring]; omega

/-- Entry `i` of row `k+1` sits at position `L k + 1 + i`. -/
lemma t_row (k i : ℕ) (hi : i ≤ v2 (k + 1)) : t (L k + 1 + i) = i := by
  have h1 : k + 1 ≤ L k + 1 + i := by have := L_ge k; omega
  have hlen : L k + 1 + i - 1 < (tab (k + 1)).length := by
    show _ < L (k + 1)
    rw [L_succ]; omega
  rw [t, ← getD_of_prefix (tab_prefix h1) hlen, tab, ← List.range'_append_1,
    List.flatMap_append, ← tab, show L k + 1 + i - 1 = (tab k).length + i by rw [L]; omega,
    List.getD_append_right _ _ _ _ (by omega)]
  simp [row, Nat.add_comm 1 k]
  rw [List.getElem?_range (by omega)]
  simp

/-! ## The hiccup sequence A045412 by simulation -/

/-- `hl n = [a 1, ..., a n]`. -/
def hl : ℕ → List ℕ
  | 0 => []
  | n + 1 => hl n ++ [(hl n).getLastD 0 + if n + 1 ∈ hl n then 1 else 3]

/-- A045412 (with `a 0 = 0`). -/
def a (n : ℕ) : ℕ := (hl n).getLastD 0

lemma a_succ (n : ℕ) : a (n + 1) = a n + if n + 1 ∈ hl n then 1 else 3 := by
  simp [a, hl]

lemma hl_succ (n : ℕ) : hl (n + 1) = hl n ++ [a (n + 1)] := by
  rw [a_succ]; rfl

lemma mem_hl_succ (n p : ℕ) : p ∈ hl (n + 1) ↔ p ∈ hl n ∨ p = a (n + 1) := by
  rw [hl_succ]; simp

lemma mem_hl_iff (n p : ℕ) : p ∈ hl n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j = p := by
  induction n with
  | zero => simp [hl]
  | succ n ih =>
    rw [mem_hl_succ, ih]
    constructor
    · rintro (⟨j, h1, h2, h3⟩ | h)
      · exact ⟨j, h1, by omega, h3⟩
      · exact ⟨n + 1, by omega, le_rfl, h.symm⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact Or.inl ⟨j, h1, by omega, h3⟩
      · right; rw [← h3, show j = n + 1 by omega]

lemma a_lt_succ (n : ℕ) : a n < a (n + 1) := by
  rw [a_succ]; split_ifs <;> omega

lemma a_strictMono : StrictMono a := strictMono_nat_of_lt_succ a_lt_succ

/-! ## The block invariant -/

/-- After `L m` terms: the last term is `L (2m)` and the terms are exactly the positions
`p ∈ [1, L (2m)]` with `t p > 0`. -/
def Inv (m : ℕ) : Prop :=
  a (L m) = L (2 * m) ∧ ∀ p, p ∈ hl (L m) ↔ (1 ≤ p ∧ p ≤ L (2 * m) ∧ 0 < t p)

lemma inv_zero : Inv 0 := by
  refine ⟨by simp [L, tab, a, hl], fun p => ?_⟩
  simp [L, tab, hl]; omega

/-- Inside block `m+1` (indices `L m + 1 + i`, `i ≤ v2 (m+1)`). -/
lemma block (m : ℕ) (hI : Inv m) : ∀ i, i ≤ v2 (m + 1) →
    a (L m + 1 + i) = L (2 * m + 1) + 2 + i ∧
    ∀ p, p ∈ hl (L m + 1 + i) ↔ ((1 ≤ p ∧ p ≤ L (2 * m) ∧ 0 < t p) ∨
      (L (2 * m + 1) + 2 ≤ p ∧ p ≤ L (2 * m + 1) + 2 + i)) := by
  obtain ⟨ha, hmem⟩ := hI
  have hLodd := L_odd m
  have hLm : L (m + 1) ≤ L (2 * m + 1) := L_mono (by omega)
  have hLs := L_succ m
  -- membership of the new index `n = L m + 1 + i` among earlier terms
  have key : ∀ i, i ≤ v2 (m + 1) → (L m + 1 + i ∈ hl (L m + i) ↔
      ((1 ≤ L m + 1 + i ∧ L m + 1 + i ≤ L (2 * m) ∧ 0 < t (L m + 1 + i)) ∨
       (L (2 * m + 1) + 2 ≤ L m + 1 + i ∧ L m + 1 + i ≤ L (2 * m + 1) + 2 + (i - 1)))) → 
      (L m + 1 + i ∈ hl (L m + i) ↔ 0 < i) := by
    intro i hi h
    rw [h, t_row m i hi]
    constructor
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
      · exact h
      · omega
    · intro hi0
      left
      refine ⟨by omega, ?_, hi0⟩
      -- `i > 0` forces `m ≥ 1`, hence `L (m+1) ≤ L (2m)`
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [v2] at hi; omega
      · have := L_mono (show m + 1 ≤ 2 * m by omega); omega
  intro i
  induction i with
  | zero =>
    intro hi
    have hn : L m + 1 + 0 ∈ hl (L m + 0) ↔ 0 < 0 := key 0 hi (by
      rw [add_zero, hmem]; constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · omega)
    have hA : a (L m + 1 + 0) = L (2 * m + 1) + 2 := by
      rw [add_zero, a_succ, ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hn)), ha]; omega
    refine ⟨hA, fun p => ?_⟩
    rw [add_zero, mem_hl_succ, hmem, ← add_zero (L m + 1), hA]
    omega
  | succ i ih =>
    intro hi
    obtain ⟨ha', hmem'⟩ := ih (by omega)
    have e : L m + 1 + (i + 1) = (L m + 1 + i) + 1 := by ring
    have hn : L m + 1 + (i + 1) ∈ hl (L m + (i + 1)) ↔ 0 < i + 1 := key (i + 1) hi (by
      rw [show L m + (i + 1) = L m + 1 + i by ring, hmem']; simp)
    have hA : a (L m + 1 + (i + 1)) = L (2 * m + 1) + 2 + (i + 1) := by
      rw [e, a_succ, ite_eq_left_of_eq_true _ _ (eq_true (by rw [← e, show L m + 1 + i = L m + (i + 1) by ring]; exact hn.2 (by omega))), ha']
      ring
    refine ⟨hA, fun p => ?_⟩
    rw [e, mem_hl_succ, hmem', ← e, hA]
    omega

lemma inv_succ (m : ℕ) (hI : Inv m) : Inv (m + 1) := by
  obtain ⟨hA, hM⟩ := block m hI (v2 (m + 1)) le_rfl
  have hLs := L_succ m
  have hLe := L_even m
  have hLo := L_odd m
  have e : L (m + 1) = L m + 1 + v2 (m + 1) := by omega
  have e2 : 2 * (m + 1) = 2 * m + 2 := by ring
  refine ⟨by rw [e, hA, e2, hLe]; ring, fun p => ?_⟩
  rw [e, hM, e2]
  -- positions in rows `2m+1` and `2m+2`
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by omega, h3⟩
    · refine ⟨by omega, by omega, ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, p = L (2 * m + 1) + 1 + (j + 1) := ⟨p - L (2 * m + 1) - 2, by omega⟩
      rw [t_row (2 * m + 1) (j + 1) (by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, v2_double (by omega)]; omega)]
      omega
  · rintro ⟨h1, h2, h3⟩
    by_cases hp : p ≤ L (2 * m)
    · exact Or.inl ⟨h1, hp, h3⟩
    · right
      refine ⟨?_, by omega⟩
      by_contra hlt
      have : p = L (2 * m) + 1 + 0 ∨ p = L (2 * m + 1) + 1 + 0 := by omega
      rcases this with rfl | rfl
      · rw [t_row (2 * m) 0 (Nat.zero_le _)] at h3; omega
      · rw [t_row (2 * m + 1) 0 (Nat.zero_le _)] at h3; omega

lemma inv_all (m : ℕ) : Inv m := by
  induction m with
  | zero => exact inv_zero
  | succ m ih => exact inv_succ m ih

/-- A182105 via its triangle description: row `j` lists the first `v2(j)+1` powers of 2. -/
def A182105 (n : ℕ) : ℕ := 2 ^ t n

/-- **Quines' conjecture.** For `p ≥ 1`: `p` is a term of A045412 iff A182105(p) > 1. -/
theorem mem_A045412_iff (p : ℕ) (hp : 1 ≤ p) :
    (∃ n, 1 ≤ n ∧ a n = p) ↔ 1 < A182105 p := by
  have hpow : 1 < A182105 p ↔ 0 < t p := by
    rw [A182105]; constructor
    · intro h; by_contra h0; simp [show t p = 0 by omega] at h
    · intro h; exact Nat.one_lt_two_pow (by omega)
  rw [hpow]
  obtain ⟨hA, hM⟩ := inv_all p
  have hbig : p ≤ L (2 * p) := le_trans (by omega) (L_ge (2 * p))
  constructor
  · rintro ⟨n, hn, hnp⟩
    -- `a n ≤ L (2p) = a (L p)` forces `n ≤ L p`
    have hn' : n ≤ L p := by
      by_contra h
      have := a_strictMono (show L p < n by omega)
      omega
    exact ((hM _).1 ((mem_hl_iff _ _).2 ⟨n, hn, hn', hnp⟩)).2.2
  · intro ht
    obtain ⟨j, h1, -, h3⟩ := (mem_hl_iff _ _).1 ((hM p).2 ⟨hp, hbig, ht⟩)
    exact ⟨j, h1, h3⟩

-- Sanity check against the OEIS data of A045412 (3,6,7,10,13,14,15,18,21,22,25,28,...).
#eval (List.range' 1 20).map a

#print axioms mem_A045412_iff
#print axioms a_strictMono

end A045412
