import Mathlib

/-!
# A182336: Greathouse's bound

`a(n)` is the least `m ≥ n` such that the binary expansions of `n` and `m` differ in exactly
four positions, i.e. `popcount(n XOR m) = 4`.

Conjecture (C. Greathouse, 2012): `n + 1 ≤ a(n) ≤ 9n/8 + 1` for every `n > 96`.

We state the upper bound in the division-free form `8 * a n ≤ 9 * n + 8`
(equivalently `a n ≤ (9 * n + 8) / 8 = 9 * n / 8 + 1` in natural-number division).

Here the Hamming distance is `D n m := (n ^^^ m).bitIndices.length`, the number of `1` bits of
`n XOR m` (`Nat.bitIndices x` is the strictly increasing list of the positions of the `1` bits
of `x`; see `Nat.mem_bitIndices : i ∈ x.bitIndices ↔ x.testBit i`).
-/

namespace A182336

open Nat

/-- Hamming distance between the binary expansions of `n` and `m`:
the number of `1` bits of `n XOR m`. -/
def D (n m : ℕ) : ℕ := (n ^^^ m).bitIndices.length

/-! ### Single-bit toggles -/

lemma xor_two_pow_eq (x i : ℕ) :
    x ^^^ 2 ^ i = 2 ^ i * (x / 2 ^ i ^^^ 1) + x % 2 ^ i := by
  have hr : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  apply Nat.eq_of_testBit_eq
  intro k
  conv_lhs => rw [← Nat.div_add_mod x (2 ^ i)]
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr,
    Nat.testBit_two_pow]
  split_ifs with hk
  · have : i ≠ k := by omega
    simp [this]
  · rw [Nat.testBit_xor, show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    congr 1
    simp only [decide_eq_decide]
    omega

lemma xor_two_pow_of_false {x i : ℕ} (h : x.testBit i = false) : x ^^^ 2 ^ i = x + 2 ^ i := by
  rw [xor_two_pow_eq]
  have he : Even (x / 2 ^ i) := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    simp only [decide_eq_false_iff_not] at h
    exact Nat.even_iff.mpr (by omega)
  rw [Nat.xor_one_of_even he]
  have := Nat.div_add_mod x (2 ^ i)
  rw [mul_add]
  omega

lemma xor_two_pow_of_true {x i : ℕ} (h : x.testBit i = true) : (x ^^^ 2 ^ i) + 2 ^ i = x := by
  rw [xor_two_pow_eq]
  have ho : Odd (x / 2 ^ i) := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    simp only [decide_eq_true_eq] at h
    exact Nat.odd_iff.mpr h
  rw [Nat.xor_one_of_odd ho]
  have := Nat.div_add_mod x (2 ^ i)
  have h1 : 1 ≤ x / 2 ^ i := by obtain ⟨k, hk⟩ := ho; omega
  have : 2 ^ i * (x / 2 ^ i - 1) + 2 ^ i = 2 ^ i * (x / 2 ^ i) := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-! ### Distance four -/

lemma D_four (n a b c d : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    D n (n ^^^ 2 ^ a ^^^ 2 ^ b ^^^ 2 ^ c ^^^ 2 ^ d) = 4 := by
  unfold D
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  have : (n ^^^ (n ^^^ 2 ^ a ^^^ 2 ^ b ^^^ 2 ^ c ^^^ 2 ^ d)).bitIndices.toFinset
      = {a, b, c, d} := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_xor, Nat.testBit_two_pow,
      Finset.mem_insert, Finset.mem_singleton]
    cases n.testBit i <;>
    by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hc : c = i <;>
      by_cases hd : d = i <;> simp_all <;> omega
  rw [this]
  simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

lemma D_self (n : ℕ) : D n n = 0 := by simp [D]

/-! ### Existence and the definition of `a` -/

lemma exists_D_four (n : ℕ) : ∃ m, n ≤ m ∧ D n m = 4 := by
  refine ⟨n ^^^ 2 ^ n ^^^ 2 ^ (n + 1) ^^^ 2 ^ (n + 2) ^^^ 2 ^ (n + 3), ?_,
    D_four _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hb : ∀ k, n ≤ k → n.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos hk))
  have e1 := xor_two_pow_of_false (hb n le_rfl)
  have e2 := xor_two_pow_of_false (x := n ^^^ 2 ^ n) (i := n + 1)
    (by simp [Nat.testBit_xor, hb (n + 1) (by omega)])
  have e3 := xor_two_pow_of_false (x := n ^^^ 2 ^ n ^^^ 2 ^ (n + 1)) (i := n + 2)
    (by simp [Nat.testBit_xor, hb (n + 2) (by omega)])
  have e4 := xor_two_pow_of_false (x := n ^^^ 2 ^ n ^^^ 2 ^ (n + 1) ^^^ 2 ^ (n + 2)) (i := n + 3)
    (by simp [Nat.testBit_xor, hb (n + 3) (by omega)])
  rw [e4, e3, e2, e1]
  simp only [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- `a n` = least `m ≥ n` whose binary expansion differs from that of `n` in exactly
four positions. -/
noncomputable def a (n : ℕ) : ℕ := Nat.find (exists_D_four n)

/-! ### Low bits: everything is determined by `n % 64` -/

lemma xor_small (x K : ℕ) (hK : K < 64) : x ^^^ K = 64 * (x / 64) + (x % 64 ^^^ K) := by
  have h1 := Nat.div_add_mod (x ^^^ K) 64
  have h2 : (x ^^^ K) / 64 = x / 64 := by
    have := Nat.xor_div_two_pow (a := x) (b := K) (n := 6)
    norm_num at this
    rw [this, Nat.div_eq_of_lt hK, Nat.xor_zero]
  have h3 : (x ^^^ K) % 64 = x % 64 ^^^ K := by
    have := Nat.xor_mod_two_pow (a := x) (b := K) (n := 6)
    norm_num at this
    rw [this, Nat.mod_eq_of_lt hK]
  omega

lemma testBit_small (n i : ℕ) : n.testBit i = decide (n / 2 ^ i % 2 = 1) :=
  Nat.testBit_eq_decide_div_mod_eq

/-! ### Lower bound from a run of `1` bits -/

lemma mod_lower (n : ℕ) : ∀ k, (∀ i, 3 ≤ i → i < 3 + k → n.testBit i = true) →
    2 ^ (3 + k) ≤ n % 2 ^ (3 + k) + 8 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have h1 := ih (fun i hi hi' => h i hi (by omega))
    have hb := h (3 + k) (by omega) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    simp only [decide_eq_true_eq] at hb
    rw [show 3 + (k + 1) = (3 + k) + 1 by omega, Nat.mod_pow_succ, hb, pow_succ]
    omega

/-! ### The main construction -/

/-- The table of masks used when the lowest `0` bit at position `≥ 3` is at position `3`, `4`
or `5` (it only depends on `n % 64`). -/
def lowMask (r : ℕ) : ℕ :=
  if r / 8 % 2 = 0 then 15 else if r / 16 % 2 = 0 then 27 else 57

lemma lowMask_check : ∀ r < 64, ¬ (r / 8 % 2 = 1 ∧ r / 16 % 2 = 1 ∧ r / 32 % 2 = 1) →
    r < (r ^^^ lowMask r) ∧ 8 * (r ^^^ lowMask r) ≤ 9 * r + 136 ∧
      (33 ≤ r → 8 * (r ^^^ lowMask r) ≤ 9 * r + 72) := by
  decide

lemma lowMask_eq (r : ℕ) : lowMask r = 2 ^ 3 ^^^ 2 ^ 2 ^^^ 2 ^ 1 ^^^ 2 ^ 0 ∨
    lowMask r = 2 ^ 4 ^^^ 2 ^ 3 ^^^ 2 ^ 1 ^^^ 2 ^ 0 ∨
    lowMask r = 2 ^ 5 ^^^ 2 ^ 4 ^^^ 2 ^ 3 ^^^ 2 ^ 0 := by
  unfold lowMask; split_ifs <;> decide

lemma xor_assoc4 (n p q r s : ℕ) : n ^^^ (p ^^^ q ^^^ r ^^^ s) = n ^^^ p ^^^ q ^^^ r ^^^ s := by
  simp only [Nat.xor_assoc]

lemma good_witness (n : ℕ) (hn : 96 < n) :
    ∃ m, n < m ∧ D n m = 4 ∧ 8 * m ≤ 9 * n + 8 := by
  by_cases hlow : n / 8 % 2 = 1 ∧ n / 16 % 2 = 1 ∧ n / 32 % 2 = 1
  · -- bits 3, 4, 5 are set: lowest zero bit `j = k + 3` with `k ≥ 3`
    have hex : ∃ k, n.testBit (k + 3) = false :=
      ⟨n, Nat.testBit_lt_two_pow
        (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos (by omega)))⟩
    classical
    set k := Nat.find hex with hk
    have hkf : n.testBit (k + 3) = false := Nat.find_spec hex
    have hlt : ∀ i, 3 ≤ i → i < 3 + k → n.testBit i = true := by
      intro i hi hi'
      have := Nat.find_min hex (m := i - 3) (by omega)
      simpa [show i - 3 + 3 = i by omega] using this
    have hk3 : 3 ≤ k := by
      by_contra hc
      have : n.testBit (k + 3) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        interval_cases k <;> simp <;> omega
      simp_all
    refine ⟨n ^^^ 2 ^ (k + 3) ^^^ 2 ^ (k + 2) ^^^ 2 ^ (k + 1) ^^^ 2 ^ k, ?_,
      D_four _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩ <;>
    · have e1 := xor_two_pow_of_false hkf
      have e2 := xor_two_pow_of_true (x := n ^^^ 2 ^ (k + 3)) (i := k + 2)
        (by simp [Nat.testBit_xor, hlt (k + 2) (by omega) (by omega)])
      have e3 := xor_two_pow_of_true (x := n ^^^ 2 ^ (k + 3) ^^^ 2 ^ (k + 2)) (i := k + 1)
        (by simp [Nat.testBit_xor, hlt (k + 1) (by omega) (by omega)])
      have e4 := xor_two_pow_of_true
        (x := n ^^^ 2 ^ (k + 3) ^^^ 2 ^ (k + 2) ^^^ 2 ^ (k + 1)) (i := k)
        (by simp [Nat.testBit_xor, hlt k (by omega) (by omega)])
      have hm := mod_lower n k hlt
      have hmod := Nat.mod_le n (2 ^ (3 + k))
      have hP : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [show 3 + k = k + 3 by omega] at hm hmod
      have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      omega
  · have hn64 : n % 64 < 64 := Nat.mod_lt _ (by norm_num)
    have hchk := lowMask_check (n % 64) hn64 (by omega)
    set M := lowMask (n % 64) with hM
    have hMlt : M < 64 := by rw [hM]; unfold lowMask; split_ifs <;> norm_num
    refine ⟨n ^^^ M, ?_, ?_, ?_⟩
    · rw [xor_small n M hMlt]; omega
    · rcases lowMask_eq (n % 64) with h | h | h <;> rw [← hM] at h <;> rw [h, xor_assoc4] <;>
        exact D_four _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [xor_small n M hMlt]
      have : 1 ≤ n / 64 := by omega
      rcases Nat.lt_or_ge (n / 64) 2 with h2 | h2
      · have : n / 64 = 1 := by omega
        have := hchk.2.2 (by omega)
        omega
      · omega

/-! ### Sanity checks -/

example : D 5 10 = 4 := by decide
example : D 96 111 = 4 := by decide

/-! ### The theorem -/

/-- **A182336 (Greathouse's conjecture).** For every `n > 96`, `n + 1 ≤ a(n) ≤ 9n/8 + 1`. -/
theorem main (n : ℕ) (hn : 96 < n) : n + 1 ≤ a n ∧ 8 * a n ≤ 9 * n + 8 := by
  classical
  have hspec := Nat.find_spec (exists_D_four n)
  constructor
  · have h1 : n ≤ a n := hspec.1
    have h2 : a n ≠ n := by
      intro h
      have := hspec.2
      change D n (a n) = 4 at this
      rw [h, D_self] at this
      exact absurd this (by norm_num)
    omega
  · obtain ⟨m, hm, hD, hb⟩ := good_witness n hn
    have : a n ≤ m := Nat.find_min' (exists_D_four n) ⟨hm.le, hD⟩
    omega

/-- The same bound with natural-number division, as printed in OEIS: `a(n) ≤ 9n/8 + 1`. -/
theorem main' (n : ℕ) (hn : 96 < n) : n + 1 ≤ a n ∧ a n ≤ 9 * n / 8 + 1 := by
  obtain ⟨h1, h2⟩ := main n hn
  exact ⟨h1, by omega⟩

end A182336

#print axioms A182336.main
#print axioms A182336.main'
