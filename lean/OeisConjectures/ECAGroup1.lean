import Mathlib

namespace ECAGroup1

/-- Wolfram rule `k` as a Boolean function of (left, centre, right):
the output for neighbourhood `lcr` is bit number `4l+2c+r` of `k`. -/
def rule (k : ℕ) (l c r : Bool) : Bool :=
  decide (k / 2 ^ (4 * l.toNat + 2 * c.toNat + r.toNat) % 2 = 1)

/-- Row `n` of the elementary CA with rule `k`, started from a single ON cell at `0`
on an all-OFF infinite line.  This is the genuine infinite evolution (the background
flips when bit 0 of `k` is set). -/
def row (k : ℕ) : ℕ → ℤ → Bool
  | 0 => fun i => decide (i = 0)
  | n + 1 => fun i => rule k (row k n (i - 1)) (row k n i) (row k n (i + 1))

theorem row_succ (k n : ℕ) (i : ℤ) :
    row k (n + 1) i = rule k (row k n (i - 1)) (row k n i) (row k n (i + 1)) := rfl

/-- Generic step tactic: given `h : ∀ i, row k n i = decide (P i)`, prove
`row k (n+1) i = decide Q` by splitting on the three parent values. -/
macro "ca_step" k:term:max n:term:max i:term:max h:term:max : tactic => `(tactic| (
  rw [row_succ]
  have h1 := $h ($i - 1); have h2 := $h $i; have h3 := $h ($i + 1)
  revert h1 h2 h3
  generalize row $k $n ($i - 1) = a
  generalize row $k $n ($i + 1) = c
  generalize row $k $n $i = b
  intro h1 h2 h3
  cases a <;> cases b <;> cases c <;> simp only [rule, Bool.toNat_true, Bool.toNat_false] at * <;>
    norm_num at * <;> omega))

theorem row_zero (k : ℕ) (i : ℤ) : row k 0 i = decide (i = 0) := rfl

/-! ## Rule 217 (A267812) -/

theorem row217_one (i : ℤ) : row 217 1 i = decide (i ≠ 0 ∧ i ≠ -1) := by
  ca_step 217 0 i (row_zero 217)

theorem row217_two (i : ℤ) : row 217 2 i = decide (i ≠ 0) := by
  ca_step 217 1 i row217_one

/-- Explicit description of Rule 217: for `n ≥ 2` every cell is ON except the centre. -/
theorem row217 (n : ℕ) (hn : 2 ≤ n) (i : ℤ) : row 217 n i = decide (i ≠ 0) := by
  induction n, hn using Nat.le_induction generalizing i with
  | base => exact row217_two i
  | succ n hn ih => ca_step 217 n i ih

/-! ## Rule 47 (A266660) -/

theorem row47_one (i : ℤ) : row 47 1 i = decide (i ≠ 1) := by
  ca_step 47 0 i (row_zero 47)

theorem row47_two (i : ℤ) : row 47 2 i = decide (i = 1 ∨ i = 2) := by
  ca_step 47 1 i row47_one

theorem row47_even_to_odd (n : ℕ) (h : ∀ i, row 47 n i = decide (i = n - 1 ∨ i = n)) (i : ℤ) :
    row 47 (n + 1) i = decide (i ≠ n ∧ i ≠ n + 1) := by
  ca_step 47 n i h

theorem row47_odd_to_even (n : ℕ) (h : ∀ i, row 47 n i = decide (i ≠ n - 1 ∧ i ≠ n)) (i : ℤ) :
    row 47 (n + 1) i = decide (i = n ∨ i = n + 1) := by
  ca_step 47 n i h

/-- Explicit description of Rule 47 (infinite line): for `m ≥ 1`, row `2m` has exactly the
two cells `2m-1, 2m` ON, and row `2m+1` has exactly the two cells `2m, 2m+1` OFF. -/
theorem row47 (m : ℕ) (hm : 1 ≤ m) :
    (∀ i : ℤ, row 47 (2 * m) i = decide (i = 2 * (m : ℤ) - 1 ∨ i = 2 * (m : ℤ))) ∧
    (∀ i : ℤ, row 47 (2 * m + 1) i = decide (i ≠ 2 * (m : ℤ) ∧ i ≠ 2 * (m : ℤ) + 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hev : ∀ i : ℤ, row 47 (2 * 1) i = decide (i = 2 * ((1 : ℕ) : ℤ) - 1 ∨ i = 2 * ((1:ℕ) : ℤ)) := by
      intro i; rw [show 2 * 1 = 2 from rfl, row47_two]; norm_num
    refine ⟨hev, fun i => ?_⟩
    ca_step 47 (2 * 1) i hev
  | succ m hm ih =>
    have hev : ∀ i : ℤ, row 47 (2 * (m + 1)) i =
        decide (i = 2 * ((m + 1 : ℕ) : ℤ) - 1 ∨ i = 2 * ((m + 1 : ℕ) : ℤ)) := by
      intro i
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
      push_cast
      ca_step 47 (2 * m + 1) i ih.2
    refine ⟨hev, fun i => ?_⟩
    push_cast at hev ⊢
    ca_step 47 (2 * (m + 1)) i hev

/-! ## Rule 214 (A267804)

`j = n - i` is the distance from the right end of the (2n+1)-cell window. -/

def spec214 (n : ℕ) (i : ℤ) : Bool := decide (
  -(n : ℤ) ≤ i ∧ i ≤ n ∧ ((n : ℤ) - i ≤ 2 ∨ ((n : ℤ) % 2 = 0 ∧ ((n : ℤ) - i) % 4 ≠ 3) ∨
    ((n : ℤ) % 2 = 1 ∧ (((n : ℤ) - i) % 4 = 1 ∨ ((n : ℤ) - i) % 4 = 2))))

/-- Explicit description of Rule 214. -/
theorem row214 (n : ℕ) (i : ℤ) : row 214 n i = spec214 n i := by
  induction n generalizing i with
  | zero => rw [row_zero]; unfold spec214; simp only [decide_eq_decide]; omega
  | succ n ih =>
    simp only [spec214] at ih ⊢
    push_cast
    ca_step 214 n i ih

/-! ## Rule 109 (A267211)

Left half (`i ≤ 0`) of row `n`: background, the two edge cells, then the travelling
period-12 word `Q = 001010111110` read at index `(i + 4n) mod 12`; right half by symmetry. -/
/-- The travelling period-12 word `Q = 001010111110` (index `k mod 12`). -/
def Q (k : ℤ) : Bool :=
  decide (k % 12 = 2 ∨ k % 12 = 4 ∨ k % 12 = 6 ∨ k % 12 = 7 ∨ k % 12 = 8 ∨ k % 12 = 9 ∨
    k % 12 = 10)

theorem Q_mod (k a : ℤ) : Q (k + a) = Q (k % 12 + a) := by
  simp only [Q, decide_eq_decide]; omega

/-- Interior consistency: the word `Q` moved by 4 is one Rule-109 step of `Q`. -/
theorem Q_step (k : ℤ) : Q (k + 4) = rule 109 (Q (k + -1)) (Q (k + 0)) (Q (k + 1)) := by
  rw [Q_mod k 4, Q_mod k (-1), Q_mod k 0, Q_mod k 1]
  have h0 : 0 ≤ k % 12 := by omega
  have h1 : k % 12 < 12 := by omega
  generalize k % 12 = r at *
  interval_cases r <;> decide

/-- Centre symmetry: `Q(4n-1) = Q(4n+1)`. -/
theorem Q_centre (n : ℤ) : Q (4 * n + -1) = Q (4 * n + 1) := by
  simp only [Q, decide_eq_decide]; omega


theorem rule109_eq (l c r : Bool) :
    rule 109 l c r = !((!c && l && !r) || (!c && !l && r) || (l && c && r)) := by
  cases l <;> cases c <;> cases r <;> decide

/-- Left-right symmetric rules give symmetric rows. -/
theorem row_symm (k : ℕ) (hk : ∀ l c r, rule k l c r = rule k r c l) (n : ℕ) (i : ℤ) :
    row k n (-i) = row k n i := by
  induction n generalizing i with
  | zero => simp only [row_zero, decide_eq_decide]; omega
  | succ n ih =>
    rw [row_succ, row_succ, hk, show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring,
      ih, ih, ih]

/-- Left half of row `n` of Rule 109 (for `i ≤ 0`). -/
def Lft (n : ℕ) (i : ℤ) : Bool :=
  if i < -(n : ℤ) then decide ((n : ℤ) % 2 = 1)
  else if i = -(n : ℤ) then decide ((n : ℤ) % 2 = 0)
  else if i = -(n : ℤ) + 1 then true
  else Q (i + 4 * n)

theorem Lft_bg {n : ℕ} {i : ℤ} (h : i < -(n : ℤ)) : Lft n i = decide ((n : ℤ) % 2 = 1) := by
  simp only [Lft, if_pos h]
theorem Lft_e0 {n : ℕ} {i : ℤ} (h : i = -(n : ℤ)) : Lft n i = decide ((n : ℤ) % 2 = 0) := by
  simp only [Lft, if_neg (show ¬ i < -(n : ℤ) by omega), if_pos h]
theorem Lft_e1 {n : ℕ} {i : ℤ} (h : i = -(n : ℤ) + 1) : Lft n i = true := by
  simp only [Lft, if_neg (show ¬ i < -(n : ℤ) by omega), if_neg (show ¬ i = -(n : ℤ) by omega),
    if_pos h]
theorem Lft_Q {n : ℕ} {i : ℤ} (h : -(n : ℤ) + 2 ≤ i) : Lft n i = Q (i + 4 * n) := by
  simp only [Lft, if_neg (show ¬ i < -(n : ℤ) by omega), if_neg (show ¬ i = -(n : ℤ) by omega),
    if_neg (show ¬ i = -(n : ℤ) + 1 by omega)]

/-- Bool normalisation followed by `omega`, for goals built from `decide`, `Q` and Rule 109. -/
macro "bool_omega" : tactic => `(tactic| (
  try simp only [rule109_eq, Q]
  rw [Bool.eq_iff_iff]
  try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_true,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
    Bool.true_eq_false, Bool.false_eq_true, iff_true, true_iff, iff_false, false_iff]
  try push_cast
  omega))

theorem row109_left_small (n : ℕ) (hn : n ≤ 3) (i : ℤ) (hi : i ≤ 0) : row 109 n i = Lft n i := by
  have h0 : ∀ i, row 109 0 i = decide (i = 0) := row_zero 109
  have h1 : ∀ i, row 109 1 i = decide (i ≠ -1 ∧ i ≠ 1) := fun i => by ca_step 109 0 i h0
  have h2 : ∀ i, row 109 2 i = decide (-2 ≤ i ∧ i ≤ 2) := fun i => by ca_step 109 1 i h1
  have h3 : ∀ i, row 109 3 i = decide (i = -2 ∨ i = 2 ∨ i < -3 ∨ 3 < i) := fun i => by
    ca_step 109 2 i h2
  interval_cases n
  · rw [h0]; simp only [Lft]; push_cast; split_ifs <;> first | bool_omega | (simp [Q] <;> omega) | simp_all [Q]
  · rw [h1]; simp only [Lft]; push_cast; split_ifs <;> first | bool_omega | (simp [Q] <;> omega) | simp_all [Q]
  · rw [h2]; simp only [Lft]; push_cast; split_ifs <;> first | bool_omega | (simp [Q] <;> omega) | simp_all [Q]
  · rw [h3]; simp only [Lft]; push_cast; split_ifs <;> first | bool_omega | (simp [Q] <;> omega) | simp_all [Q]

theorem row109_left (n : ℕ) : ∀ i : ℤ, i ≤ 0 → row 109 n i = Lft n i := by
  induction n with
  | zero => exact row109_left_small 0 (by norm_num)
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge n 3 with hn | hn
    · exact row109_left_small (n + 1) (by omega) i hi
    have hL : row 109 n (i - 1) = Lft n (i - 1) := ih _ (by omega)
    have hC : row 109 n i = Lft n i := ih _ hi
    rw [row_succ, hL, hC]
    have hn' : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rcases (show i < -(n : ℤ) - 1 ∨ i = -(n : ℤ) - 1 ∨ i = -(n : ℤ) ∨ i = -(n : ℤ) + 1 ∨
        i = -(n : ℤ) + 2 ∨ (-(n : ℤ) + 3 ≤ i ∧ i ≤ -1) ∨ i = 0 by omega) with h | h | h | h | h | h | h
    · rw [ih (i + 1) (by omega), Lft_bg (n := n) (i := i - 1) (by omega), Lft_bg (n := n) (i := i) (by omega), Lft_bg (n := n) (i := i + 1) (by omega), Lft_bg (n := n + 1) (i := i) (by omega)]; bool_omega
    · rw [ih (i + 1) (by omega), Lft_bg (n := n) (i := i - 1) (by omega), Lft_bg (n := n) (i := i) (by omega), Lft_e0 (n := n) (i := i + 1) (by omega), Lft_e0 (n := n + 1) (i := i) (by omega)]; bool_omega
    · rw [ih (i + 1) (by omega), Lft_bg (n := n) (i := i - 1) (by omega), Lft_e0 (n := n) (i := i) (by omega), Lft_e1 (n := n) (i := i + 1) (by omega), Lft_e1 (n := n + 1) (i := i) (by omega)]; bool_omega
    · rw [ih (i + 1) (by omega), Lft_e0 (n := n) (i := i - 1) (by omega), Lft_e1 (n := n) (i := i) (by omega), Lft_Q (n := n) (i := i + 1) (by omega), Lft_Q (n := n + 1) (i := i) (by omega)]; subst h; bool_omega
    · rw [ih (i + 1) (by omega), Lft_e1 (n := n) (i := i - 1) (by omega), Lft_Q (n := n) (i := i) (by omega), Lft_Q (n := n) (i := i + 1) (by omega), Lft_Q (n := n + 1) (i := i) (by omega)]; subst h; bool_omega
    · rw [ih (i + 1) (by omega), Lft_Q (n := n) (i := i - 1) (by omega), Lft_Q (n := n) (i := i) (by omega), Lft_Q (n := n) (i := i + 1) (by omega), Lft_Q (n := n + 1) (i := i) (by omega)]
      have := Q_step (i + 4 * n)
      rw [show i + 4 * n + 4 = i + 4 * ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        show i + 4 * n + -1 = i - 1 + 4 * n by ring, show i + 4 * n + 0 = i + 4 * n by ring,
        show i + 4 * (n : ℤ) + 1 = i + 1 + 4 * n by ring] at this
      exact this.symm
    · subst h
      rw [← row_symm 109 (by decide) n (0 + 1), ih _ (by omega),
        Lft_Q (n := n) (i := 0 - 1) (by omega), Lft_Q (n := n) (i := 0) (by omega),
        Lft_Q (n := n) (i := -(0 + 1)) (by omega), Lft_Q (n := n + 1) (i := 0) (by omega)]
      bool_omega

/-- Explicit description of Rule 109 on the whole infinite line. -/
theorem row109 (n : ℕ) (i : ℤ) : row 109 n i = Lft n (-|i|) := by
  rcases le_total i 0 with h | h
  · rw [abs_of_nonpos h, neg_neg]; exact row109_left n i h
  · rw [abs_of_nonneg h, ← row_symm 109 (by decide) n i]; exact row109_left n (-i) (by omega)


/-! ## Reading a row as a number (the OEIS convention)

The OEIS programs truncate row `n` to the window `-n ≤ i ≤ n` and read it left to right as
digits; `j = n - i` is the place value (distance from the right end). -/

/-- Row `n` of rule `k`, window `[-n, n]`, read as a base-`b` numeral. -/
def val (k n b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * n + 1), if row k n ((n : ℤ) - j) then b ^ j else 0

theorem geom (b m : ℕ) (hb : 1 ≤ b) : (∑ j ∈ Finset.range m, b ^ j) * (b - 1) + 1 = b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih, pow_succ]
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

/-! ### A267812 (Rule 217, decimal value of the binary row) -/

theorem A267812_closed (n : ℕ) (hn : 2 ≤ n) : val 217 n 2 + 2 ^ n + 1 = 2 * 4 ^ n := by
  have hterm : ∀ j ∈ Finset.range (2 * n + 1),
      (if row 217 n ((n : ℤ) - j) then 2 ^ j else 0) + (if j = n then 2 ^ j else 0) = 2 ^ j := by
    intro j _
    rw [row217 n hn]
    by_cases h : j = n
    · subst h; simp
    · have : ((n : ℤ) - j ≠ 0) := by omega
      simp [this, h]
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (2 * n + 1)) n (fun j => 2 ^ j),
    if_pos (Finset.mem_range.mpr (by omega))] at hsum
  have g := geom 2 (2 * n + 1) (by norm_num)
  simp only [Nat.add_one_sub_one, mul_one] at g
  unfold val
  rw [hsum, g, pow_succ, pow_mul]; norm_num; ring

/-- Barker's recurrence for A267812: `a(n) = 7a(n-1) - 14a(n-2) + 8a(n-3)` for `n > 4`. -/
theorem A267812_rec (n : ℕ) (hn : 5 ≤ n) :
    (val 217 n 2 : ℤ) = 7 * val 217 (n - 1) 2 - 14 * val 217 (n - 2) 2 + 8 * val 217 (n - 3) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e : ∀ k, 2 ≤ k → (val 217 k 2 : ℤ) = 2 * 4 ^ k - 2 ^ k - 1 := by
    intro k hk; have := A267812_closed k hk; zify at this; linarith
  rw [e _ (by omega), show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, e _ (by omega), e _ (by omega), e _ (by omega)]
  ring

/-! ### A266660 (Rule 47, binary row written in decimal) -/

theorem row47_even (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) (i : ℤ) :
    row 47 n i = decide (i = (n : ℤ) - 1 ∨ i = n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [(row47 m (by omega)).1 i]; push_cast; rfl

theorem row47_odd (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) (i : ℤ) :
    row 47 n i = decide (i ≠ (n : ℤ) - 1 ∧ i ≠ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [(row47 m (by omega)).2 i]; push_cast; simp only [decide_eq_decide]; omega

/-- Keller's conjecture, even part: `a(n) = 11` for even `n > 1`. -/
theorem A266660_even (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) : val 47 n 10 = 11 := by
  unfold val
  obtain ⟨m, hm⟩ : ∃ m, 2 * n + 1 = m + 2 := ⟨2 * n - 1, by omega⟩
  rw [hm, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp only [row47_even n hn he]; norm_num
  · intro j _
    rw [row47_even n hn he]
    have h1 : ¬ ((n : ℤ) - ((j + 1 + 1 : ℕ) : ℤ) = n - 1 ∨ (n : ℤ) - ((j + 1 + 1 : ℕ) : ℤ) = n) := by
      push_cast; omega
    rw [decide_eq_false h1]; rfl

/-- Keller's conjecture, odd part: `9 a(n) = 10·100^n - 100` for odd `n > 1`. -/
theorem A266660_odd (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) : 9 * val 47 n 10 + 100 = 10 * 100 ^ n := by
  unfold val
  obtain ⟨m, hm⟩ : ∃ m, 2 * n + 1 = m + 2 := ⟨2 * n - 1, by omega⟩
  have h0 : row 47 n ((n : ℤ) - ((0 : ℕ) : ℤ)) = false := by
    rw [row47_odd n hn ho]; simp
  have h1 : row 47 n ((n : ℤ) - ((0 + 1 : ℕ) : ℤ)) = false := by
    rw [row47_odd n hn ho]; simp
  have hr : ∀ j ∈ Finset.range m, (if row 47 n ((n : ℤ) - ((j + 1 + 1 : ℕ) : ℤ)) then 10 ^ (j + 1 + 1)
      else 0) = 100 * 10 ^ j := by
    intro j _
    rw [row47_odd n hn ho]
    have : ((n : ℤ) - ((j + 1 + 1 : ℕ) : ℤ) ≠ n - 1 ∧ (n : ℤ) - ((j + 1 + 1 : ℕ) : ℤ) ≠ n) := by
      push_cast; omega
    rw [decide_eq_true this, if_pos rfl]; ring
  rw [hm, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl hr, h0, h1,
    ← Finset.mul_sum]
  have g := geom 10 m (by norm_num)
  have hm' : m = 2 * n - 1 := by omega
  have : 10 * 100 ^ n = 100 * 10 ^ m := by
    rw [hm', show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_add]
    congr 1; omega
  rw [this, ← g]; simp; ring

/-- Barker's recurrence for A266660: `a(n) = 10001 a(n-2) - 10000 a(n-4)` for `n > 5`. -/
theorem A266660_rec (n : ℕ) (hn : 6 ≤ n) :
    (val 47 n 10 : ℤ) = 10001 * val 47 (n - 2) 10 - 10000 * val 47 (n - 4) 10 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [A266660_even n (by omega) h, A266660_even (n - 2) (by omega) (by omega),
      A266660_even (n - 4) (by omega) (by omega)]; norm_num
  · have e : ∀ k, 3 ≤ k → k % 2 = 1 → (9 * val 47 k 10 : ℤ) = 10 * 100 ^ k - 100 := by
      intro k hk ho; have := A266660_odd k hk ho; zify at this; linarith
    have e1 := e n (by omega) h
    have e2 := e (n - 2) (by omega) (by omega)
    have e3 := e (n - 4) (by omega) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega] at *
    have : (9 : ℤ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ this
    rw [show (9 : ℤ) * (10001 * val 47 (m + 2) 10 - 10000 * val 47 m 10) =
      10001 * (9 * val 47 (m + 2) 10) - 10000 * (9 * val 47 m 10) by ring, e1, e2, e3]
    ring

/-! ### A267804 (Rule 214, binary row written in decimal) -/

theorem A267804_step (n : ℕ) :
    val 214 (n + 2) 10 = val 214 n 10 + 10 ^ (2 * n + 1) * (if n % 2 = 0 then 1011 else 1100) := by
  unfold val
  rw [show 2 * (n + 2) + 1 = (2 * n + 1) + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hold : ∀ j ∈ Finset.range (2 * n + 1),
      (if row 214 (n + 2) (((n + 2 : ℕ) : ℤ) - j) then 10 ^ j else 0) =
      (if row 214 n ((n : ℤ) - j) then 10 ^ j else 0) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have : spec214 (n + 2) (((n + 2 : ℕ) : ℤ) - j) = spec214 n ((n : ℤ) - j) := by
      simp only [spec214, decide_eq_decide]; push_cast; omega
    rw [row214, row214, this]
  rw [Finset.sum_congr rfl hold]
  have ON : ∀ j : ℕ, spec214 (n + 2) (((n + 2 : ℕ) : ℤ) - j) = true →
      row 214 (n + 2) (((n + 2 : ℕ) : ℤ) - j) = true := fun j h => by rw [row214]; exact h
  have OFF : ∀ j : ℕ, spec214 (n + 2) (((n + 2 : ℕ) : ℤ) - j) = false →
      row 214 (n + 2) (((n + 2 : ℕ) : ℤ) - j) = false := fun j h => by rw [row214]; exact h
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ON (2 * n + 1) (by simp only [spec214, decide_eq_true_eq]; push_cast; omega),
      ON (2 * n + 1 + 1) (by simp only [spec214, decide_eq_true_eq]; push_cast; omega),
      OFF (2 * n + 1 + 1 + 1) (by simp only [spec214, decide_eq_false_iff_not]; push_cast; omega),
      ON (2 * n + 1 + 1 + 1 + 1) (by simp only [spec214, decide_eq_true_eq]; push_cast; omega),
      if_pos h]
    simp only [if_true, Bool.false_eq_true, if_false]; ring
  · rw [OFF (2 * n + 1) (by simp only [spec214, decide_eq_false_iff_not]; push_cast; omega),
      OFF (2 * n + 1 + 1) (by simp only [spec214, decide_eq_false_iff_not]; push_cast; omega),
      ON (2 * n + 1 + 1 + 1) (by simp only [spec214, decide_eq_true_eq]; push_cast; omega),
      ON (2 * n + 1 + 1 + 1 + 1) (by simp only [spec214, decide_eq_true_eq]; push_cast; omega),
      if_neg (show ¬ (n % 2 = 0) by omega)]
    simp only [if_true, Bool.false_eq_true, if_false]; ring

/-- Barker's recurrence for A267804: `a(n) = 10001 a(n-2) - 10000 a(n-4)` for `n > 3`. -/
theorem A267804_rec (n : ℕ) (hn : 4 ≤ n) :
    (val 214 n 10 : ℤ) = 10001 * val 214 (n - 2) 10 - 10000 * val 214 (n - 4) 10 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega]
  have h1 := A267804_step (m + 2)
  have h2 := A267804_step m
  rw [show m + 4 = m + 2 + 2 by ring, h1, h2]
  have hp : (m + 2) % 2 = m % 2 := by omega
  rw [hp]
  push_cast
  rw [show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by ring, pow_add]
  ring

/-! ### A266660: Barker's closed form -/

theorem A266660_barker (n : ℕ) (hn : 2 ≤ n) :
    18 * (val 47 n 10 : ℤ) = 199 * (-1) ^ n + 10 ^ (2 * n + 1) - (-1) ^ n * 10 ^ (2 * n + 1) - 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [A266660_even n hn h]
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [pow_mul]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have := A266660_odd (2 * m + 1) (by omega) h
    zify at this
    have hneg : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have e : (10 : ℤ) ^ (2 * (2 * m + 1) + 1) = 10 * 100 ^ (2 * m + 1) := by
      rw [show (100 : ℤ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    rw [hneg, e]; push_cast at this; linarith

/-! ### A267211 (Rule 109, number of ON cells in the window) -/

/-- Cell number `u` (counted from the left end `u = 0`) of the left half of row `m`, as 0/1. -/
def h109 (m u : ℕ) : ℕ := (Lft m ((u : ℤ) - m)).toNat

/-- The number of ON cells is twice the left half plus the centre (mirror symmetry). -/
theorem count109 (m : ℕ) :
    val 109 m 1 = 2 * (∑ u ∈ Finset.range m, h109 m u) + h109 m m := by
  unfold val
  have hf : ∀ j : ℕ, (if row 109 m ((m : ℤ) - j) then 1 ^ j else 0) =
      (Lft m (-|(m : ℤ) - j|)).toNat := by
    intro j; rw [row109]; cases Lft m (-|(m : ℤ) - j|) <;> simp
  simp only [hf]
  rw [show 2 * m + 1 = m + (1 + m) by ring, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one]
  have h1 : ∀ u ∈ Finset.range m, (Lft m (-|(m : ℤ) - u|)).toNat = h109 m u := by
    intro u hu; have := Finset.mem_range.mp hu
    unfold h109; congr 2; rw [abs_of_pos (by omega)]; ring
  have h2 : ∀ x ∈ Finset.range m, (Lft m (-|(m : ℤ) - ((m + (1 + x) : ℕ) : ℤ)|)).toNat =
      h109 m (m - 1 - x) := by
    intro x hx; have := Finset.mem_range.mp hx
    unfold h109; congr 2; push_cast; rw [abs_of_neg (by omega)]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_range_reflect (fun u => h109 m u) m]
  have : (Lft m (-|(m : ℤ) - ((m + 0 : ℕ) : ℤ)|)).toNat = h109 m m := by
    unfold h109; congr 2; push_cast; simp
  rw [this]; ring

theorem h109_shift (n u : ℕ) (hu : u ≤ n) : h109 (n + 4) u = h109 n u := by
  unfold h109; congr 1
  rcases (show u = 0 ∨ u = 1 ∨ 2 ≤ u by omega) with h | h | h
  · rw [Lft_e0 (by push_cast; omega), Lft_e0 (by push_cast; omega)]
    simp only [decide_eq_decide]; push_cast; omega
  · rw [Lft_e1 (by push_cast; omega), Lft_e1 (by push_cast; omega)]
  · rw [Lft_Q (by push_cast; omega), Lft_Q (by push_cast; omega)]
    simp only [Q, decide_eq_decide]; push_cast; omega

theorem h109_Q (m u : ℕ) (hu : 2 ≤ u) : h109 m u = (Q ((u : ℤ) + 3 * m)).toNat := by
  unfold h109; rw [Lft_Q (by omega)]; congr 2; ring

/-- The increment over four steps. -/
def E (n : ℕ) : ℤ :=
  2 * ((Q (4 * n)).toNat + (Q (4 * n + 1)).toNat + (Q (4 * n + 2)).toNat + (Q (4 * n + 3)).toNat)
    + (Q (4 * n + 4)).toNat - (Q (4 * n)).toNat

theorem A267211_step (n : ℕ) (hn : 2 ≤ n) :
    (val 109 (n + 4) 1 : ℤ) = val 109 n 1 + E n := by
  rw [count109, count109, Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun u hu => h109_shift n u (Finset.mem_range.mp hu).le)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h109_Q _ _ (by omega), h109_Q _ _ (by omega), h109_Q _ _ (by omega), h109_Q _ _ (by omega),
    h109_Q _ _ (by omega), h109_Q _ _ (by omega)]
  have q : ∀ a b : ℤ, a = b → (Q a).toNat = (Q b).toNat := fun a b h => by rw [h]
  unfold E
  push_cast
  have k0 : Q ((n : ℤ) + 0 + 3 * ((n : ℤ) + 4)) = Q (4 * n) := by
    simp only [Q, decide_eq_decide]; omega
  have k1 : Q ((n : ℤ) + 1 + 3 * ((n : ℤ) + 4)) = Q (4 * n + 1) := by
    simp only [Q, decide_eq_decide]; omega
  have k2 : Q ((n : ℤ) + 2 + 3 * ((n : ℤ) + 4)) = Q (4 * n + 2) := by
    simp only [Q, decide_eq_decide]; omega
  have k3 : Q ((n : ℤ) + 3 + 3 * ((n : ℤ) + 4)) = Q (4 * n + 3) := by
    simp only [Q, decide_eq_decide]; omega
  have k4 : Q ((n : ℤ) + 4 + 3 * ((n : ℤ) + 4)) = Q (4 * n + 4) := by
    simp only [Q, decide_eq_decide]; omega
  have k5 : Q ((n : ℤ) + 3 * (n : ℤ)) = Q (4 * n) := by
    simp only [Q, decide_eq_decide]; omega
  simp only [k0, k1, k2, k3, k4, k5]
  ring

theorem E_period (n : ℕ) : E (n + 3) = E n := by
  have m12 : ∀ a : ℤ, Q (a + 12) = Q a := fun a => by
    simp only [Q, decide_eq_decide]; omega
  unfold E; push_cast
  rw [show 4 * ((n : ℤ) + 3) = 4 * n + 12 by ring, show 4 * (n : ℤ) + 12 + 1 = 4 * n + 1 + 12 by ring,
    show 4 * (n : ℤ) + 12 + 2 = 4 * n + 2 + 12 by ring, show 4 * (n : ℤ) + 12 + 3 = 4 * n + 3 + 12 by ring,
    show 4 * (n : ℤ) + 12 + 4 = 4 * n + 4 + 12 by ring, m12, m12, m12, m12, m12]

theorem val109_small : val 109 1 1 = 1 ∧ val 109 4 1 = 7 ∧ val 109 5 1 = 7 ∧ val 109 8 1 = 13 := by
  simp only [count109, h109, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Lft, Q]
  norm_num

/-- Barker's recurrence for A267211: `a(n) = a(n-3) + a(n-4) - a(n-7)` for `n > 7`. -/
theorem A267211_rec (n : ℕ) (hn : 8 ≤ n) :
    (val 109 n 1 : ℤ) = val 109 (n - 3) 1 + val 109 (n - 4) 1 - val 109 (n - 7) 1 := by
  rcases (show n = 8 ∨ 9 ≤ n by omega) with rfl | h
  · obtain ⟨a, b, c, d⟩ := val109_small
    norm_num [a, b, c, d]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  rw [show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 7 = m by omega]
  have e1 := A267211_step (m + 3) (by omega)
  have e2 := A267211_step m (by omega)
  rw [E_period] at e1
  rw [show m + 7 = m + 3 + 4 by ring, e1, e2]; ring

#print axioms row109
#print axioms row214
#print axioms row217
#print axioms row47
#print axioms A267812_rec
#print axioms A266660_rec
#print axioms A266660_barker
#print axioms A267804_rec
#print axioms A267211_rec

end ECAGroup1
