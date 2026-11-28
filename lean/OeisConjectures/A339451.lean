import Mathlib

/-!
# A339451: a Gray-code-like counter

OEIS A339451 (Allan Wechsler, Dec 2020): "Gray-code-like sequence in which, at each step,
the least significant bit that has never been toggled from the previous value, is toggled."
Conjectured connection: "the position of the bit that is toggled to derive a(n) from a(n-1)
is A215020(n); the sequence of absolute differences of this sequence is A182105".

Model (as in Heinz's Maple program): every value `h` has a counter `c h`, initially `0`.
When the walk leaves `h` it toggles bit `c h` and then increments `c h`.

We prove (`toggle_eq_t`) that the toggled bit at step `n ≥ 1` is `t n`, the `n`-th entry
of the table "row k = 0, 1, ..., v2(k)" (= A215020, see `SkewBinary.lean`), and that
`|a(n) - a(n-1)| = 2^(t n)` (`abs_diff_eq`).  The proof is the excursion lemma: from a fresh
sub-cube the walk visits it with toggle order `F_m = F_{m-1}, m-1, F_{m-1}, m-1`.

The table definitions are repeated from `SkewBinary.lean` so the file is self-contained.
-/

namespace A339451

/-! ## The table `t` (copied from `SkewBinary.lean`) -/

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

def C (m : ℕ) : List ℕ := tab (2 ^ m - 1)

lemma tab_two_pow (m : ℕ) : tab (2 ^ m) = C m ++ List.range (m + 1) := by
  have h : 2 ^ m = (2 ^ m - 1) + 1 := by have := Nat.one_le_two_pow (n := m); omega
  rw [C, tab, h, ← List.range'_append_1, List.flatMap_append, ← tab]
  have e : 1 + (2 ^ m - 1) = 2 ^ m := by omega
  simp [row, e, v2_two_pow]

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

lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (lt_of_lt_of_le hi h.length_le),
    h.getElem]

/-! ## The walk -/

/-- State: current value and the per-value counters. -/
abbrev State := ℕ × (ℕ → ℕ)

/-- One step: output the toggled bit `c h`, move to `h xor 2^(c h)`, increment `c h`. -/
def step (s : State) : ℕ × State :=
  (s.2 s.1, (s.1 ^^^ 2 ^ (s.2 s.1), Function.update s.2 s.1 (s.2 s.1 + 1)))

/-- Run `n` steps, collecting the toggled bits. -/
def run : ℕ → State → List ℕ × State
  | 0, s => ([], s)
  | n + 1, s => ((step s).1 :: (run n (step s).2).1, (run n (step s).2).2)

lemma run_add (a b : ℕ) (s : State) :
    run (a + b) s = ((run a s).1 ++ (run b (run a s).2).1, (run b (run a s).2).2) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by ring, run, ih, run]; simp

lemma length_run (n : ℕ) (s : State) : (run n s).1.length = n := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => simp [run, ih]

lemma run_prefix {a b : ℕ} (h : a ≤ b) (s : State) : (run a s).1 <+: (run b s).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add]; exact List.prefix_append _ _

/-- Start: value `0`, every counter `0`. -/
def init : State := (0, fun _ => 0)

/-- `a n` = A339451(n), the value after `n` steps. -/
def a (n : ℕ) : ℕ := (run n init).2.1

/-- The bit toggled to go from `a (n-1)` to `a n` (`n ≥ 1`). -/
def toggle (n : ℕ) : ℕ := (run n init).1.getD (n - 1) 0

/-- Toggle order of an excursion through a fresh `m`-cube. -/
def F : ℕ → List ℕ
  | 0 => []
  | m + 1 => F m ++ [m] ++ F m ++ [m]

/-! ## Excursion lemma -/

lemma two_pow_xor_ne (k x : ℕ) (hx : x < 2 ^ k) (x' : ℕ) (hx' : x' < 2 ^ k) :
    2 ^ k ^^^ x ≠ x' := by
  intro h
  have : x' ^^^ x < 2 ^ k := Nat.xor_lt_two_pow hx' hx
  rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  omega

lemma xor_cancel_left {z u v : ℕ} (h : z ^^^ u = z ^^^ v) : u = v := by
  have h' := congrArg (z ^^^ ·) h
  simpa [← Nat.xor_assoc] using h'

lemma run_one (s : State) : run 1 s = ([(step s).1], (step s).2) := rfl

/-- **Lemma 1 (excursion).** If every value of the cube `z xor [0, 2^m)` has counter `0`,
then the next `2^(m+1) - 2` steps toggle bits in the order `F m`, return to `z`, leave
`c z = m`, and change no counter outside the cube. -/
lemma excursion (m : ℕ) : ∀ (z : ℕ) (c : ℕ → ℕ), (∀ x < 2 ^ m, c (z ^^^ x) = 0) →
    ∃ c' : ℕ → ℕ, run (2 ^ (m + 1) - 2) (z, c) = (F m, (z, c')) ∧ c' z = m ∧
      ∀ y, (∀ x < 2 ^ m, y ≠ z ^^^ x) → c' y = c y := by
  induction m with
  | zero =>
    intro z c hc
    refine ⟨c, by simp [run, F], by simpa using hc 0 (by norm_num), fun _ _ => rfl⟩
  | succ k ih =>
    intro z c hc
    have hk : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hk1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hkp : 0 < 2 ^ k := Nat.two_pow_pos k
    -- phase 1: the lower half-cube `A = z xor [0, 2^k)`
    obtain ⟨c1, h1, hc1z, hc1⟩ := ih z c (fun x hx => hc x (by omega))
    -- phase 2: the upper half-cube `B = z' xor [0, 2^k)` is still fresh
    have hfresh : ∀ x < 2 ^ k,
        Function.update c1 z (k + 1) ((z ^^^ 2 ^ k) ^^^ x) = 0 := by
      intro x hx
      have hzx : (z ^^^ 2 ^ k) ^^^ x = z ^^^ (2 ^ k ^^^ x) := by rw [Nat.xor_assoc]
      have hne : (z ^^^ 2 ^ k) ^^^ x ≠ z := by
        rw [hzx]; intro h
        apply two_pow_xor_ne k x hx 0 hkp
        exact xor_cancel_left (h.trans (Nat.xor_zero z).symm)
      rw [Function.update_of_ne hne]
      rw [hc1 _ (fun x' hx' h => by
        rw [hzx] at h
        exact two_pow_xor_ne k x hx x' hx' (xor_cancel_left h))]
      rw [hzx]; exact hc _ (Nat.xor_lt_two_pow hk (by omega))
    obtain ⟨c3, h3, hc3z', hc3⟩ := ih (z ^^^ 2 ^ k) _ hfresh
    have hzz' : z ≠ z ^^^ 2 ^ k := by
      intro h
      have := xor_cancel_left ((Nat.xor_zero z).trans h)
      omega
    have hback : (z ^^^ 2 ^ k) ^^^ 2 ^ k = z := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    refine ⟨Function.update c3 (z ^^^ 2 ^ k) (k + 1), ?_, ?_, ?_⟩
    · have hW : 2 ^ (k + 1 + 1) - 2 = ((2 ^ (k + 1) - 2) + 1) + ((2 ^ (k + 1) - 2) + 1) := by
        rw [pow_succ 2 (k + 1)]; omega
      rw [hW, run_add, run_add (2 ^ (k + 1) - 2) 1, h1]
      simp only [run_one, step, hc1z]
      rw [run_add, h3]
      simp only [run_one, step, hc3z', hback]
      simp [F]
    · rw [Function.update_of_ne hzz']
      rw [hc3 z (fun x hx h => by
        have h' : (z ^^^ 2 ^ k) ^^^ 2 ^ k = (z ^^^ 2 ^ k) ^^^ x := by rw [hback]; exact h
        have := xor_cancel_left h'
        omega)]
      simp
    · intro y hy
      have hyz' : y ≠ z ^^^ 2 ^ k := hy (2 ^ k) hk
      rw [Function.update_of_ne hyz']
      rw [hc3 y (fun x hx h => by
        apply hy (2 ^ k ^^^ x) (Nat.xor_lt_two_pow hk (by omega))
        rw [h, Nat.xor_assoc])]
      have hyz : y ≠ z := by simpa using hy 0 (by positivity)
      rw [Function.update_of_ne hyz]
      exact hc1 y (fun x hx => hy x (by omega))

/-- `F m = C m ++ (0..m-1)`. -/
lemma F_eq (m : ℕ) : F m = C m ++ List.range m := by
  induction m with
  | zero => simp [F, C, tab]
  | succ m ih =>
    rw [F, ih, C_succ, List.range_succ]
    simp

lemma toggles_block (m : ℕ) : (run (2 ^ (m + 1) - 2) init).1 = C m ++ List.range m := by
  obtain ⟨c', h, -, -⟩ := excursion m 0 (fun _ => 0) (fun _ _ => rfl)
  rw [init, h, F_eq]

/-- **A339451, first conjecture.** The bit toggled at step `n ≥ 1` is `t n` = A215020(n). -/
theorem toggle_eq_t (n : ℕ) (hn : 1 ≤ n) : toggle n = t n := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hN : n ≤ 2 ^ (n + 1) - 2 := by rw [pow_succ]; omega
  rw [toggle, t, getD_of_prefix (run_prefix hN init) (by rw [length_run]; omega),
    toggles_block]
  have hpre : C n ++ List.range n <+: tab (2 ^ n) := by
    rw [tab_two_pow, List.range_succ, ← List.append_assoc]; exact List.prefix_append _ _
  have hlen : n - 1 < (C n ++ List.range n).length := by
    rw [← toggles_block, length_run]; rw [pow_succ]; omega
  rw [getD_of_prefix hpre hlen]
  exact (getD_of_prefix (tab_prefix hlt.le) (by have := length_tab_ge n; omega)).symm

/-- `a n = a (n-1) xor 2^(toggle n)`. -/
lemma a_succ (n : ℕ) : a (n + 1) = a n ^^^ 2 ^ toggle (n + 1) := by
  have h := run_add n 1 init
  have e1 : (run 1 (run n init).2) = ([(run n init).2.2 (run n init).2.1],
      ((run n init).2.1 ^^^ 2 ^ ((run n init).2.2 (run n init).2.1), _)) := rfl
  have ht : toggle (n + 1) = (run n init).2.2 (run n init).2.1 := by
    rw [toggle, h, e1, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by simp [length_run])]
    simp [length_run]
  rw [a, a, h, ht, e1]

/-- XOR with a power of two moves a number by exactly that power. -/
lemma xor_two_pow_dist (x b : ℕ) : x ^^^ 2 ^ b = x + 2 ^ b ∨ (x ^^^ 2 ^ b) + 2 ^ b = x := by
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  have hd : (x ^^^ 2 ^ b) / 2 ^ b = x / 2 ^ b ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self hP]
  have hm : (x ^^^ 2 ^ b) % 2 ^ b = x % 2 ^ b := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have e1 := Nat.div_add_mod (x ^^^ 2 ^ b) (2 ^ b)
  have e2 := Nat.div_add_mod x (2 ^ b)
  rw [hd, hm] at e1
  generalize x / 2 ^ b = q at e1 e2
  have hq1 : (q ^^^ 1) / 2 = q / 2 := by
    have := Nat.xor_div_two_pow (a := q) (b := 1) (n := 1); simpa using this
  have hq2 : (q ^^^ 1) % 2 = q % 2 ^^^ 1 := by
    have := Nat.xor_mod_two_pow (a := q) (b := 1) (n := 1); simpa using this
  have e3 := Nat.div_add_mod (q ^^^ 1) 2
  have e4 := Nat.div_add_mod q 2
  rw [hq1, hq2] at e3
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · left
    rw [h, Nat.zero_xor] at e3
    have hr : q ^^^ 1 = q + 1 := by omega
    generalize q ^^^ 1 = r at e1 hr
    subst hr
    have : 2 ^ b * (q + 1) = 2 ^ b * q + 2 ^ b := by ring
    omega
  · right
    rw [h, Nat.xor_self] at e3
    have hr : q = (q ^^^ 1) + 1 := by omega
    generalize q ^^^ 1 = r at e1 hr
    subst hr
    have : 2 ^ b * (r + 1) = 2 ^ b * r + 2 ^ b := by ring
    omega

/-- **A339451, second conjecture.** `|a(n) - a(n-1)| = 2^(A215020 n)` (= A182105(n)). -/
theorem abs_diff_eq (n : ℕ) (hn : 1 ≤ n) : |(a n : ℤ) - a (n - 1)| = 2 ^ t n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, ← toggle_eq_t _ hn, a_succ]
  have hp : (0 : ℤ) < 2 ^ toggle (n + 1) := by positivity
  rcases xor_two_pow_dist (a n) (toggle (n + 1)) with h | h
  · rw [h]; push_cast; rw [add_sub_cancel_left, abs_of_pos hp]
  · have hz : (a n : ℤ) = (((a n ^^^ 2 ^ toggle (n + 1)) : ℕ) : ℤ) + 2 ^ toggle (n + 1) := by
      exact_mod_cast h.symm
    generalize ((a n ^^^ 2 ^ toggle (n + 1) : ℕ) : ℤ) = X at hz ⊢
    rw [hz, sub_add_cancel_left, abs_neg, abs_of_pos hp]

-- Sanity check against the OEIS data of A339451 (0,1,0,2,3,2,0,4,5,4,6,7,6,4,0,8,...).
#eval (List.range 40).map a

#print axioms toggle_eq_t
#print axioms abs_diff_eq

end A339451
