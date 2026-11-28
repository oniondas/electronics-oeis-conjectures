import Mathlib

/-! # OEIS A359509 -- key lemmas -/

namespace A359509

open Nat

/-- Case A witness: n = 2^(s+1) Q + (2^s - 1) is the XOR of three elements of its interval. -/
theorem witness_A (s Q : ℕ) :
    (2^(s+1)*Q + 2^s) ^^^ (2^(s+1)*(Q+1) + 2^s) ^^^ (2^(s+1)*(Q+1) + (2^s - 1))
      = 2^(s+1)*Q + (2^s - 1) := by
  have h1 : 2^s < 2^(s+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2^s - 1 < 2^(s+1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_xor, testBit_two_pow_mul_add _ h1, testBit_two_pow_mul_add _ h2,
    testBit_two_pow, testBit_two_pow_sub_one]
  split_ifs with hj
  · by_cases hs : s = j <;> simp [hs]
  · cases testBit Q (j - (s+1)) <;> cases testBit (Q+1) (j - (s+1)) <;> rfl

/-- Case B witness: 2^(t+1) - 1 = (2^(t+1) + 2^t) XOR (2^(t+1) + 2^t - 1). -/
theorem witness_B (t : ℕ) :
    (2^(t+1)*1 + 2^t) ^^^ (2^(t+1)*1 + (2^t - 1)) = 2^(t+1) - 1 := by
  have h1 : 2^t < 2^(t+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2^t - 1 < 2^(t+1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_xor, testBit_two_pow_mul_add _ h1, testBit_two_pow_mul_add _ h2,
    testBit_two_pow, testBit_two_pow_sub_one]
  split_ifs with hj
  · by_cases hs : t = j <;> simp [hs]; omega
  · simp; omega

/-- Counting lemma over GF(2): the number of coefficient vectors `c : J → ZMod 2` with
`∑ c j • v j = w` is `2^(|J| - rank)` when `w` lies in the span. -/
theorem card_fiber {V J : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype J]
    [DecidableEq J] [DecidableEq V]
    (L : (J → ZMod 2) →ₗ[ZMod 2] V) (w : V) (hw : w ∈ LinearMap.range L) :
    (Finset.univ.filter (fun c => L c = w)).card
      = 2 ^ (Fintype.card J - Module.finrank (ZMod 2) (LinearMap.range L)) := by
  classical
  obtain ⟨c0, hc0⟩ := hw
  have : Fintype (LinearMap.ker L) := Fintype.ofFinite _
  have e : {c // c ∈ Finset.univ.filter (fun c => L c = w)} ≃ LinearMap.ker L :=
    { toFun := fun c => ⟨c.1 - c0, by
          have := (Finset.mem_filter.1 c.2).2; simp [LinearMap.mem_ker, map_sub, this, hc0]⟩
      invFun := fun k => ⟨k.1 + c0, by
          have := k.2; rw [LinearMap.mem_ker] at this; simp [map_add, this, hc0]⟩
      left_inv := fun c => by ext; simp
      right_inv := fun k => by ext; simp }
  have hker : (Finset.univ.filter (fun c => L c = w)).card = Fintype.card (LinearMap.ker L) := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr e
  rw [hker, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)]
  have := LinearMap.finrank_range_add_finrank_ker L
  simp only [Module.finrank_fintype_fun_eq_card, ZMod.card] at this ⊢
  congr 1; omega

instance : Std.Commutative (fun a b : ℕ => a ^^^ b) := ⟨Nat.xor_comm⟩
instance : Std.Associative (fun a b : ℕ => a ^^^ b) := ⟨Nat.xor_assoc⟩

/-- XOR of all elements of a finite set of naturals. -/
def xorSum (T : Finset ℕ) : ℕ := T.fold (fun a b => a ^^^ b) 0 id

/-- A XOR-additive Boolean functional vanishing on `T` vanishes on `xorSum T`. -/
theorem functional_xorSum (F : ℕ → Bool) (h0 : F 0 = false)
    (hadd : ∀ a b, F (a ^^^ b) = (F a ^^ F b)) (T : Finset ℕ)
    (hT : ∀ x ∈ T, F x = false) : F (xorSum T) = false := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [xorSum] using h0
  | insert a T ha ih =>
    have hx : xorSum (insert a T) = a ^^^ xorSum T := by
      simp [xorSum, Finset.fold_insert ha]
    rw [hx, hadd, hT a (Finset.mem_insert_self a T),
      ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))]
    rfl

/-- bits of `2^(s+1)*a + b` (with `b < 2^(s+1)`) at positions `s` and `s+1+i`. -/
theorem bit_low {s a b : ℕ} (hb : b < 2^(s+1)) :
    testBit (2^(s+1)*a + b) s = testBit b s := by
  rw [testBit_two_pow_mul_add _ hb]; simp

theorem bit_high {s a b : ℕ} (hb : b < 2^(s+1)) (i : ℕ) :
    testBit (2^(s+1)*a + b) (s+1+i) = testBit a i := by
  rw [testBit_two_pow_mul_add _ hb, ite_eq_right (by omega)]; congr 1; omega

theorem testBit_s_of_ge {s b : ℕ} (h1 : 2^s ≤ b) (h2 : b < 2^(s+1)) : testBit b s = true := by
  have hr : b - 2^s < 2^s := by rw [pow_succ] at h2; omega
  have : b = 2^s + (b - 2^s) := by omega
  rw [this, testBit_two_pow_add_eq, testBit_lt_two_pow hr]; rfl

/-- Minimality, case A: for `n = 2^(s+1) Q + (2^s-1)` with `Q ≥ 1` (i.e. `n+1` is not a power
of two, `s` = number of trailing ones of `n`), no subset of `{n+1, ..., n+2^(s+1)}` XORs to `n`. -/
theorem minimal_A (s Q : ℕ) (hQ : 0 < Q) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc (2^(s+1)*Q + 2^s) (2^(s+1)*(Q+1) + (2^s - 1))) :
    xorSum T ≠ 2^(s+1)*Q + (2^s - 1) := by
  classical
  -- choose the discriminating functional ψ on the high part
  obtain ⟨e, j, hψQ, hψQ1⟩ : ∃ (e : Bool) (j : ℕ),
      (testBit Q 0 ^^ (e && testBit Q j)) = true ∧
      (testBit (Q+1) 0 ^^ (e && testBit (Q+1) j)) = false := by
    rcases Nat.even_or_odd Q with ⟨q, hq⟩ | ⟨q, hq⟩
    · -- Q even: use the lowest set bit j ≥ 1 of Q
      have hne : Q ≠ 0 := by omega
      obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
      have h0 : testBit Q 0 = false := by
        rw [testBit_zero]; simp; omega
      have hj1 : j ≠ 0 := by rintro rfl; simp [h0] at hj
      have hsame : testBit (Q+1) j = testBit Q j := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have h1 : (Q+1) / 2^1 = Q / 2^1 := by omega
        rw [← testBit_div_two_pow, h1, testBit_div_two_pow]
      refine ⟨true, j, ?_, ?_⟩
      · simp [h0, hj]
      · have : testBit (Q+1) 0 = true := by rw [testBit_zero]; simp; omega
        simp [this, hsame, hj]
    · refine ⟨false, 0, ?_, ?_⟩
      · rw [testBit_zero]; simp; omega
      · rw [testBit_zero]; simp; omega
  let F : ℕ → Bool := fun x => testBit x s ^^ (testBit x (s+1) ^^ (e && testBit x (s+1+j)))
  have h0 : F 0 = false := by simp [F]
  have hadd : ∀ a b, F (a ^^^ b) = (F a ^^ F b) := by
    intro a b
    simp only [F, testBit_xor]
    cases testBit a s <;> cases testBit b s <;> cases testBit a (s+1) <;>
      cases testBit b (s+1) <;> cases e <;> cases testBit a (s+1+j) <;>
      cases testBit b (s+1+j) <;> rfl
  have hform : ∀ a b, b < 2^(s+1) →
      F (2^(s+1)*a + b) = (testBit b s ^^ (testBit a 0 ^^ (e && testBit a j))) := by
    intro a b hb
    simp only [F, bit_low hb]
    have := bit_high (a := a) hb 0
    simp only [Nat.add_zero] at this
    rw [this, bit_high hb j]
  have hP : 2^(s+1) = 2*2^s := by rw [pow_succ]; ring
  have hM : 2^(s+1)*(Q+1) = 2^(s+1)*Q + 2^(s+1) := by ring
  have hpos : 0 < 2^s := Nat.two_pow_pos s
  have hvanish : ∀ x ∈ T, F x = false := by
    intro x hx
    have hx' := Finset.mem_Icc.1 (hT hx)
    by_cases hlt : x < 2^(s+1)*(Q+1)
    · have hb : x - 2^(s+1)*Q < 2^(s+1) := by omega
      have hxe : x = 2^(s+1)*Q + (x - 2^(s+1)*Q) := by omega
      rw [hxe, hform _ _ hb, testBit_s_of_ge (by omega) hb, hψQ]; rfl
    · have hb' : x - 2^(s+1)*(Q+1) < 2^s := by omega
      have hb : x - 2^(s+1)*(Q+1) < 2^(s+1) := by omega
      have hxe : x = 2^(s+1)*(Q+1) + (x - 2^(s+1)*(Q+1)) := by omega
      rw [hxe, hform _ _ hb, testBit_lt_two_pow hb', hψQ1]; rfl
  intro heq
  have h1 := functional_xorSum F h0 hadd T hvanish
  have hb : 2^s - 1 < 2^(s+1) := by omega
  rw [heq, hform _ _ hb, testBit_lt_two_pow (by omega : 2^s - 1 < 2^s), hψQ] at h1
  exact absurd h1 (by decide)

/-- Minimality, case B: for `n = 2^(t+1) - 1`, no subset of `{n+1, ..., n+2^t}` XORs to `n`. -/
theorem minimal_B (t : ℕ) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc (2^(t+1)) (2^(t+1) + (2^t - 1))) :
    xorSum T ≠ 2^(t+1) - 1 := by
  let F : ℕ → Bool := fun x => testBit x t
  have hvanish : ∀ x ∈ T, F x = false := by
    intro x hx
    have hx' := Finset.mem_Icc.1 (hT hx)
    have hpos : 0 < 2^t := Nat.two_pow_pos t
    have hb' : x - 2^(t+1) < 2^t := by omega
    have hb : x - 2^(t+1) < 2^(t+1) := by have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.lt_succ_self t); omega
    have hxe : x = 2^(t+1)*1 + (x - 2^(t+1)) := by omega
    simp only [F]; rw [hxe, bit_low hb, testBit_lt_two_pow hb']
  intro heq
  have h1 := functional_xorSum F (by simp [F]) (fun a b => by simp [F]) T hvanish
  simp only [F, heq, testBit_two_pow_sub_one] at h1
  simp at h1

end A359509

#print axioms A359509.card_fiber
#print axioms A359509.witness_A
#print axioms A359509.witness_B
#print axioms A359509.minimal_A
#print axioms A359509.minimal_B
