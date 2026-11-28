import Mathlib

/-!
# A126235: minimum codeword length of a Huffman code for weights 1, ..., n

OEIS A126235 (offset 2): `a(n)` is the minimum length of a codeword in a Huffman encoding of
`n` symbols, where the `k`-th symbol has frequency `k`.
Conjecture (OEIS formula section): `a(n) = floor(log_2(2(n+1)/3))`.

The statement (definitions `CodeTree`, `HuffmanStep`, `initialForest`, `IsHuffmanTree` and the
theorem `main`) is copied verbatim from the Open Math Agents statement file
`statements/oeis-a126235.lean` (PR #2311). Ties are broken arbitrarily: `HuffmanStep` may
merge any two trees whose weights are at most every other weight, and the theorem says that a
Huffman tree exists and that EVERY Huffman tree has the stated minimum codeword length.

The generic Huffman lemmas `multiset_exists_min_weight`, `exists_huffman_of_pos`,
`huffman_singleton_eq`, `huffman_unique_pair`, `huffman_pick_from_O`, `huffman_pick_one_O`
are taken (the last two slightly generalised) from the OMA proof of the sibling sequence A126236.

## Proof outline (no Huffman optimality is used)

* **Phase 1** (`phase1_step`, `phase1_reach`): for `s ≤ n / 3` the state after `s` merges is
  forced: the leaves `lo s, ..., n` plus nodes whose weights are `3i` for `s/2 < i ≤ s`
  (`PState`).
* At `s = n / 3` the forest has `m = n - n/3 = (2n+2)/3` trees, its strict maximum (up to one
  tie when `3 ∣ n`) is the leaf `n`, and any two trees weigh more than `n` (`final_balinv`).
* **Phase 2** (`round_step`, `phase2_eval`): from such a "balanced" forest, Huffman's algorithm
  proceeds in rounds; each round halves the number of trees, and the tree containing the
  heaviest item has minimum codeword length exactly one more than before, while every other tree
  has minimum codeword length at least that. Hence the final minimum codeword length is
  `Nat.log 2 m`.
-/

namespace A126235

/-- A binary code tree whose leaves carry symbols (here: natural numbers). -/
inductive CodeTree
  | leaf (s : ℕ)
  | node (l r : CodeTree)

namespace CodeTree

/-- Total frequency of a tree, where symbol k has frequency k. -/
def weight : CodeTree → ℕ
  | leaf s => s
  | node l r => weight l + weight r

/-- Length of the longest codeword: the largest depth of a leaf. -/
def maxCodewordLength : CodeTree → ℕ
  | leaf _ => 0
  | node l r => max (maxCodewordLength l) (maxCodewordLength r) + 1

/-- Length of the shortest codeword: the smallest depth of a leaf. -/
def minCodewordLength : CodeTree → ℕ
  | leaf _ => 0
  | node l r => min (minCodewordLength l) (minCodewordLength r) + 1

end CodeTree

open CodeTree

/-- One step of Huffman's algorithm on a forest: two trees `a` and `b`, each of weight at most
the weight of every other tree in the forest (i.e. two trees of smallest weight, with any
tie-breaking), are replaced by the tree `node a b`. -/
inductive HuffmanStep : Multiset CodeTree → Multiset CodeTree → Prop
  | merge (F : Multiset CodeTree) (a b : CodeTree)
      (ha : ∀ t ∈ F, a.weight ≤ t.weight) (hb : ∀ t ∈ F, b.weight ≤ t.weight) :
      HuffmanStep (a ::ₘ b ::ₘ F) ({node a b} + F)

/-- The initial forest: one leaf for each symbol 1, ..., n (symbol k has frequency k). -/
def initialForest (n : ℕ) : Multiset CodeTree :=
  (Finset.Icc 1 n).val.map leaf

/-- `T` is the tree produced by some run of Huffman's algorithm on the symbols 1, ..., n. -/
def IsHuffmanTree (n : ℕ) (T : CodeTree) : Prop :=
  Relation.ReflTransGen HuffmanStep (initialForest n) {T}

open Classical

/-! ## Generic Huffman lemmas (from the OMA A126236 proof) -/

private lemma multiset_exists_min_weight (F : Multiset CodeTree) (hF : F ≠ 0) :
    ∃ a ∈ F, ∀ t ∈ F, a.weight ≤ t.weight := by
  classical
  have hne : F.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact hF
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image F.toFinset CodeTree.weight hne
  exact ⟨a, Multiset.mem_toFinset.mp ha, fun t ht => hmin t (Multiset.mem_toFinset.mpr ht)⟩

private lemma exists_huffman_of_pos :
    ∀ (m : ℕ) (F : Multiset CodeTree), F.card = m → 1 ≤ m →
      ∃ T : CodeTree, Relation.ReflTransGen HuffmanStep F {T} := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F hcard hm
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨T, rfl⟩ := Multiset.card_eq_one.mp hcard
      exact ⟨T, Relation.ReflTransGen.refl⟩
    · have hm2 : 2 ≤ m := by omega
      have hF0 : F ≠ 0 := by
        intro h
        rw [h, Multiset.card_zero] at hcard
        omega
      obtain ⟨a, haF, ha_min⟩ := multiset_exists_min_weight F hF0
      set F₁ := F.erase a
      have hF₁_card : F₁.card = m - 1 := by
        rw [Multiset.card_erase_of_mem haF, hcard, Nat.pred_eq_sub_one]
      have hF₁0 : F₁ ≠ 0 := by
        intro h
        rw [h, Multiset.card_zero] at hF₁_card
        omega
      obtain ⟨b, hbF₁, hb_min⟩ := multiset_exists_min_weight F₁ hF₁0
      set F₂ := F₁.erase b
      have hF₂_eq : F = a ::ₘ b ::ₘ F₂ := by
        rw [Multiset.cons_erase hbF₁, Multiset.cons_erase haF]
      have ha_le : ∀ t ∈ F₂, a.weight ≤ t.weight := fun t ht =>
        ha_min t (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ht))
      have hb_le : ∀ t ∈ F₂, b.weight ≤ t.weight := fun t ht =>
        hb_min t (Multiset.mem_of_mem_erase ht)
      have hstep : HuffmanStep F ({node a b} + F₂) := by
        rw [hF₂_eq]
        exact HuffmanStep.merge F₂ a b ha_le hb_le
      have hcard' : ({node a b} + F₂).card = m - 1 := by
        rw [Multiset.card_add, Multiset.card_singleton, Multiset.card_erase_of_mem hbF₁, hF₁_card,
            Nat.pred_eq_sub_one]
        omega
      obtain ⟨T, hT⟩ := ih (m - 1) (by omega) ({node a b} + F₂) hcard' (by omega)
      exact ⟨T, Relation.ReflTransGen.head hstep hT⟩

private lemma huffman_singleton_eq {t T : CodeTree}
    (h : Relation.ReflTransGen HuffmanStep {t} {T}) : t = T := by
  rcases Relation.ReflTransGen.cases_head h with heq | hstep
  · exact Multiset.singleton_inj.mp heq
  · rcases hstep with ⟨F', hst, _⟩
    generalize hsrc : ({t} : Multiset CodeTree) = src at hst
    cases hst with
    | merge G a b _ _ =>
      have hc := congrArg Multiset.card hsrc
      simp only [Multiset.card_singleton, Multiset.card_cons] at hc
      omega

private lemma huffman_unique_pair {x y : CodeTree} {R F' : Multiset CodeTree}
    (hx : ∀ t ∈ R, x.weight < t.weight)
    (hy : ∀ t ∈ R, y.weight < t.weight)
    (hstep : HuffmanStep (x ::ₘ y ::ₘ R) F') :
    F' = {node x y} + R ∨ F' = {node y x} + R := by
  generalize heq : x ::ₘ y ::ₘ R = src at hstep
  cases hstep with
  | merge G a b ha hb =>
    have ha_mem : a ∈ x ::ₘ y ::ₘ R := by
      rw [heq]; exact Multiset.mem_cons_self a (b ::ₘ G)
    have hb_mem : b ∈ x ::ₘ y ::ₘ R := by
      rw [heq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self b G)
    have hxy_mem : x ∈ a ::ₘ b ::ₘ G ∧ y ∈ a ::ₘ b ::ₘ G := by
      rw [← heq]
      exact ⟨Multiset.mem_cons_self x (y ::ₘ R),
             Multiset.mem_cons_of_mem (Multiset.mem_cons_self y R)⟩
    rcases Multiset.mem_cons.mp ha_mem with hax | ha'
    · subst hax
      have hG : b ::ₘ G = y ::ₘ R := by
        have h1 := congrArg (Multiset.erase · a) heq
        simpa [Multiset.erase_cons_head] using h1.symm
      have hb_mem2 : b ∈ y ::ₘ R := by rw [← hG]; exact Multiset.mem_cons_self b G
      rcases Multiset.mem_cons.mp hb_mem2 with hby | hbR
      · subst hby
        left
        have hGR : G = R := by
          have h1 := congrArg (Multiset.erase · b) hG
          simpa [Multiset.erase_cons_head] using h1
        rw [hGR]
      · exfalso
        have hyG : y ∈ G := by
          have := Multiset.mem_cons.mp (by rw [hG]; exact Multiset.mem_cons_self y R)
          rcases this with hyb | hyG
          · rw [← hyb] at hbR
            exact absurd (hy y hbR) (lt_irrefl _)
          · exact hyG
        exact absurd (hb y hyG) (not_le_of_gt (hy b hbR))
    · rcases Multiset.mem_cons.mp ha' with hay | haR
      · subst hay
        have hG : b ::ₘ G = x ::ₘ R := by
          have h1 : (a ::ₘ b ::ₘ G).erase a = (a ::ₘ x ::ₘ R).erase a := by
            rw [← heq, Multiset.cons_swap x a R]
          simpa [Multiset.erase_cons_head] using h1
        have hb_mem2 : b ∈ x ::ₘ R := by rw [← hG]; exact Multiset.mem_cons_self b G
        rcases Multiset.mem_cons.mp hb_mem2 with hbx | hbR
        · subst hbx
          right
          have hGR : G = R := by
            have h1 := congrArg (Multiset.erase · b) hG
            simpa [Multiset.erase_cons_head] using h1
          rw [hGR]
        · exfalso
          have hxG : x ∈ G := by
            have := Multiset.mem_cons.mp (by rw [hG]; exact Multiset.mem_cons_self x R)
            rcases this with hxb | hxG
            · rw [← hxb] at hbR
              exact absurd (hx x hbR) (lt_irrefl _)
            · exact hxG
          exact absurd (hb x hxG) (not_le_of_gt (hx b hbR))
      · exfalso
        rcases Multiset.mem_cons.mp hxy_mem.1 with hxa | hx'
        · exact absurd (hx a haR) (by rw [hxa]; exact lt_irrefl _)
        · rcases Multiset.mem_cons.mp hx' with hxb | hxG
          · rcases Multiset.mem_cons.mp hxy_mem.2 with hya | hy'
            · exact absurd (hy a haR) (by rw [hya]; exact lt_irrefl _)
            · rcases Multiset.mem_cons.mp hy' with hyb | hyG
              · have hba : b ≠ a := by
                  intro h; have := hx a haR; rw [hxb, h] at this; exact lt_irrefl _ this
                have hb_eq1 : Multiset.count b (x ::ₘ y ::ₘ R) = 2 + Multiset.count b R := by
                  simp [Multiset.count_cons, hxb, hyb]; omega
                have hb_eq2 : Multiset.count b (a ::ₘ b ::ₘ G) = 1 + Multiset.count b G := by
                  simp [Multiset.count_cons, hba]; omega
                have hc := congrArg (Multiset.count b) heq
                have hbG : b ∈ G := Multiset.count_pos.mp (by omega)
                have h1 := ha b hbG
                have h2 := hx a haR
                rw [hxb] at h2
                omega
              · exact absurd (ha y hyG) (not_le_of_gt (hy a haR))
          · exact absurd (ha x hxG) (not_le_of_gt (hx a haR))

private lemma huffman_pick_from_O {O N F' : Multiset CodeTree}
    (hON : ∀ s ∈ O, ∀ t ∈ N, s.weight < t.weight)
    (hO_card : 2 ≤ O.card)
    (hstep : HuffmanStep (O + N) F') :
    ∃ a b R, O = a ::ₘ b ::ₘ R ∧ F' = {node a b} + (R + N) ∧
      (∀ t ∈ R, a.weight ≤ t.weight ∧ b.weight ≤ t.weight) ∧
      (∀ t ∈ N, a.weight ≤ t.weight ∧ b.weight ≤ t.weight) := by
  generalize heq : O + N = src at hstep
  cases hstep with
  | merge G a b ha hb =>
    have ha_O : a ∈ O := by
      by_contra haO
      have haN : a ∈ N := by
        have ha_mem : a ∈ O + N := by rw [heq]; exact Multiset.mem_cons_self a (b ::ₘ G)
        exact (Multiset.mem_add.mp ha_mem).resolve_left haO
      have hO_le : O ≤ b ::ₘ G := by
        rw [Multiset.le_iff_count]
        intro x
        have hc := congrArg (Multiset.count x) heq
        rw [Multiset.count_add, Multiset.count_cons, Multiset.count_cons] at hc
        by_cases hxa : x = a
        · subst hxa
          simp [Multiset.count_eq_zero.mpr haO]
        · simp only [if_neg hxa, add_zero] at hc
          rw [Multiset.count_cons]
          omega
      have hex : ∃ x ∈ O.erase b, True := by
        have hpos : 0 < (O.erase b).card := by
          by_cases hbO : b ∈ O
          · rw [Multiset.card_erase_of_mem hbO, Nat.pred_eq_sub_one]; omega
          · rw [Multiset.erase_of_notMem hbO]; omega
        obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        exact ⟨x, hx, trivial⟩
      obtain ⟨x, hx, _⟩ := hex
      have hxG : x ∈ G := by
        have hle : O.erase b ≤ G := by
          rw [Multiset.le_iff_count]
          intro y
          have h1 := (Multiset.le_iff_count.mp hO_le) y
          by_cases hyb : y = b
          · subst hyb; simp [Multiset.count_erase_self, Multiset.count_cons] at h1 ⊢; omega
          · simp [Multiset.count_erase_of_ne hyb, Multiset.count_cons, hyb] at h1 ⊢; omega
        exact Multiset.mem_of_le hle hx
      have hxO : x ∈ O := Multiset.mem_of_mem_erase hx
      exact absurd (ha x hxG) (not_le_of_gt (hON x hxO a haN))
    have hO1 : O = a ::ₘ O.erase a := (Multiset.cons_erase ha_O).symm
    have heq1 : b ::ₘ G = O.erase a + N := by
      have h1 : (a ::ₘ b ::ₘ G).erase a = (a ::ₘ (O.erase a + N)).erase a := by
        rw [← heq, ← Multiset.cons_add, ← hO1]
      simpa [Multiset.erase_cons_head] using h1
    have hb_O1 : b ∈ O.erase a := by
      by_contra hbO1
      have hbN : b ∈ N := by
        have hb_mem : b ∈ O.erase a + N := by rw [← heq1]; exact Multiset.mem_cons_self b G
        exact (Multiset.mem_add.mp hb_mem).resolve_left hbO1
      have hpos : 0 < (O.erase a).card := by
        rw [Multiset.card_erase_of_mem ha_O, Nat.pred_eq_sub_one]; omega
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      have hxO : x ∈ O := Multiset.mem_of_mem_erase hx
      have hxG : x ∈ G := by
        have hle : O.erase a ≤ G := by
          rw [Multiset.le_iff_count]
          intro y
          have hc := congrArg (Multiset.count y) heq1
          simp only [Multiset.count_add, Multiset.count_cons] at hc
          by_cases hyb : y = b
          · subst hyb; simp [Multiset.count_eq_zero.mpr hbO1]
          · simp only [if_neg hyb, add_zero] at hc; omega
        exact Multiset.mem_of_le hle hx
      exact absurd (hb x hxG) (not_le_of_gt (hON x hxO b hbN))
    set R := (O.erase a).erase b
    have hO2 : O = a ::ₘ b ::ₘ R := by rw [hO1, Multiset.cons_erase hb_O1]
    have hG : G = R + N := by
      have h1 : (b ::ₘ G).erase b = (b ::ₘ (R + N)).erase b := by
        rw [heq1, ← Multiset.cons_erase hb_O1, Multiset.cons_add]
      simpa [Multiset.erase_cons_head] using h1
    refine ⟨a, b, R, hO2, by rw [hG], ?_, ?_⟩
    · intro t ht
      rw [hG] at ha hb
      exact ⟨ha t (Multiset.mem_add.mpr (Or.inl ht)), hb t (Multiset.mem_add.mpr (Or.inl ht))⟩
    · intro t ht
      rw [hG] at ha hb
      exact ⟨ha t (Multiset.mem_add.mpr (Or.inr ht)), hb t (Multiset.mem_add.mpr (Or.inr ht))⟩

private lemma huffman_pick_one_O {t_max : CodeTree} {N F' : Multiset CodeTree}
    (hN : ∀ s ∈ N, t_max.weight < s.weight)
    (hN_pos : 1 ≤ N.card)
    (hstep : HuffmanStep ({t_max} + N) F') :
    ∃ b ∈ N, (F' = {node t_max b} + N.erase b ∨ F' = {node b t_max} + N.erase b) ∧
      (∀ s ∈ N.erase b, b.weight ≤ s.weight) := by
  generalize heq : ({t_max} + N : Multiset CodeTree) = src at hstep
  cases hstep with
  | merge G a b ha hb =>
    have ha_or_b : a = t_max ∨ b = t_max := by
      by_contra hno
      push_neg at hno
      have ht_mem : t_max ∈ a ::ₘ b ::ₘ G := by
        rw [← heq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self t_max))
      have htG : t_max ∈ G := by
        rcases Multiset.mem_cons.mp ht_mem with h1 | ht'
        · exact absurd h1.symm hno.1
        · rcases Multiset.mem_cons.mp ht' with h2 | htG
          · exact absurd h2.symm hno.2
          · exact htG
      have ha_mem : a ∈ {t_max} + N := by rw [heq]; exact Multiset.mem_cons_self a (b ::ₘ G)
      have haN : a ∈ N := by
        rcases Multiset.mem_add.mp ha_mem with h1 | h2
        · exact absurd (Multiset.mem_singleton.mp h1) hno.1
        · exact h2
      exact absurd (ha t_max htG) (not_le_of_gt (hN a haN))
    rcases ha_or_b with rfl | rfl
    · have hG_eq : b ::ₘ G = N := by
        have h1 : (a ::ₘ b ::ₘ G).erase a = ({a} + N).erase a := by rw [heq]
        simpa [Multiset.singleton_add, Multiset.erase_cons_head] using h1
      have hbN : b ∈ N := by rw [← hG_eq]; exact Multiset.mem_cons_self b G
      have hG : G = N.erase b := by rw [← hG_eq, Multiset.erase_cons_head]
      refine ⟨b, hbN, Or.inl (by rw [hG]), fun s hs => hb s (by rw [hG]; exact hs)⟩
    · have hG_eq : a ::ₘ G = N := by
        have h1 : (b ::ₘ a ::ₘ G).erase b = ({b} + N).erase b := by
          rw [Multiset.cons_swap, heq]
        simpa [Multiset.singleton_add, Multiset.erase_cons_head] using h1
      have haN : a ∈ N := by rw [← hG_eq]; exact Multiset.mem_cons_self a G
      have hG : G = N.erase a := by rw [← hG_eq, Multiset.erase_cons_head]
      refine ⟨a, haN, Or.inr (by rw [hG]), fun s hs => ha s (by rw [hG]; exact hs)⟩

/-! ## Phase 2: balanced rounds -/

local notation "Reach" => Relation.ReflTransGen HuffmanStep

lemma mcl_node (a b : CodeTree) :
    (node a b).minCodewordLength = min a.minCodewordLength b.minCodewordLength + 1 := rfl

lemma weight_node (a b : CodeTree) : (node a b).weight = a.weight + b.weight := rfl

/-- A forest at the start of a round: `u` is a heaviest tree with minimum codeword length `L`
(at most one other tree is as heavy as `u`, and only when the number of trees is even), every
tree has minimum codeword length `≥ L`, and any two trees together outweigh `u`. -/
def BalInv (L : ℕ) (F : Multiset CodeTree) : Prop :=
  1 ≤ F.card ∧ ∃ u ∈ F, u.minCodewordLength = L ∧ (∀ o ∈ F, o.weight ≤ u.weight) ∧
    (F.filter (fun o => u.weight ≤ o.weight)).card ≤ 2 ∧
    (2 ≤ (F.filter (fun o => u.weight ≤ o.weight)).card → Even F.card) ∧
    (∀ a ∈ F, ∀ b ∈ F.erase a, u.weight < a.weight + b.weight) ∧
    (∀ o ∈ F, L ≤ o.minCodewordLength)

/-- The state in the middle of a round: `O` are the trees of the round start not merged yet,
`N` the trees created during this round. -/
def RoundInv (L : ℕ) (u : CodeTree) (O N : Multiset CodeTree) : Prop :=
  u ∈ O ∧ u.minCodewordLength = L ∧ (∀ o ∈ O, o.weight ≤ u.weight) ∧
    (O.filter (fun o => u.weight ≤ o.weight)).card ≤ 2 ∧
    (2 ≤ (O.filter (fun o => u.weight ≤ o.weight)).card → Even O.card) ∧
    (∀ a ∈ O, ∀ b ∈ O.erase a, u.weight < a.weight + b.weight) ∧
    (∀ o ∈ O, L ≤ o.minCodewordLength) ∧
    (∀ y ∈ N, L + 1 ≤ y.minCodewordLength) ∧
    (∀ y ∈ N, u.weight < y.weight ∧ y.weight < 2 * u.weight) ∧
    (∀ y ∈ N, ∀ o ∈ O.erase u, y.weight < u.weight + o.weight)

lemma balinv_of_top (L : ℕ) (z : CodeTree) (N : Multiset CodeTree)
    (hz : z.minCodewordLength = L + 1) (hN_mcl : ∀ y ∈ N, L + 1 ≤ y.minCodewordLength)
    (hlt : ∀ y ∈ N, y.weight < z.weight) (hpos : ∀ y ∈ N, 0 < y.weight)
    (hzpos : 0 < z.weight)
    (hpair : ∀ x ∈ N, ∀ y ∈ N, z.weight < x.weight + y.weight) :
    BalInv (L + 1) ({z} + N) := by
  have hfilt : ({z} + N).filter (fun o => z.weight ≤ o.weight) = {z} := by
    rw [Multiset.filter_add, Multiset.filter_singleton, if_pos le_rfl,
      Multiset.filter_eq_nil.mpr (fun y hy => not_le_of_gt (hlt y hy)), add_zero]
  refine ⟨by simp, z, by simp, hz, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    rcases Multiset.mem_add.mp ho with h | h
    · rw [Multiset.mem_singleton.mp h]
    · exact (hlt o h).le
  · rw [hfilt]; simp
  · rw [hfilt]; simp
  · intro a ha b hb
    have hb' := Multiset.mem_of_mem_erase hb
    rcases Multiset.mem_add.mp ha with h | h
    · rw [Multiset.mem_singleton.mp h]
      rcases Multiset.mem_add.mp hb' with h' | h'
      · rw [Multiset.mem_singleton.mp h']; omega
      · have := hpos b h'; omega
    · rcases Multiset.mem_add.mp hb' with h' | h'
      · rw [Multiset.mem_singleton.mp h']; have := hpos a h; omega
      · exact hpair a h b h'
  · intro o ho
    rcases Multiset.mem_add.mp ho with h | h
    · rw [Multiset.mem_singleton.mp h, hz]
    · exact hN_mcl o h

lemma first_step {F : Multiset CodeTree} {T : CodeTree} (hcard : 2 ≤ F.card)
    (h : Reach F {T}) : ∃ F₁, HuffmanStep F F₁ ∧ Reach F₁ {T} := by
  rcases Relation.ReflTransGen.cases_head h with heq | h
  · exfalso
    have hc := congrArg Multiset.card heq
    rw [Multiset.card_singleton] at hc
    omega
  · exact h

lemma round_step (L : ℕ) (T : CodeTree) :
    ∀ (k : ℕ) (u : CodeTree) (O N : Multiset CodeTree),
      O.card = k → 1 ≤ k → 2 ≤ O.card + N.card →
      RoundInv L u O N →
      Reach (O + N) {T} →
      ∃ F' : Multiset CodeTree,
        F'.card = O.card / 2 + N.card ∧ BalInv (L + 1) F' ∧ Reach F' {T} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u O N hk hk1 hcard hinv hreach
    obtain ⟨huO, hu_mcl, hO_le, hfilt2, hfiltE, hpairO, hO_mcl, hN_mcl, hN_w, hN_lt⟩ := hinv
    obtain ⟨F₁, hstep, hreach1⟩ := first_step (by rw [Multiset.card_add]; omega) hreach
    have hON : ∀ s ∈ O, ∀ t ∈ N, s.weight < t.weight := fun s hs t ht =>
      lt_of_le_of_lt (hO_le s hs) (hN_w t ht).1
    by_cases hk1' : k = 1
    · subst hk1'
      have hO_eq : O = {u} := by
        obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hk
        rw [hx] at huO
        rw [hx, Multiset.mem_singleton.mp huO]
      subst hO_eq
      have hN_pos : 1 ≤ N.card := by simp only [Multiset.card_singleton] at hcard; omega
      obtain ⟨b, hbN, hF₁_or, hb_min⟩ :=
        huffman_pick_one_O (fun s hs => (hN_w s hs).1) hN_pos hstep
      have hbw := hN_w b hbN
      have hbm := hN_mcl b hbN
      have key : ∀ z : CodeTree, z.weight = u.weight + b.weight →
          z.minCodewordLength = L + 1 → BalInv (L + 1) ({z} + N.erase b) := by
        intro z hzw hzm
        apply balinv_of_top L z _ hzm
        · exact fun y hy => hN_mcl y (Multiset.mem_of_mem_erase hy)
        · intro y hy; have := hN_w y (Multiset.mem_of_mem_erase hy); omega
        · intro y hy; have := hN_w y (Multiset.mem_of_mem_erase hy); omega
        · omega
        · intro x hx y hy
          have := hb_min x hx
          have := hN_w y (Multiset.mem_of_mem_erase hy)
          omega
      have hcardF : ({u} : Multiset CodeTree).card / 2 + N.card = 1 + (N.erase b).card := by
        rw [Multiset.card_erase_of_mem hbN]; simp; omega
      rcases hF₁_or with rfl | rfl
      · refine ⟨_, by rw [Multiset.card_add, Multiset.card_singleton, hcardF], key _ rfl ?_,
          hreach1⟩
        rw [mcl_node, hu_mcl]; omega
      · refine ⟨_, by rw [Multiset.card_add, Multiset.card_singleton, hcardF], key _
          (by rw [weight_node]; omega) ?_, hreach1⟩
        rw [mcl_node, hu_mcl]; omega
    · have hk2 : 2 ≤ O.card := by omega
      obtain ⟨a, b, R, hO_eq, hF₁, hR_le, hN_le⟩ := huffman_pick_from_O hON hk2 hstep
      have haO : a ∈ O := by rw [hO_eq]; exact Multiset.mem_cons_self _ _
      have hbO : b ∈ O := by
        rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      have hb_erase : b ∈ O.erase a := by
        rw [hO_eq, Multiset.erase_cons_head]; exact Multiset.mem_cons_self _ _
      have hab := hpairO a haO b hb_erase
      have hRcard : R.card + 2 = k := by rw [← hk, hO_eq]; simp
      by_cases hk2' : k = 2
      · -- the last two old trees are merged together
        subst hk2'
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hR0
        have hu_ab : u = a ∨ u = b := by
          rw [hO_eq] at huO; simpa using huO
        have hpartner : ∃ p ∈ O.erase u, a.weight + b.weight = u.weight + p.weight := by
          rcases hu_ab with rfl | rfl
          · refine ⟨b, hb_erase, rfl⟩
          · refine ⟨a, ?_, by omega⟩
            rw [hO_eq, Multiset.cons_swap, Multiset.erase_cons_head]
            exact Multiset.mem_cons_self _ _
        obtain ⟨p, hp, hpw⟩ := hpartner
        have hpO := Multiset.mem_of_mem_erase hp
        have hz_mcl : (node a b).minCodewordLength = L + 1 := by
          rw [mcl_node]
          have := hO_mcl a haO; have := hO_mcl b hbO
          rcases hu_ab with rfl | rfl <;> omega
        refine ⟨{node a b} + N, by rw [Multiset.card_add, hk]; simp, ?_, ?_⟩
        · apply balinv_of_top L _ N hz_mcl hN_mcl
          · intro y hy; rw [weight_node, hpw]; exact hN_lt y hy p hp
          · intro y hy; have := (hN_w y hy).1; omega
          · rw [weight_node]; omega
          · intro x hx y hy
            have := (hN_w x hx).1; have := (hN_w y hy).1; have := hO_le p hpO
            rw [weight_node, hpw]; omega
        · simpa [hF₁] using hreach1
      · have hk3 : 3 ≤ k := by omega
        -- neither `a` nor `b` is as heavy as `u`
        have hfle : ∀ c : CodeTree, (c = a ∨ c = b) → (∀ t ∈ R, c.weight ≤ t.weight) →
            c.weight < u.weight := by
          intro c hc hcR
          by_contra hcon
          push_neg at hcon
          have hle : c ::ₘ R ≤ O.filter (fun o => u.weight ≤ o.weight) := by
            rw [Multiset.le_filter]
            constructor
            · rw [hO_eq]
              rcases hc with rfl | rfl
              · exact Multiset.cons_le_cons _ (Multiset.le_cons_self _ _)
              · rw [Multiset.cons_swap]
                exact Multiset.cons_le_cons _ (Multiset.le_cons_self _ _)
            · intro x hx
              rcases Multiset.mem_cons.mp hx with rfl | hx
              · exact hcon
              · exact le_trans hcon (hcR x hx)
          have hc1 := Multiset.card_le_card hle
          rw [Multiset.card_cons] at hc1
          have hEv := hfiltE (by omega)
          have : O.card = 3 := by omega
          rw [this] at hEv
          exact absurd hEv (by decide)
        have ha_lt := hfle a (Or.inl rfl) (fun t ht => (hR_le t ht).1)
        have hb_lt := hfle b (Or.inr rfl) (fun t ht => (hR_le t ht).2)
        have huR : u ∈ R := by
          rw [hO_eq] at huO
          rcases Multiset.mem_cons.mp huO with h | h
          · rw [h] at ha_lt; omega
          rcases Multiset.mem_cons.mp h with h | h
          · rw [h] at hb_lt; omega
          exact h
        have hRO : R ≤ O := by
          rw [hO_eq]; exact le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _)
        have hfiltR : O.filter (fun o => u.weight ≤ o.weight) =
            R.filter (fun o => u.weight ≤ o.weight) := by
          rw [hO_eq, Multiset.filter_cons_of_neg _ (by omega),
            Multiset.filter_cons_of_neg _ (by omega)]
        have hinv' : RoundInv L u R ({node a b} + N) := by
          refine ⟨huR, hu_mcl, fun o ho => hO_le o (Multiset.mem_of_le hRO ho), ?_, ?_, ?_,
            fun o ho => hO_mcl o (Multiset.mem_of_le hRO ho), ?_, ?_, ?_⟩
          · rw [← hfiltR]; exact hfilt2
          · intro h
            rw [← hfiltR] at h
            have := hfiltE h
            rw [hk, ← hRcard] at this
            exact (Nat.even_add.mp this).mpr (by decide)
          · intro x hx y hy
            exact hpairO x (Multiset.mem_of_le hRO hx) y
              (Multiset.mem_of_le (Multiset.erase_le_erase x hRO) hy)
          · intro y hy
            rcases Multiset.mem_add.mp hy with h | h
            · rw [Multiset.mem_singleton.mp h, mcl_node]
              have := hO_mcl a haO; have := hO_mcl b hbO; omega
            · exact hN_mcl y h
          · intro y hy
            rcases Multiset.mem_add.mp hy with h | h
            · rw [Multiset.mem_singleton.mp h, weight_node]; omega
            · exact hN_w y h
          · intro y hy o ho
            rcases Multiset.mem_add.mp hy with h | h
            · rw [Multiset.mem_singleton.mp h, weight_node]
              have := (hR_le o (Multiset.mem_of_mem_erase ho)).1
              omega
            · exact hN_lt y h o (Multiset.mem_of_le (Multiset.erase_le_erase u hRO) ho)
        have hreach' : Reach (R + ({node a b} + N)) {T} := by
          have : R + ({node a b} + N) = F₁ := by
            rw [hF₁]; simp only [Multiset.singleton_add, Multiset.add_cons]
          rw [this]; exact hreach1
        obtain ⟨F', hF'c, hF'i, hF'r⟩ :=
          ih (k - 2) (by omega) u R ({node a b} + N) (by omega) (by
            have := Multiset.card_pos_iff_exists_mem.mpr ⟨u, huR⟩; omega)
            (by
              have := Multiset.card_pos_iff_exists_mem.mpr ⟨u, huR⟩
              rw [Multiset.card_add]; simp; omega) hinv' hreach'
        refine ⟨F', ?_, hF'i, hF'r⟩
        rw [hF'c, Multiset.card_add, Multiset.card_singleton, hk]
        omega

lemma phase2_eval (T : CodeTree) :
    ∀ (m L : ℕ) (F : Multiset CodeTree),
      F.card = m → BalInv L F → Reach F {T} →
      T.minCodewordLength = L + Nat.log 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L F hm hinv hreach
    obtain ⟨hm1, u, huF, hu_mcl, hle, hf2, hfE, hpair, hmcl⟩ := hinv
    by_cases hm_eq : m = 1
    · subst hm_eq
      obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hm
      rw [Multiset.mem_singleton.mp huF] at hu_mcl
      rw [← huffman_singleton_eq hreach, hu_mcl]
      simp
    · have hm2 : 2 ≤ m := by omega
      have hR : RoundInv L u F 0 :=
        ⟨huF, hu_mcl, hle, hf2, hfE, hpair, hmcl, by simp, by simp, by simp⟩
      obtain ⟨F', hF'c, hF'i, hF'r⟩ :=
        round_step L T m u F 0 hm (by omega) (by simp; omega) hR (by simpa using hreach)
      rw [Multiset.card_zero, add_zero, hm] at hF'c
      have hres := ih (m / 2) (Nat.div_lt_self (by omega) (by norm_num)) (L + 1) F' hF'c hF'i hF'r
      have hlog : Nat.log 2 m = Nat.log 2 (m / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) hm2
      rw [hres, hlog]
      omega

/-! ## Phase 1: the forced opening -/

/-- Smallest leaf still present after `s` merges. -/
def lo (s : ℕ) : ℕ := 3 * (s / 2) + 1 + 2 * (s % 2)

/-- The leaves `a, ..., b`. -/
def leaves (a b : ℕ) : Multiset CodeTree := (Finset.Icc a b).val.map leaf

/-- The weights of the internal nodes after `s` merges: `3i` for `s/2 < i ≤ s`. -/
def Mw (s : ℕ) : Multiset ℕ := (Finset.Ioc (s / 2) s).val.map (fun i => 3 * i)

/-- The forest after `s` forced merges. -/
def PState (n s : ℕ) (F : Multiset CodeTree) : Prop :=
  ∃ Nd : Multiset CodeTree, F = leaves (lo s) n + Nd ∧ Nd.map weight = Mw s

lemma leaves_cons {a b : ℕ} (h : a ≤ b) : leaves a b = leaf a ::ₘ leaves (a + 1) b := by
  unfold leaves
  have : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]

lemma mem_leaves {a b : ℕ} {t : CodeTree} (h : t ∈ leaves a b) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ t = leaf i := by
  unfold leaves at h
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc] at h
  obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨i, h1, h2, rfl⟩

lemma leaf_mem_leaves {a b i : ℕ} (h1 : a ≤ i) (h2 : i ≤ b) : leaf i ∈ leaves a b := by
  unfold leaves
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
  exact ⟨i, ⟨h1, h2⟩, rfl⟩

lemma mem_Mw {s x : ℕ} (h : x ∈ Mw s) : ∃ i, s / 2 < i ∧ i ≤ s ∧ x = 3 * i := by
  unfold Mw at h
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Ioc] at h
  obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨i, h1, h2, rfl⟩

lemma node_w {s : ℕ} {Nd : Multiset CodeTree} (hNd : Nd.map weight = Mw s) {y : CodeTree}
    (hy : y ∈ Nd) : ∃ i, s / 2 < i ∧ i ≤ s ∧ y.weight = 3 * i :=
  mem_Mw (by rw [← hNd]; exact Multiset.mem_map_of_mem _ hy)

lemma Mw_even_succ (j : ℕ) : Mw (2 * j + 1) = 3 * (2 * j + 1) ::ₘ Mw (2 * j) := by
  unfold Mw
  rw [show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega]
  have : Finset.Ioc j (2 * j + 1) = insert (2 * j + 1) (Finset.Ioc j (2 * j)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [this, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]

lemma Mw_odd (j : ℕ) :
    Mw (2 * j + 1) = 3 * (j + 1) ::ₘ (Finset.Ioc (j + 1) (2 * j + 1)).val.map (fun i => 3 * i) := by
  unfold Mw
  rw [show (2 * j + 1) / 2 = j by omega]
  have : Finset.Ioc j (2 * j + 1) = insert (j + 1) (Finset.Ioc (j + 1) (2 * j + 1)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [this, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]

lemma Mw_odd_succ (j : ℕ) :
    Mw (2 * j + 1 + 1) =
      3 * (2 * j + 2) ::ₘ (Finset.Ioc (j + 1) (2 * j + 1)).val.map (fun i => 3 * i) := by
  unfold Mw
  rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]
  have : Finset.Ioc (j + 1) (2 * j + 1 + 1) =
      insert (2 * j + 2) (Finset.Ioc (j + 1) (2 * j + 1)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [this, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]

lemma pstate_card {n s : ℕ} {F : Multiset CodeTree} (hP : PState n s F) (h : lo s ≤ n + 1) :
    F.card = n - s := by
  obtain ⟨Nd, rfl, hNd⟩ := hP
  have h1 : Nd.card = s - s / 2 := by
    rw [← Multiset.card_map weight, hNd]; unfold Mw; simp
  rw [Multiset.card_add, h1]
  unfold leaves; simp only [Multiset.card_map, Finset.card_val, Nat.card_Icc]
  unfold lo at h ⊢; omega

lemma phase1_step {n s : ℕ} {F F' : Multiset CodeTree} (hs : 3 * (s + 1) ≤ n)
    (hP : PState n s F) (hstep : HuffmanStep F F') : PState n (s + 1) F' := by
  obtain ⟨Nd, rfl, hNd⟩ := hP
  rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
  · -- `s = 2j`: merge the leaves `3j+1` and `3j+2`
    have hlo : lo (2 * j) = 3 * j + 1 := by unfold lo; omega
    have hlo' : lo (2 * j + 1) = 3 * j + 1 + 1 + 1 := by unfold lo; omega
    rw [hlo, leaves_cons (by omega), leaves_cons (by omega), Multiset.cons_add,
      Multiset.cons_add] at hstep
    have hrest : ∀ t ∈ leaves (3 * j + 1 + 1 + 1) n + Nd, 3 * j + 3 ≤ t.weight := by
      intro t ht
      rcases Multiset.mem_add.mp ht with h | h
      · obtain ⟨i, hi, -, rfl⟩ := mem_leaves h
        simp only [weight]; omega
      · obtain ⟨i, hi, -, hw⟩ := node_w hNd h
        omega
    have hx : ∀ t ∈ leaves (3 * j + 1 + 1 + 1) n + Nd, (leaf (3 * j + 1)).weight < t.weight :=
      fun t ht => by have := hrest t ht; simp only [weight]; omega
    have hy : ∀ t ∈ leaves (3 * j + 1 + 1 + 1) n + Nd,
        (leaf (3 * j + 1 + 1)).weight < t.weight :=
      fun t ht => by have := hrest t ht; simp only [weight]; omega
    have hw : ∀ z : CodeTree, z.weight = 3 * (2 * j + 1) →
        PState n (2 * j + 1) ({z} + (leaves (3 * j + 1 + 1 + 1) n + Nd)) := by
      intro z hz
      refine ⟨z ::ₘ Nd, ?_, ?_⟩
      · rw [hlo', Multiset.singleton_add, Multiset.add_cons]
      · rw [Multiset.map_cons, hNd, Mw_even_succ, hz]
    rcases huffman_unique_pair hx hy hstep with rfl | rfl
    · exact hw _ (by simp only [weight]; omega)
    · exact hw _ (by simp only [weight]; omega)
  · -- `s = 2j+1`: merge the leaf `3j+3` with the node of weight `3j+3`
    have hlo : lo (2 * j + 1) = 3 * j + 3 := by unfold lo; omega
    have hlo' : lo (2 * j + 1 + 1) = 3 * j + 3 + 1 := by unfold lo; omega
    have hmem : 3 * (j + 1) ∈ Nd.map weight := by rw [hNd, Mw_odd]; exact Multiset.mem_cons_self _ _
    obtain ⟨y, hyNd, hyw⟩ := Multiset.mem_map.mp hmem
    have hNd_eq : Nd = y ::ₘ Nd.erase y := (Multiset.cons_erase hyNd).symm
    have hNd' : (Nd.erase y).map weight =
        (Finset.Ioc (j + 1) (2 * j + 1)).val.map (fun i => 3 * i) := by
      have h1 := hNd
      rw [hNd_eq, Multiset.map_cons, Mw_odd, hyw] at h1
      exact (Multiset.cons_inj_right _).mp h1
    rw [hlo, leaves_cons (by omega), hNd_eq, Multiset.cons_add, Multiset.add_cons] at hstep
    have hrest : ∀ t ∈ leaves (3 * j + 3 + 1) n + Nd.erase y, 3 * j + 4 ≤ t.weight := by
      intro t ht
      rcases Multiset.mem_add.mp ht with h | h
      · obtain ⟨i, hi, -, rfl⟩ := mem_leaves h
        simp only [weight]; omega
      · have hm : t.weight ∈ (Nd.erase y).map weight := Multiset.mem_map_of_mem _ h
        rw [hNd'] at hm
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Ioc] at hm
        obtain ⟨i, ⟨hi1, -⟩, hi⟩ := hm
        omega
    have hx : ∀ t ∈ leaves (3 * j + 3 + 1) n + Nd.erase y, (leaf (3 * j + 3)).weight < t.weight :=
      fun t ht => by have := hrest t ht; simp only [weight]; omega
    have hy : ∀ t ∈ leaves (3 * j + 3 + 1) n + Nd.erase y, y.weight < t.weight :=
      fun t ht => by have := hrest t ht; omega
    have hw : ∀ z : CodeTree, z.weight = 3 * (2 * j + 2) →
        PState n (2 * j + 1 + 1) ({z} + (leaves (3 * j + 3 + 1) n + Nd.erase y)) := by
      intro z hz
      refine ⟨z ::ₘ Nd.erase y, ?_, ?_⟩
      · rw [hlo', Multiset.singleton_add, Multiset.add_cons]
      · rw [Multiset.map_cons, hNd', Mw_odd_succ, hz]
    rcases huffman_unique_pair hx hy hstep with rfl | rfl
    · exact hw _ (by simp only [weight]; omega)
    · exact hw _ (by simp only [weight]; omega)

lemma phase1_reach (n : ℕ) (hn : 2 ≤ n) (T : CodeTree) (hT : IsHuffmanTree n T) :
    ∀ s ≤ n / 3, ∃ F, PState n s F ∧ Reach F {T} := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨initialForest n, ⟨0, ?_, ?_⟩, hT⟩
    · simp [initialForest, leaves, lo]
    · simp [Mw]
  | succ s ih =>
    intro hs
    obtain ⟨F, hP, hR⟩ := ih (by omega)
    have hcard := pstate_card hP (by unfold lo; omega)
    obtain ⟨F₁, hstep, hR1⟩ := first_step (by omega) hR
    exact ⟨F₁, phase1_step (by omega) hP hstep, hR1⟩

/-! ## The state after `n / 3` merges is balanced -/

lemma final_balinv (n : ℕ) (hn : 2 ≤ n) (F : Multiset CodeTree) (hP : PState n (n / 3) F) :
    BalInv 0 F := by
  have hcard := pstate_card hP (by unfold lo; omega)
  obtain ⟨Nd, rfl, hNd⟩ := hP
  set s := n / 3 with hs
  have hlo_le : lo s ≤ n := by unfold lo; omega
  have hle_n : ∀ o ∈ leaves (lo s) n + Nd, o.weight ≤ n := by
    intro o ho
    rcases Multiset.mem_add.mp ho with h | h
    · obtain ⟨i, -, hi, rfl⟩ := mem_leaves h; simp only [weight]; exact hi
    · obtain ⟨i, -, hi, hw⟩ := node_w hNd h; omega
  have hu_mem : leaf n ∈ leaves (lo s) n + Nd :=
    Multiset.mem_add.mpr (Or.inl (leaf_mem_leaves hlo_le le_rfl))
  -- the trees as heavy as `leaf n`
  have hfl : (leaves (lo s) n).filter (fun o => (leaf n).weight ≤ o.weight) = {leaf n} := by
    unfold leaves
    rw [Multiset.filter_map, ← Finset.filter_val]
    have : Finset.filter ((fun o => (leaf n).weight ≤ o.weight) ∘ leaf) (Finset.Icc (lo s) n)
        = {n} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Function.comp_apply]
      simp only [weight]
      omega
    rw [this]; simp
  have hfN : (Nd.filter (fun o => (leaf n).weight ≤ o.weight)).card =
      ((Finset.Ioc (s / 2) s).filter (fun i => n ≤ 3 * i)).card := by
    have hm : (Nd.filter (fun o => (leaf n).weight ≤ o.weight)).map weight =
        (Nd.map weight).filter (fun x => n ≤ x) := by
      rw [Multiset.filter_map]; rfl
    rw [← Multiset.card_map weight, hm, hNd, Mw, Multiset.filter_map, Multiset.card_map,
      ← Finset.filter_val, Finset.card_val]
    rfl
  have hfN1 : ((Finset.Ioc (s / 2) s).filter (fun i => n ≤ 3 * i)).card ≤ 1 := by
    have : (Finset.Ioc (s / 2) s).filter (fun i => n ≤ 3 * i) ⊆ {s} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hx
      simp only [Finset.mem_singleton]; omega
    exact le_trans (Finset.card_le_card this) (by simp)
  have hfN2 : 1 ≤ ((Finset.Ioc (s / 2) s).filter (fun i => n ≤ 3 * i)).card → n % 3 = 0 := by
    intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx
    omega
  have hfilt : ((leaves (lo s) n + Nd).filter (fun o => (leaf n).weight ≤ o.weight)).card =
      1 + ((Finset.Ioc (s / 2) s).filter (fun i => n ≤ 3 * i)).card := by
    rw [Multiset.filter_add, Multiset.card_add, hfl, hfN]; simp
  refine ⟨by omega, leaf n, hu_mem, rfl, hle_n, ?_, ?_, ?_, fun _ _ => Nat.zero_le _⟩
  · rw [hfilt]; omega
  · intro h
    rw [hfilt] at h
    have h3 := hfN2 (by omega)
    rw [hcard]
    exact ⟨n / 3, by omega⟩
  · -- any two trees outweigh `leaf n`
    intro a ha b hb
    have hb' := Multiset.mem_of_mem_erase hb
    simp only [weight]
    rcases Nat.even_or_odd' s with ⟨j, hj | hj⟩
    · -- `s = 2j`: only the leaf `3j+1` weighs less than `3j+2`
      have hlo : lo s = 3 * j + 1 := by unfold lo; omega
      have hge : ∀ o ∈ leaves (lo s) n + Nd, 3 * j + 1 ≤ o.weight := by
        intro o ho
        rcases Multiset.mem_add.mp ho with h | h
        · obtain ⟨i, hi, -, rfl⟩ := mem_leaves h; simp only [weight]; omega
        · obtain ⟨i, hi, -, hw⟩ := node_w hNd h; omega
      have hF : leaves (lo s) n + Nd = leaf (3 * j + 1) ::ₘ (leaves (3 * j + 1 + 1) n + Nd) := by
        rw [hlo, leaves_cons (by omega), Multiset.cons_add]
      have hge2 : ∀ o ∈ leaves (3 * j + 1 + 1) n + Nd, 3 * j + 2 ≤ o.weight := by
        intro o ho
        rcases Multiset.mem_add.mp ho with h | h
        · obtain ⟨i, hi, -, rfl⟩ := mem_leaves h; simp only [weight]; omega
        · obtain ⟨i, hi, -, hw⟩ := node_w hNd h; omega
      by_cases hal : a = leaf (3 * j + 1)
      · subst hal
        rw [hF, Multiset.erase_cons_head] at hb
        have := hge2 b hb
        simp only [weight] at this ⊢; omega
      · rw [hF] at ha
        have h1 := hge2 a ((Multiset.mem_cons.mp ha).resolve_left hal)
        have h2 := hge b hb'
        omega
    · -- `s = 2j+1`: every tree weighs at least `3j+3`
      have hge : ∀ o ∈ leaves (lo s) n + Nd, 3 * j + 3 ≤ o.weight := by
        intro o ho
        rcases Multiset.mem_add.mp ho with h | h
        · obtain ⟨i, hi, -, rfl⟩ := mem_leaves h; simp only [weight]; unfold lo at hi; omega
        · obtain ⟨i, hi, -, hw⟩ := node_w hNd h; omega
      have h1 := hge a ha
      have h2 := hge b hb'
      omega

/-! ## The real-number form of the answer -/

lemma floor_logb_eq (n : ℕ) (hn : 1 ≤ n) :
    ⌊Real.logb 2 (2 * ((n : ℝ) + 1) / 3)⌋ = (Nat.log 2 ((2 * n + 2) / 3) : ℤ) := by
  rw [Int.floor_eq_iff]
  set q := (2 * n + 2) / 3
  have hq : 1 ≤ q := by omega
  have hlo : (q : ℝ) ≤ 2 * ((n : ℝ) + 1) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    have : q * 3 ≤ 2 * n + 2 := Nat.div_mul_le_self (2 * n + 2) 3
    exact_mod_cast (by push_cast at this ⊢; linarith [(by exact_mod_cast this :
      ((q * 3 : ℕ) : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ))])
  have hhi : 2 * ((n : ℝ) + 1) / 3 < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ (by norm_num)]
    have : 2 * n + 2 < (q + 1) * 3 := by omega
    have : ((2 * n + 2 : ℕ) : ℝ) < (((q + 1) * 3 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  constructor
  · have h1 : (2 : ℝ) ^ Nat.log 2 q ≤ 2 * ((n : ℝ) + 1) / 3 := by
      have hp : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hp' : (2 : ℝ) ^ Nat.log 2 q ≤ (q : ℝ) := by exact_mod_cast hp
      exact le_trans hp' hlo
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simpa [Real.rpow_natCast] using h1
  · have hp : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hp_le : q + 1 ≤ 2 ^ (Nat.log 2 q + 1) := hp
    have h2 : 2 * ((n : ℝ) + 1) / 3 < (2 : ℝ) ^ (Nat.log 2 q + 1) :=
      lt_of_lt_of_le hhi (by exact_mod_cast hp_le)
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    simpa [← Real.rpow_natCast] using h2

/-! ## The theorem -/

/-- **A126235.** For every `n ≥ 2`, Huffman's algorithm on the weights `1, ..., n` (with any
tie-breaking) produces a tree, and every such tree has minimum codeword length
`⌊log₂(2(n+1)/3)⌋`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∃ T : CodeTree, IsHuffmanTree n T) ∧
      ∀ T : CodeTree, IsHuffmanTree n T →
        ((T.minCodewordLength : ℕ) : ℤ) = ⌊Real.logb 2 (2 * (n + 1) / 3)⌋ := by
  intro n hn
  refine ⟨?_, ?_⟩
  · apply exists_huffman_of_pos n (initialForest n)
    · simp [initialForest]
    · omega
  · intro T hT
    obtain ⟨F, hP, hR⟩ := phase1_reach n hn T hT (n / 3) le_rfl
    have hcard := pstate_card hP (by unfold lo; omega)
    have hlen := phase2_eval T (n - n / 3) 0 F hcard (final_balinv n hn F hP) hR
    rw [hlen, floor_logb_eq n (by omega), show (2 * n + 2) / 3 = n - n / 3 by omega]
    simp

/-- The same statement with the natural-number form `Nat.log 2 ((2n+2)/3)`. -/
theorem main_nat (n : ℕ) (hn : 2 ≤ n) (T : CodeTree) (hT : IsHuffmanTree n T) :
    T.minCodewordLength = Nat.log 2 ((2 * n + 2) / 3) := by
  obtain ⟨F, hP, hR⟩ := phase1_reach n hn T hT (n / 3) le_rfl
  have hcard := pstate_card hP (by unfold lo; omega)
  have hlen := phase2_eval T (n - n / 3) 0 F hcard (final_balinv n hn F hP) hR
  rw [hlen, show (2 * n + 2) / 3 = n - n / 3 by omega]
  simp

end A126235

#print axioms A126235.main
#print axioms A126235.main_nat

