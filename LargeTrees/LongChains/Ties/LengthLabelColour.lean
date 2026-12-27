import LargeTrees.LongChains.Colouring.RowFamilies

/-!
# Class 4: a length with the colour of a label

An edge from a fixed site to the label `y` has a fixed length `d`. `g d = some y`: these two slots are tied. **`exists_tied`**: a colouring with prescribed allotments in which, for the contact colours `C`, the length `d` has the colour `k`
exactly when the label `y` has it. The other colours of `d` use the draws in which `y` is not a contact, so that nothing is lost: it suffices that the allotments of `d` add up to at most one. Tied lengths lie above `cut`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Place LargeTrees.Completion
open scoped Classical

theorem exists_tied {H : ℕ} (cut : ℕ) {q : ℝ} (hF : Feasible H q) (small : ∀ x : Fin H, uProb q x + pProb q x ≤ 0.1) {K : Type} [Fintype K] (t : ℕ → ℝ) (t0 : ∀ x, 0 ≤ t x) (t1 : ∀ x, t x ≤ 0.001)
    (tv : ∀ x, ¬ Val H x → t x = 0) (a : Fin 4 × Fin H → K → ℝ) (a0 : ∀ z k, 0 ≤ a z k) (ha : ∀ z, ∑ k, a z k ≤ freeP cut q t z)
    (C : K → Prop) (g : Fin H → Option (Fin H)) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hc : ∀ d y, g d = some y → cut < d.1) (hC : ∀ d y, g d = some y → ∀ k, C k → a (3, d) k = a (0, y) k) :
    ∃ (A : Type) (_ : Fintype A) (P : Tr2 H → Law A) (base : (Tr2 H → A) → Completion.Draw H → Completion.Hue) (col : Fin 4 × Fin H → (Tr2 H → A) → Option K), Pal cut q P base col a ∧
      (∀ d y, g d = some y → ∀ k, C k → ∀ ω, col (0, y) ω = some k ↔ col (3, d) ω = some k) ∧ ∃ tz, Trl col g tz := by
  -- partner of a slot
  obtain ⟨G, hG⟩ : ∃ G : Fin 4 × Fin H → Option (Fin H), G = fun z => if z.1 = 3 then g z.2 else none := ⟨_, rfl⟩
  have G1 {z y} (h : G z = some y) : z = (3, z.2) ∧ g z.2 = some y := by
    rw [hG] at h; dsimp only at h
    split_ifs at h with h1
    exact ⟨Prod.ext h1 rfl, h⟩
  have G2 {z : Fin 4 × Fin H} (h : z.1 ≠ 3) : G z = none := by rw [hG]; exact if_neg h
  have G3 (d) : G (3, d) = g d := by rw [hG]; exact if_pos rfl
  -- share of the contacts
  obtain ⟨s, hs⟩ : ∃ s : Fin H → ℝ, s = fun y => ∑ k ∈ univ.filter C, a (0, y) k := ⟨_, rfl⟩
  have full {z y} (h : G z = some y) : s y + ∑ k ∈ univ.filter (fun k => ¬ C k), a z k ≤ 1 := by
    obtain ⟨h1, h2⟩ := G1 h
    have h3 := ha z
    rw [h1] at h3 ⊢
    unfold freeP at h3
    rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide), if_neg (not_le.2 (hc _ _ h2)), ← sum_filter_add_sum_filter_not univ C] at h3
    rw [hs]; dsimp only
    rwa [sum_congr rfl fun k hk => (hC _ _ h2 k (mem_filter.1 hk).2).symm]
  have rest0 (z) : 0 ≤ ∑ k ∈ univ.filter (fun k => ¬ C k), a z k := sum_nonneg fun k _ => a0 z k
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 × Fin H → K → ℝ, b = fun z k => (G z).elim (a z k) fun y => if C k then 0 else a z k / (1 - s y) := ⟨_, rfl⟩
  have bn {z} (h : G z = none) : b z = a z := by rw [hb]; funext k; simp only [h, Option.elim]
  have bs {z y} (h : G z = some y) (k) : b z k = if C k then 0 else a z k / (1 - s y) := by rw [hb]; simp only [h, Option.elim]
  have b0 (z k) : 0 ≤ b z k := by
    rcases h : G z with _ | y
    · rw [bn h]; exact a0 z k
    · rw [bs h]; split_ifs
      · exact le_rfl
      · exact div_nonneg (a0 z k) (by linarith [full h, rest0 z])
  have hb1 (z) : ∑ k, b z k ≤ freeP cut q t z := by
    rcases h : G z with _ | y
    · rw [bn h]; exact ha z
    · have h3 : freeP cut q t z = 1 := by
        obtain ⟨h1, h2⟩ := G1 h
        rw [h1]; unfold freeP
        rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide), if_neg (not_le.2 (hc _ _ h2))]
      rw [h3, sum_congr rfl fun k _ => bs h k, sum_ite, sum_const_zero, zero_add, ← sum_div]
      exact div_le_one_of_le₀ (by linarith [full h]) (by linarith [full h, rest0 z])
  obtain ⟨A, iA, P, base, col, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := palette cut hF small t t0 t1 tv b b0 hb1
  -- `y` is a contact
  let ct (y : Fin H) (ω : Tr2 H → A) : Prop := ∃ k, C k ∧ col (0, y) ω = some k
  let co (z : Fin 4 × Fin H) (ω : Tr2 H → A) : Option K := (G z).elim (col z ω) fun y => if ct y ω then col (0, y) ω else if ∃ k, C k ∧ col z ω = some k then none else col z ω
  have cn {z} (h : G z = none) : co z = col z := by funext ω; simp only [co, h, Option.elim]
  have cs {z y} (h : G z = some y) (ω) : co z ω = if ct y ω then col (0, y) ω else if ∃ k, C k ∧ col z ω = some k then none else col z ω := by simp only [co, h, Option.elim]
  have cC {z y} (h : G z = some y) {k} (hk : C k) (ω) : co z ω = some k ↔ col (0, y) ω = some k := by
    rw [cs h]
    split_ifs with e1 e2
    · exact Iff.rfl
    · exact ⟨fun h => by simp at h, fun h => absurd ⟨k, hk, h⟩ e1⟩
    · exact ⟨fun h => absurd ⟨k, hk, h⟩ e2, fun h => absurd ⟨k, hk, h⟩ e1⟩
  have cR {z y} (h : G z = some y) {k} (hk : ¬ C k) (ω) : co z ω = some k ↔ ¬ ct y ω ∧ col z ω = some k := by
    rw [cs h]
    split_ifs with e1 e2
    · refine ⟨fun h' => ?_, fun h' => absurd e1 h'.1⟩
      obtain ⟨k', h3, h4⟩ := e1
      rw [h4] at h'; exact absurd (Option.some.inj h' ▸ h3) hk
    · refine ⟨fun h => by simp at h, fun h' => ?_⟩
      obtain ⟨k', h3, h4⟩ := e2
      rw [h4] at h'; exact absurd (Option.some.inj h'.2 ▸ h3) hk
    · exact ⟨fun h => ⟨e1, h⟩, fun h => h.2⟩
  have lab (z : Fin 4 × Fin H) (hz : z.1 ≠ 3) : co z = col z := cn (G2 hz)
  have ctd (y : Fin H) (I : Finset (Tr2 H)) (hI : ∀ k, Depends I fun ω => ch (col (0, y) ω = some k)) : Depends I fun ω => ch (¬ ct y ω) := fun ω ω' h => by
    refine congrArg ch (propext (not_congr (exists_congr fun k => and_congr_right fun _ => ch_iff (hI k ω ω' h))))
  have ctm (y : Fin H) : mean (product P) (fun ω => ch (¬ ct y ω)) = 1 - s y := by
    have e : (fun ω => ch (¬ ct y ω)) = fun ω => 1 - ∑ k ∈ univ.filter C, ch (col (0, y) ω = some k) := funext fun ω => by
      by_cases h : ct y ω
      · obtain ⟨k, hk, h'⟩ := h
        rw [ch_not (not_not.2 ⟨k, hk, h'⟩), sum_eq_single_of_mem k (mem_filter.2 ⟨mem_univ _, hk⟩) fun k' _ hne => ch_not fun h => hne (Option.some.inj (h.symm.trans h')), ch_of h', sub_self]
      · rw [ch_of h, sum_eq_zero fun k hk => ch_not fun h' => h ⟨k, (mem_filter.1 hk).2, h'⟩, sub_zero]
    rw [e, RandomTree.Colour.sub, constant, mean_sum, hs]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [h3, bn (G2 (show (0 : Fin 4) ≠ 3 by decide))]
  have tr : Trl co g fun z => tzN z ∪ (G z).elim ∅ fun y => tzN (0, y) := by
    refine ⟨fun z => ?_, fun i => ?_, fun z hz => ?_, fun d i hi => ?_, fun z k => ?_⟩
    · refine (card_union_le _ _).trans ?_
      have := tzN_card z
      rcases G z with _ | y
      · simp only [Option.elim, card_empty]; omega
      · have := tzN_card ((0, y) : Fin 4 × Fin H); simp only [Option.elim]; omega
    · have e : (univ.filter fun z => i ∈ tzN z ∪ (G z).elim ∅ fun y => tzN (0, y)) ⊆ (univ.filter fun z => i ∈ tzN z) ∪ univ.filter fun z => ∃ y, G z = some y ∧ i ∈ tzN (0, y) := fun z hz => by
        rcases mem_union.1 (mem_filter.1 hz).2 with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
        · rcases h' : G z with _ | y
          · simp only [h', Option.elim] at h; exact absurd h (not_mem_empty _)
          · simp only [h', Option.elim] at h; exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, h', h⟩)
      refine (card_le_card e).trans ((card_union_le _ _).trans ?_)
      have h2 : (univ.filter fun z => ∃ y, G z = some y ∧ i ∈ tzN (0, y)).card ≤ (univ.filter fun z : Fin 4 × Fin H => i ∈ tzN z).card := by
        refine card_le_card_of_injOn (fun z => (0, (G z).getD z.2)) (fun z hz => ?_) fun z hz z' hz' e => ?_
        · obtain ⟨y, h1, h2⟩ := (mem_filter.1 (mem_coe.1 hz)).2
          dsimp only; rw [h1]; exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2⟩)
        · obtain ⟨y, h1, -⟩ := (mem_filter.1 (mem_coe.1 hz)).2; obtain ⟨y', h1', -⟩ := (mem_filter.1 (mem_coe.1 hz')).2
          have e := (Prod.mk.inj e).2
          rw [h1, h1'] at e
          obtain rfl : y = y' := e
          rw [(G1 h1).1, (G1 h1').1, hg _ _ _ (G1 h1).2 (G1 h1').2]
      have := tzN_few i; omega
    · simp only [G2 hz, Option.elim, union_empty]
    · rw [G3] at hi
      rcases mem_union.1 hi with h | h
      · exact .inl h
      · rcases h' : g d with _ | y
        · simp only [h', Option.elim] at h; exact absurd h (not_mem_empty _)
        · simp only [h', Option.elim] at h; exact .inr ⟨y, rfl, h⟩
    · show Depends (tzN z ∪ (G z).elim ∅ fun y => tzN (0, y)) fun ω => ch (co z ω = some k)
      rcases Option.eq_none_or_eq_some (G z) with h | ⟨y, h⟩
      · rw [cn h]; exact Depends.sub (h2 z k) subset_union_left
      · have mI : ∀ i ∈ tzN ((0, y) : Fin 4 × Fin H), i ∈ tzN z ∪ (G z).elim ∅ fun y => tzN (0, y) := fun i hi => mem_union_right _ (by rw [h]; exact hi)
        intro ω ω' he
        have e1 := fun k => h2 (0, y) k ω ω' fun i hi => he i (mI i hi)
        by_cases hk : C k
        · exact congrArg ch (propext ((cC h hk ω).trans ((ch_iff (e1 k)).trans (cC h hk ω').symm)))
        · have e2 := ch_iff (h2 z k ω ω' fun i hi => he i (mem_union_left _ hi))
          exact congrArg ch (propext ((cR h hk ω).trans ((and_congr (ch_iff (ctd y _ (h2 (0, y)) ω ω' fun i hi => he i (mI i hi))) e2).trans (cR h hk ω').symm)))
  refine ⟨A, iA, P, base, co, ⟨h1, ⟨_, tr.card, tr.few, tr.lab, tr.dep⟩, fun z k => ?_, h4, fun x k ω h => ?_, fun x k ω h => ?_, fun x k ω h => ?_, fun d k ω h h' => ?_, fun z z' k k' ω n n' hne h h' => ?_⟩,
    fun d y h k hk ω => by rw [lab (0, y) (show (0 : Fin 4) ≠ 3 by decide)]; exact (cC ((G3 d).trans h) hk ω).symm, _, tr⟩
  · rcases h : G z with _ | y
    · rw [cn h, h3, bn h]
    · obtain ⟨g1, g2⟩ := G1 h
      by_cases hk : C k
      · rw [show (fun ω => ch (co z ω = some k)) = fun ω => ch (col (0, y) ω = some k) from funext fun ω => congrArg ch (propext (cC h hk ω)), h3, bn (G2 (show (0 : Fin 4) ≠ 3 by decide)), g1, hC _ _ g2 k hk]
      · rw [show (fun ω => ch (co z ω = some k)) = fun ω => ch (¬ ct y ω) * ch (col z ω = some k) from funext fun ω => by
          rw [show ch (co z ω = some k) = ch (¬ ct y ω ∧ col z ω = some k) from congrArg ch (propext (cR h hk ω))]
          by_cases c1 : ct y ω <;> by_cases c2 : col z ω = some k <;> simp [ch, c1, c2]]
        have d1 := ctd y _ (h11 y)
        have d2 : Depends {(.inr (3, z.2) : Tr2 H)} fun ω => ch (col z ω = some k) := by rw [g1]; exact h10 z.2 k (hc _ _ g2)
        rw [Round.mean_mul_indep P d1 d2 (disjoint_singleton_right.2 fun h => (mem_filter.1 h).2 z.2 rfl), ctm, h3, bs h, if_neg hk]
        have f1 := full h
        rcases eq_or_ne (1 - s y) 0 with f2 | f2
        · have f3 := single_le_sum (s := univ.filter fun k => ¬ C k) (f := fun k => a z k) (fun k _ => a0 z k) (mem_filter.2 ⟨mem_univ k, hk⟩)
          rw [f2, zero_mul]; dsimp only at f3; linarith [a0 z k]
        · exact mul_div_cancel₀ _ f2
  · rw [lab _ (show (0 : Fin 4) ≠ 3 by decide)] at h; exact h5 x k ω h
  · rw [lab _ (show (1 : Fin 4) ≠ 3 by decide)] at h; exact h6 x k ω h
  · rw [lab _ (show (2 : Fin 4) ≠ 3 by decide)] at h; exact h7 x k ω h
  · have e : G (3, d) = none := by
      rcases e : G (3, d) with _ | y
      · rfl
      · exact absurd (hc _ _ (G1 e).2) (not_lt.2 h')
    rw [cn e] at h; exact h8 d k ω h h'
  · rw [lab z n] at h; rw [lab z' n'] at h'; exact h9 z z' k k' ω n n' hne h h'
end LargeTrees.LongChains
