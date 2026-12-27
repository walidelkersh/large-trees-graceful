import LargeTrees.LongChains.Colouring.ConflictThinning

/-!
# Classes 3/4: gadgets

A gadget occupies three consecutive folded positions `j-1, j, j+1` (a short packet between its two flanks, or a link). `exists_gadgets`: gadget
centres can be drawn with prescribed probabilities so that drawn gadgets are disjoint and use only labels of the main colour; the probability that a label
is of the main colour and not covered is then exactly the difference.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

/-- Position `i` is covered by a gadget with centre `j`. -/
def Cov (i j : ℕ) : Prop := i ≤ j+1 ∧ j ≤ i+1

/-- Centres near `j` (other than `(j,τ)` itself). -/
def rivals {H : ℕ} {τ : Type} [Fintype τ] (x : Fin H × τ) : Finset (Fin H × τ) := univ.filter fun y => y ≠ x ∧ y.1.1 ≤ x.1.1+2 ∧ x.1.1 ≤ y.1.1+2

theorem Cov.rival {H : ℕ} {τ : Type} [Fintype τ] {x y : Fin H × τ} {i : ℕ} (hx : Cov i x.1) (hy : Cov i y.1) (h : y ≠ x) : y ∈ rivals x :=
  mem_filter.2 ⟨mem_univ _, h, by unfold Cov at hx hy; omega, by unfold Cov at hx hy; omega⟩

/-- **Gadgets.** `main i`: label `i` has the main colour (one trial each, probability `m i`); `t`: wanted probabilities of the centres. -/
theorem exists_gadgets [Nonempty A] {H : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (P : I → Law A) (β : ℕ → Finset I) (main : ℕ → (I → A) → Prop) (m : ℕ → ℝ)
    (hdep : ∀ i, Depends (β i) fun ω => ch (main i ω)) (hm : ∀ i, mean (product P) (fun ω => ch (main i ω)) = m i) (m9 : ∀ i, 0.9 ≤ m i)
    (t : Fin H × τ → ℝ) (t0 : ∀ x, 0 ≤ t x) (t1 : ∀ x, 4 * t x ≤ 1) (conf : ∀ x, ∑ y ∈ rivals x, t y ≤ 0.006) :
    ∃ (P' : I ⊕ ((Fin H × τ) ⊕ (Fin H × τ)) → Law (A × Bool)) (sel : Fin H × τ → (I ⊕ ((Fin H × τ) ⊕ (Fin H × τ)) → A × Bool) → Prop),
      (∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F) ∧
      (∀ x ω, sel x ω → ∀ i, Cov i x.1 → main i fun i => (ω (Sum.inl i)).1) ∧
      (∀ x y ω i, sel x ω → sel y ω → Cov i x.1 → Cov i y.1 → x = y) ∧
      (∀ x, Depends ((((range (x.1+2)).filter (Cov · x.1)).biUnion β).image Sum.inl ∪ ((insert x (rivals x)).image (Sum.inr ∘ Sum.inl) ∪ {Sum.inr (Sum.inr x)})) fun ω => ch (sel x ω)) ∧
      (∀ x, mean (product P') (fun ω => ch (sel x ω)) = t x) ∧
      ∀ i, mean (product P') (fun ω => ch ((main i fun i => (ω (Sum.inl i)).1) ∧ ∀ x, Cov i x.1 → ¬ sel x ω)) = m i - ∑ x ∈ univ.filter (fun x : Fin H × τ => Cov i x.1), t x := by
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin H × τ → (I → A) → Prop, θ = fun x ω => ∀ i, Cov i x.1 → main i ω := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin H × τ → Finset ℕ, B = fun x => (range (x.1+2)).filter (Cov · x.1) := ⟨_, rfl⟩
  have hBm (x i) : i ∈ B x ↔ Cov i x.1 := by
    rw [hB]; dsimp only; rw [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by unfold Cov at h; omega, h⟩⟩
  have hBc (x) : (B x).card ≤ 3 := by
    refine (card_le_card (t := Icc (x.1.1-1) (x.1.1+1)) fun i hi => ?_).trans (by rw [Nat.card_Icc]; omega)
    have := (hBm x i).1 hi; unfold Cov at this; exact mem_Icc.2 (by omega)
  have hθ' (x ω) : ch (θ x ω) = ∏ i ∈ B x, ch (main i ω) := by
    rw [hθ]; dsimp only
    by_cases h : ∀ i, Cov i x.1 → main i ω
    · rw [ch_of h, prod_congr rfl fun i hi => ch_of (h i ((hBm x i).1 hi)), prod_const_one]
    · rw [ch_not h]
      obtain ⟨i, hi⟩ := not_forall.1 h
      obtain ⟨h1, h2⟩ := Classical.not_imp.1 hi
      exact (prod_eq_zero ((hBm x i).2 h1) (ch_not h2)).symm
  have hdθ (x) : Depends ((B x).biUnion β) fun ω => ch (θ x ω) := fun ω ω' h => by
    show ch (θ x ω) = ch (θ x ω')
    rw [hθ', hθ']
    exact prod_congr rfl fun i hi => hdep i ω ω' fun j hj => h j (mem_biUnion.2 ⟨i, hi, hj⟩)
  have test (x) : 0.39 ≤ mean (product P) fun ω => ch (θ x ω) := by
    -- union bound
    have h1 : ∀ ω, 1 - ∑ i ∈ B x, (1 - ch (main i ω)) ≤ ch (θ x ω) := fun ω => by
      by_cases h : θ x ω
      · rw [ch_of h]
        linarith [sum_nonneg fun i (_ : i ∈ B x) => sub_nonneg.2 (ch_le (main i ω))]
      · rw [ch_not h]
        rw [hθ] at h
        obtain ⟨i, hi⟩ := not_forall.1 h
        obtain ⟨h1, h2⟩ := Classical.not_imp.1 hi
        have := single_le_sum (f := fun i => 1 - ch (main i ω)) (fun i _ => sub_nonneg.2 (ch_le (main i ω))) ((hBm x i).2 h1)
        dsimp only at this; rw [ch_not h2] at this; linarith
    have h2 := mono (product P) h1
    rw [sub, constant, mean_sum] at h2
    have h3 : ∑ i ∈ B x, mean (product P) (fun ω => 1 - ch (main i ω)) ≤ ∑ i ∈ B x, (0.1:ℝ) := sum_le_sum fun i _ => by
      rw [sub, constant, hm]; linarith [m9 i]
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : ((B x).card : ℝ) ≤ 3 := by exact_mod_cast hBc x
    linarith
  obtain ⟨P', sel, a1, a2, a3, a4, a5⟩ := exists_colors P θ (fun x => (B x).biUnion β) hdθ rivals (fun x h => by unfold rivals at h; simp only [mem_filter] at h; exact h.2.1 rfl) t t0 t1 test conf
  have dis : ∀ x y ω i, sel x ω → sel y ω → Cov i x.1 → Cov i y.1 → x = y := fun x y ω i h1 h2 h3 h4 =>
    Classical.byContradiction fun h => a3 x ω h1 y (h3.rival h4 fun e => h e.symm) h2
  have mn : ∀ x ω, sel x ω → ∀ i, Cov i x.1 → main i fun i => (ω (Sum.inl i)).1 := fun x ω h => by
    have := a2 x ω h; rw [hθ] at this; exact this
  refine ⟨P', sel, a1, mn, dis, fun x => ?_, a5, fun i => ?_⟩
  · have := a4 x; rw [hB] at this; exact this
  · have h1 : ∀ ω, ch ((main i fun i => (ω (Sum.inl i)).1) ∧ ∀ x, Cov i x.1 → ¬ sel x ω) =
        ch (main i fun i => (ω (Sum.inl i)).1) - ∑ x ∈ univ.filter (fun x : Fin H × τ => Cov i x.1), ch (sel x ω) := fun ω => by
      by_cases h : ∃ x, Cov i x.1 ∧ sel x ω
      · obtain ⟨x, h2, h3⟩ := h
        rw [ch_not fun h4 => h4.2 x h2 h3, ch_of (mn x ω h3 i h2), sum_eq_single_of_mem x (mem_filter.2 ⟨mem_univ _, h2⟩), ch_of h3, sub_self]
        exact fun y hy hyx => ch_not fun h4 => hyx (dis y x ω i h4 h3 (mem_filter.1 hy).2 h2)
      · rw [sum_eq_zero fun x hx => ch_not fun h2 => h ⟨x, (mem_filter.1 hx).2, h2⟩, sub_zero]
        by_cases h2 : main i fun i => (ω (Sum.inl i)).1
        · rw [ch_of h2, ch_of ⟨h2, fun x h3 h4 => h ⟨x, h3, h4⟩⟩]
        · rw [ch_not h2, ch_not fun h3 => h2 h3.1]
    simp only [h1]
    rw [sub, mean_sum, a1 fun ω => ch (main i ω), hm, sum_congr rfl fun x _ => a5 x]

end LargeTrees.LongChains
