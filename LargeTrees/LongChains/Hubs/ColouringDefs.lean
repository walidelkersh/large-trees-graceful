import LargeTrees.LongChains.Colouring.Palette

/-!
# Class 4: slots of hub bundles

**`exists_colors_var`**: random proposals with conflicts and thinning, as `exists_alloc` in
`LongChains/Colouring/ConflictThinning.lean`, but with a bias that may depend on the slot. `cl3 x`: the at most three
labels of the gadget with the centre `x`. `hubLoc`, `hubRiv`: the bundles that touch a slot, and the rivals of a bundle,
with their numbers. `PalX`: palettes over any index type.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- **Proposal, conflict, thinning with variable bias `2 * t x / m x`.** -/
theorem exists_colors_var {I X A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype X] [DecidableEq X] [Nonempty A]
    (P : I → Law A) (θ : X → (I → A) → Prop) (β : X → Finset I)
    (hθ : ∀ x, Depends (β x) fun ω => ch (θ x ω))
    (riv : X → Finset X) (hr : ∀ x, x ∉ riv x)
    (t : X → ℝ) (t0 : ∀ x, 0 ≤ t x)
    (hfit : ∀ x, 0 < t x → 2 * t x ≤ mean (product P) fun ω => ch (θ x ω))
    (hconf : ∀ x, ∑ y ∈ riv x, (if t y = 0 then (0 : ℝ) else 2 * t y / mean (product P) fun ω => ch (θ y ω)) ≤ 1/2) :
    ∃ (P' : I ⊕ (X ⊕ X) → Law (A × Bool)) (sel : X → (I ⊕ (X ⊕ X) → A × Bool) → Prop),
      (∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F) ∧
      (∀ x ω, sel x ω → θ x fun i => (ω (Sum.inl i)).1) ∧
      (∀ x ω, sel x ω → ∀ y ∈ riv x, ¬ sel y ω) ∧
      (∀ x, Depends ((β x).image Sum.inl ∪ ((insert x (riv x)).image (Sum.inr ∘ Sum.inl) ∪ {Sum.inr (Sum.inr x)})) fun ω => ch (sel x ω)) ∧
      ∀ x, mean (product P') (fun ω => ch (sel x ω)) = t x := by
  obtain ⟨m, hm⟩ : ∃ m : X → ℝ, m = fun x => mean (product P) fun ω => ch (θ x ω) := ⟨_, rfl⟩
  have hmx (x) : m x = mean (product P) fun ω => ch (θ x ω) := congrFun hm x
  obtain ⟨q, hq⟩ : ∃ q : X → ℝ, q = fun x => if t x = 0 then 0 else 2 * t x / m x := ⟨_, rfl⟩
  have m_nn (x) : 0 ≤ m x := by rw [hmx x]; exact mean_nn _ fun _ => ch_nn _
  have q0 (x) : 0 ≤ q x := by
    rw [hq]; dsimp only; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (mul_nonneg zero_le_two (t0 x)) (m_nn x)
  have q1 (x) : q x ≤ 1 := by
    rw [hq]; dsimp only; split_ifs with h
    · exact zero_le_one
    · have ht : 0 < t x := lt_of_le_of_ne (t0 x) (Ne.symm h)
      have h2 := hfit x ht; rw [← hmx x] at h2
      exact (div_le_one (by linarith)).2 h2
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, g = fun x => ∏ y ∈ riv x, (1 - q y) := ⟨_, rfl⟩
  have g1 (x) : 1/2 ≤ g x := by
    have h1 := (one_sub_sum_le (riv x) q (fun y _ => q0 y) fun y _ => q1 y).1
    have h2 : ∑ y ∈ riv x, q y ≤ 1/2 := by simpa only [hq, hm] using hconf x
    rw [hg]; dsimp only; linarith
  have g0 (x) : 0 < g x := lt_of_lt_of_le (by norm_num) (g1 x)
  let P' : I ⊕ (X ⊕ X) → Law (A × Bool) :=
    Sum.elim (fun i => Place.both (P i) (LargeTrees.Rows.coin 0 le_rfl zero_le_one))
      (Sum.elim (fun x => Place.both (dirac (Classical.arbitrary A)) (LargeTrees.Rows.coin (q x) (q0 x) (q1 x)))
        fun x => Place.both (dirac (Classical.arbitrary A))
          (LargeTrees.Rows.coin (1 / (2 * g x)) (div_nonneg zero_le_one (by linarith [g0 x])) ((div_le_one (by linarith [g0 x])).2 (by linarith [g1 x]))))
  let c₁ : X → (I ⊕ (X ⊕ X) → A × Bool) → Prop := fun x ω => (ω (Sum.inr (Sum.inl x))).2 = true
  let c₂ : X → (I ⊕ (X ⊕ X) → A × Bool) → Prop := fun x ω => (ω (Sum.inr (Sum.inr x))).2 = true
  have hbase : ∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F :=
    mean_base P P' fun i f => Place.both_fst (P i) (LargeTrees.Rows.coin 0 le_rfl zero_le_one) f
  have e₁ (x) : mean (product P') (fun ω => ch (c₁ x ω)) = q x :=
    (mean_coord P' (Sum.inr (Sum.inl x)) fun z => ch (z.2 = true)).trans ((Place.both_snd _ _ fun b => ch (b = true)).trans (coin_mean _ (q0 x) (q1 x)))
  have e₂ (x) : mean (product P') (fun ω => ch (c₂ x ω)) = 1 / (2 * g x) :=
    (mean_coord P' (Sum.inr (Sum.inr x)) fun z => ch (z.2 = true)).trans ((Place.both_snd _ _ fun b => ch (b = true)).trans (coin_mean _ _ _))
  have d₀ (x) : Depends ((β x).image Sum.inl) fun ω : I ⊕ (X ⊕ X) → A × Bool => ch (θ x fun i => (ω (Sum.inl i)).1) := fun a b h =>
    hθ x _ _ fun i hi => by rw [h _ (mem_image_of_mem _ hi)]
  have d₁ (x) : Depends {Sum.inr (Sum.inl x)} fun ω : I ⊕ (X ⊕ X) → A × Bool => ch (c₁ x ω) := fun a b h => by
    dsimp only [c₁]; rw [h _ (mem_singleton_self _)]
  have d₂ (x) : Depends {Sum.inr (Sum.inr x)} fun ω : I ⊕ (X ⊕ X) → A × Bool => ch (c₂ x ω) := fun a b h => by
    dsimp only [c₂]; rw [h _ (mem_singleton_self _)]
  have d₃ (x) : Depends {Sum.inr (Sum.inl x)} fun ω : I ⊕ (X ⊕ X) → A × Bool => 1 - ch (c₁ x ω) := fun a b h => by
    have := d₁ x a b h; dsimp only at this ⊢; rw [this]
  have hpr (x) := mean_prod_indep P' (riv x) (fun y => {Sum.inr (Sum.inl y)}) (fun y ω => 1 - ch (c₁ y ω)) (fun y _ => d₃ y) fun u _ v _ huv => by simpa using huv.symm
  let sel : X → (I ⊕ (X ⊕ X) → A × Bool) → Prop := fun x ω => (θ x fun i => (ω (Sum.inl i)).1) ∧ (c₁ x ω ∧ ((∀ y ∈ riv x, ¬ c₁ y ω) ∧ c₂ x ω))
  have hsel (x) (ω) : ch (sel x ω) = ch (θ x fun i => (ω (Sum.inl i)).1) * (ch (c₁ x ω) * ((∏ y ∈ riv x, (1 - ch (c₁ y ω))) * ch (c₂ x ω))) := by
    have h1 : ∏ y ∈ riv x, (1 - ch (c₁ y ω)) = ch (∀ y ∈ riv x, ¬ c₁ y ω) := by
      by_cases h : ∀ y ∈ riv x, ¬ c₁ y ω
      · rw [ch_of h]; exact prod_eq_one fun y hy => by rw [ch_not (h y hy), sub_zero]
      · rw [ch_not h]; push_neg at h; obtain ⟨y, hy, h⟩ := h
        exact prod_eq_zero hy (by rw [ch_of h, sub_self])
    rw [h1, ch_and, ch_and, ch_and]
  have D₂ (x) := Depends.mul' (hpr x).2 (d₂ x)
  have D₁ (x) := Depends.mul' (d₁ x) (D₂ x)
  refine ⟨P', sel, hbase, fun x ω h => h.1, fun x ω h y hy h' => h.2.2.1 y hy h'.2.1, fun x => ?_, fun x => ?_⟩
  · have h1 := Depends.mul' (d₀ x) (D₁ x)
    rw [show (fun ω => ch (sel x ω)) = _ from funext (hsel x)]
    refine fun a b hab => h1 a b fun i hi => hab i ?_
    simp only [mem_union, mem_image, mem_singleton, mem_biUnion, mem_insert, Function.comp] at hi ⊢
    rcases hi with h | h | ⟨y, hy, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨x, .inl rfl, h.symm⟩)
    · exact .inr (.inl ⟨y, .inr hy, h.symm⟩)
    · exact .inr (.inr h)
  · rw [show (fun ω => ch (sel x ω)) = _ from funext (hsel x), Round.mean_mul_indep P' (d₀ x) (D₁ x) ?_, Round.mean_mul_indep P' (d₁ x) (D₂ x) ?_, Round.mean_mul_indep P' (hpr x).2 (d₂ x) ?_,
      (hpr x).1, e₁, e₂, hbase fun ω => ch (θ x ω)]
    · have h2 (y) : mean (product P') (fun ω => 1 - ch (c₁ y ω)) = 1 - q y := by rw [sub (product P'), constant, e₁]
      rw [prod_congr rfl fun y _ => h2 y, show ∏ y ∈ riv x, (1 - q y) = g x by rw [hg], show mean (product P) (fun ω => ch (θ x ω)) = m x by rw [hmx x]]
      rw [hq]; dsimp only
      by_cases hx : t x = 0
      · rw [if_pos hx, hx]; ring
      · rw [if_neg hx]
        have hm0 : m x ≠ 0 := by have := hfit x (lt_of_le_of_ne (t0 x) (Ne.symm hx)); rw [← hmx x] at this; linarith [t0 x, lt_of_le_of_ne (t0 x) (Ne.symm hx)]
        have hg0' : g x ≠ 0 := (g0 x).ne'
        field_simp; ring
    · exact (disjoint_biUnion_left _ _ _).2 fun y _ => by simp
    · refine disjoint_union_right.2 ⟨(disjoint_biUnion_right _ _ _).2 fun y hy => ?_, by simp⟩
      have : y ≠ x := fun e => hr x (e ▸ hy)
      simpa using this
    · rw [disjoint_left]; intro i hi hi'; obtain ⟨j, _, rfl⟩ := mem_image.1 hi; simp at hi'

/-- Distance from a label `y` to a hub label `e`. -/
def hubDist {H : ℕ} (e : ℤ) (y : Fin H) : ℕ := ((y.1 : ℤ) - e).natAbs

/-- Labels of a gadget with the centre `x`. -/
def cl3 {H : ℕ} (x : Fin H) : Finset (Fin H) := univ.filter fun y => y.1 ∈ cell H (1, x)

theorem mem_cl3 {H : ℕ} {x y : Fin H} : y ∈ cl3 x ↔ y.1 = x.1 ∨ y.1 = H - x.1 ∨ y.1 = H - 1 - x.1 := by
  unfold cl3 cell; simp

theorem cl3_self {H : ℕ} (x : Fin H) : x ∈ cl3 x := mem_cl3.2 (.inl rfl)

/-- The labels of a gadget are neighbours in depth. -/
theorem cl3_dep {H : ℕ} {x y : Fin H} (h : y ∈ cl3 x) : ldep H y ≤ ldep H x + 1 ∧ ldep H x ≤ ldep H y + 1 := by
  have h1 := x.2; have h2 := y.2; have h3 := mem_cl3.1 h
  unfold ldep; split_ifs <;> omega

theorem cl3_card {H : ℕ} (x : Fin H) : (cl3 x).card ≤ 3 := by
  refine (card_le_card_of_injOn (t := ({x.1, H - x.1, H - 1 - x.1} : Finset ℕ)) (fun y => y.1) (fun y hy => ?_) fun y _ y' _ e => Fin.ext e).trans card_le_three
  exact mem_coe.2 (by simpa only [mem_insert, mem_singleton] using mem_cl3.1 (mem_coe.1 hy))

theorem cl3_inv {H : ℕ} (x : Fin H) : (univ.filter fun y : Fin H => x ∈ cl3 y).card ≤ 3 := by
  refine (card_le_card_of_injOn (t := ({x.1, H - x.1, H - 1 - x.1} : Finset ℕ)) (fun y => y.1) (fun y hy => ?_) fun y _ y' _ e => Fin.ext e).trans card_le_three
  have h1 := mem_cl3.1 (mem_filter.1 (mem_coe.1 hy)).2; have h2 := x.2; have h3 := y.2
  refine mem_coe.2 ?_; simp only [mem_insert, mem_singleton]; omega

/-- Touching gadgets have near centres. -/
theorem cl3_touch {H : ℕ} {x y : Fin H} (h : ¬ Disjoint (cl3 x) (cl3 y)) : ldep H x ≤ ldep H y + 2 ∧ ldep H y ≤ ldep H x + 2 := by
  obtain ⟨z, h1, h2⟩ := not_disjoint_iff.1 h
  have := cl3_dep h1; have := cl3_dep h2; omega

/-- Heavy-hub candidates touching slot `z`: the pair `p` takes the labels of the gadget with the centre `p.2`, and one length. -/
def hubLoc {H K_hub : ℕ} (eHub : Fin K_hub → ℤ) (z : Fin 4 × Fin H) : Finset (Fin K_hub × Fin H) :=
  if z.1 = 0 then univ.filter fun p => z.2 ∈ cl3 p.2
  else if z.1 = 3 then univ.filter fun p => hubDist (eHub p.1) p.2 = z.2.1
  else ∅

/-- Heavy-hub rivals of `p`: touching gadgets or the same distance. -/
def hubRiv {H K_hub : ℕ} (eHub : Fin K_hub → ℤ) (p : Fin K_hub × Fin H) : Finset (Fin K_hub × Fin H) :=
  univ.filter fun q' => q' ≠ p ∧ (¬ Disjoint (cl3 q'.2) (cl3 p.2) ∨ hubDist (eHub q'.1) q'.2 = hubDist (eHub p.1) p.2)

/-- Heavy-hub rivals of `p` that satisfy `bigOK`. -/
def rivBig {H K_hub : ℕ} (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop)
    (p : Fin K_hub × Fin H) : Finset (Fin K_hub × Fin H) :=
  (hubRiv eHub p).filter fun q' => bigOK q'.1 q'.2

/-- `Pal` generalized to any trial index type `I`. -/
structure PalX {H : ℕ} (cut : ℕ) {q : ℝ} {K I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → Law A) (base : (I → A) → Completion.Draw H → Hue) (col : Fin 4 × Fin H → (I → A) → Option K)
    (a : Fin 4 × Fin H → K → ℝ) (tz : Fin 4 × Fin H → Finset I) : Prop where
  law : ∀ f : (Completion.Draw H → Hue) → ℝ, mean (product P) (fun ω => f (base ω)) = mean (poolProd H q) f
  mn : ∀ z k, mean (product P) (fun ω => ch (col z ω = some k)) = a z k
  dep : ∀ z k, Depends (tz z) fun ω => ch (col z ω = some k)
  col0 : ∀ x k ω, col (0, x) ω = some k → base ω (false, x) = 2
  col1 : ∀ x k ω, col (1, x) ω = some k → Val H x ∧ ∀ y : Fin H, y.1 ∈ cell H (1, x) → base ω (false, y) = 2
  col2 : ∀ x k ω, col (2, x) ω = some k → base ω (false, x) = 0
  col3 : ∀ d k ω, col (3, d) ω = some k → d.1 ≤ cut → base ω (true, d) ≠ 1
  dis : ∀ z z' k k' ω, z.1 ≠ 3 → z'.1 ≠ 3 → z ≠ z' → col z ω = some k → col z' ω = some k' → Disjoint (cell H z) (cell H z')

theorem hubDist_cnt {H K_hub : ℕ} (eHub : Fin K_hub → ℤ) (d : ℕ) :
    (univ.filter fun p : Fin K_hub × Fin H => hubDist (eHub p.1) p.2 = d).card ≤ 2 * K_hub := by
  let f : Fin K_hub × Fin H → Fin K_hub × Bool := fun p => (p.1, decide (eHub p.1 ≤ p.2.1))
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin K_hub)) ×ˢ (univ : Finset Bool)) f
    (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp p' hp' e => ?_).trans ?_
  · have h1 : p.1 = p'.1 := (Prod.mk.inj e).1
    have h2 : decide (eHub p.1 ≤ p.2.1) = decide (eHub p'.1 ≤ p'.2.1) := (Prod.mk.inj e).2
    have h3 : hubDist (eHub p.1) p.2 = d := (mem_filter.1 (mem_coe.1 hp)).2
    have h4 : hubDist (eHub p'.1) p'.2 = d := (mem_filter.1 (mem_coe.1 hp')).2
    rw [h1] at h2 h3
    refine Prod.ext h1 (Fin.ext ?_)
    unfold hubDist at h3 h4
    by_cases ha : eHub p'.1 ≤ p.2.1
    · rw [decide_eq_true ha] at h2; have hb := of_decide_eq_true h2.symm; omega
    · rw [decide_eq_false ha] at h2; have hb := of_decide_eq_false h2.symm; omega
  · rw [card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool]; omega

theorem hubLoc_card {H K_hub : ℕ} (eHub : Fin K_hub → ℤ) (z : Fin 4 × Fin H) :
    (hubLoc eHub z).card ≤ 3 * K_hub := by
  unfold hubLoc; split_ifs
  · rw [show (univ.filter fun p : Fin K_hub × Fin H => z.2 ∈ cl3 p.2) = univ ×ˢ univ.filter fun y : Fin H => z.2 ∈ cl3 y from by ext p; simp, card_product, card_univ, Fintype.card_fin]
    have := Nat.mul_le_mul_left K_hub (cl3_inv z.2); omega
  · exact (hubDist_cnt eHub z.2.1).trans (by omega)
  · simp

theorem hubRiv_card {H K_hub : ℕ} (eHub : Fin K_hub → ℤ) (p : Fin K_hub × Fin H) :
    (hubRiv eHub p).card ≤ 7 * K_hub := by
  have e : hubRiv eHub p ⊆ (univ.filter fun q' : Fin K_hub × Fin H => ldep H q'.2 ≤ ldep H p.2 + 2 ∧ ldep H p.2 ≤ ldep H q'.2 + 2) ∪
      (univ.filter fun q' : Fin K_hub × Fin H => hubDist (eHub q'.1) q'.2 = hubDist (eHub p.1) p.2) := fun q' hq => by
    rcases (mem_filter.1 hq).2.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, cl3_touch h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have c1 : (univ.filter fun q' : Fin K_hub × Fin H => ldep H q'.2 ≤ ldep H p.2 + 2 ∧ ldep H p.2 ≤ ldep H q'.2 + 2).card ≤ K_hub * 5 := by
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin K_hub)) ×ˢ Icc (ldep H p.2 - 2) (ldep H p.2 + 2)) (fun q => (q.1, ldep H q.2)) (fun q hq => ?_) fun q₁ _ q₂ _ h => ?_).trans ?_
    · have := (mem_filter.1 (mem_coe.1 hq)).2
      exact mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_Icc.2 (by dsimp only; omega)⟩)
    · exact Prod.ext (Prod.mk.inj h).1 (ldep_inj (Prod.mk.inj h).2)
    · rw [card_product, card_univ, Fintype.card_fin, Nat.card_Icc]; exact Nat.mul_le_mul_left _ (by omega)
  have c2 := hubDist_cnt (H := H) eHub (hubDist (eHub p.1) p.2)
  exact (card_le_card e).trans ((card_union_le _ _).trans (by omega))

theorem tz1_nonempty {H : ℕ} (z : Fin 4 × Fin H) : (tz1 z).Nonempty :=
  ⟨.inl (false, z.2), mem_tz1 (by simp only [tpos2]; omega) (by simp only [tpos2]; omega)⟩

end LargeTrees.LongChains
