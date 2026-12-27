import LargeTrees.LongChains.Placement.SecondMoments
import LargeTrees.Place.Tokens

/-!
# Classes 3/4: colours by proposal, conflict and thinning (Younso, D.2 §4)

`exists_colors`: candidates `x` with a test on given independent trials, target probability `t x` and a set of rivals.
On the trials enlarged by two coins per candidate there are events `sel x` that imply the test, exclude the rivals, have
probability exactly `t x` and depend only on the trials of the test, the coins of `x` and its rivals.
Hypotheses as in the paper: test probability at least `.39`, rival targets of sum at most `.006`.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {I Y A : Type} [Fintype I] [Fintype Y] [Fintype A]

/-- Point mass. -/
def dirac (a : A) : Law A where
  mass x := if x = a then 1 else 0
  pos x := by split <;> norm_num
  total := by rw [sum_ite_eq' univ a]; simp

theorem coin_mean (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : mean (LargeTrees.Rows.coin b h0 h1) (fun z => ch (z = true)) = b := by
  simp [mean, LargeTrees.Rows.coin, ch]

variable [DecidableEq I] [DecidableEq Y]

/-- One coordinate. -/
theorem mean_coord {B : Type} [Fintype B] (P : I → Law B) (i : I) (f : B → ℝ) : mean (product P) (fun ω => f (ω i)) = mean (P i) f := by
  rw [← resample P i (fun ω => f (ω i))]
  simp only [Function.update_self]
  exact constant _ _

/-- Sum of a product mass over the coordinates outside the base. -/
theorem mean_base {B : Type} [Fintype B] (P : I → Law A) (P' : I ⊕ Y → Law (A × B)) (h : ∀ i f, mean (P' (Sum.inl i)) (fun z => f z.1) = mean (P i) f) (F : (I → A) → ℝ) :
    mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F := by
  have hm (i) (a : A) : ∑ b, (P' (Sum.inl i)).mass (a, b) = (P i).mass a := by
    have := h i fun x => if x = a then 1 else 0
    unfold mean at this
    rw [Fintype.sum_prod_type] at this
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [sum_eq_single a (fun x _ hx => by simp [hx]) (by simp), sum_ite_eq' univ a] at this
    simpa using this
  unfold mean product
  dsimp only
  let e : (I ⊕ Y → A × B) ≃ ((I → A) × (I → B)) × (Y → A × B) :=
    (Equiv.sumArrowEquivProdArrow I Y (A × B)).trans ((Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)).prodCongr (Equiv.refl _))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have h1 (y : I → B) (z : Y → A × B) : (∏ i, (P' i).mass (e.symm ((x, y), z) i)) * F (fun i => (e.symm ((x, y), z) (Sum.inl i)).1) =
      ((∏ i, (P' (Sum.inl i)).mass (x i, y i)) * F x) * ∏ j, (P' (Sum.inr j)).mass (z j) := by
    rw [Fintype.prod_sum_type]
    have e1 (i) : e.symm ((x, y), z) (Sum.inl i) = (x i, y i) := rfl
    have e2 (j) : e.symm ((x, y), z) (Sum.inr j) = z j := rfl
    simp only [e1, e2]; ring
  have h2 : ∑ z : Y → A × B, ∏ j, (P' (Sum.inr j)).mass (z j) = 1 := (product fun j => P' (Sum.inr j)).total
  rw [sum_congr rfl fun y _ => (sum_congr rfl fun z _ => h1 y z).trans (by rw [← mul_sum, h2, mul_one])]
  rw [← sum_mul]
  refine congrArg (· * F x) ((Fintype.prod_sum fun i (b : B) => (P' (Sum.inl i)).mass (x i, b)).symm.trans ?_)
  exact prod_congr rfl fun i _ => hm i (x i)

/-- Mean of a product of independent functions. -/
theorem mean_prod_indep {ι B : Type} [Fintype B] (P : I → Law B) (S : Finset ι) (β : ι → Finset I) (X : ι → (I → B) → ℝ) (hX : ∀ v ∈ S, Depends (β v) (X v))
    (hd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (β u) (β v)) : mean (product P) (fun ω => ∏ v ∈ S, X v ω) = ∏ v ∈ S, mean (product P) (X v) ∧ Depends (S.biUnion β) fun ω => ∏ v ∈ S, X v ω := by
  refine ⟨?_, fun x y h => prod_congr rfl fun v hv => hX v hv x y fun i hi => h i (mem_biUnion.2 ⟨v, hv, hi⟩)⟩
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact constant _ _
  | insert u S hu ih =>
    have h1 : Depends (S.biUnion β) fun ω => ∏ v ∈ S, X v ω := fun x y h => prod_congr rfl fun v hv => hX v (mem_insert_of_mem hv) x y fun i hi => h i (mem_biUnion.2 ⟨v, hv, hi⟩)
    simp only [prod_insert hu]
    rw [Round.mean_mul_indep P (hX u (mem_insert_self _ _)) h1 ((disjoint_biUnion_right _ _ _).2 fun v hv => hd u (mem_insert_self _ _) v (mem_insert_of_mem hv) fun e => hu (e ▸ hv)),
      ih (fun v hv => hX v (mem_insert_of_mem hv)) fun a ha b hb => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)]

theorem one_sub_sum_le {ι : Type} (S : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) : 1 - ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 - f i) ∧ ∏ i ∈ S, (1 - f i) ≤ 1 := by
  refine ⟨?_, prod_le_one (fun i hi => sub_nonneg.2 (h1 i hi)) fun i hi => sub_le_self _ (h0 i hi)⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    rw [sum_insert hu, prod_insert hu]
    have a1 := ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have a2 : ∏ i ∈ S, (1 - f i) ≤ 1 := prod_le_one (fun i hi => sub_nonneg.2 (h1 i (mem_insert_of_mem hi))) fun i hi => sub_le_self _ (h0 i (mem_insert_of_mem hi))
    have a3 := mul_le_mul_of_nonneg_left a2 (h0 u (mem_insert_self _ _))
    linarith only [a1, a3]

/-- **Proposal, conflict, thinning.** -/
theorem exists_colors {X : Type} [Fintype X] [DecidableEq X] [Nonempty A] (P : I → Law A) (θ : X → (I → A) → Prop) (β : X → Finset I) (hθ : ∀ x, Depends (β x) fun ω => ch (θ x ω))
    (riv : X → Finset X) (hr : ∀ x, x ∉ riv x) (t : X → ℝ) (t0 : ∀ x, 0 ≤ t x) (t1 : ∀ x, 4 * t x ≤ 1)
    (test : ∀ x, 0.39 ≤ mean (product P) fun ω => ch (θ x ω)) (conf : ∀ x, ∑ y ∈ riv x, t y ≤ 0.006) :
    ∃ (P' : I ⊕ (X ⊕ X) → Law (A × Bool)) (sel : X → (I ⊕ (X ⊕ X) → A × Bool) → Prop),
      (∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F) ∧
      (∀ x ω, sel x ω → θ x fun i => (ω (Sum.inl i)).1) ∧ (∀ x ω, sel x ω → ∀ y ∈ riv x, ¬ sel y ω) ∧
      (∀ x, Depends ((β x).image Sum.inl ∪ ((insert x (riv x)).image (Sum.inr ∘ Sum.inl) ∪ {Sum.inr (Sum.inr x)})) fun ω => ch (sel x ω)) ∧
      ∀ x, mean (product P') (fun ω => ch (sel x ω)) = t x := by
  obtain ⟨m, hm⟩ : ∃ m : X → ℝ, m = fun x => mean (product P) fun ω => ch (θ x ω) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, g = fun x => ∏ y ∈ riv x, (1 - 4 * t y) := ⟨_, rfl⟩
  have g1 (x) : 0.976 ≤ g x := by
    have := (one_sub_sum_le (riv x) (fun y => 4 * t y) (fun y _ => mul_nonneg (by norm_num) (t0 y)) fun y _ => t1 y).1
    rw [← mul_sum] at this
    rw [hg]; dsimp only; linarith [conf x]
  have m1 (x) : 0.39 ≤ m x := by rw [hm]; exact test x
  have q1 (x) : 1 ≤ 4 * m x * g x := by nlinarith only [g1 x, m1 x]
  have q0 (x) : 0 < 4 * m x * g x := lt_of_lt_of_le one_pos (q1 x)
  let P' : I ⊕ (X ⊕ X) → Law (A × Bool) := Sum.elim (fun i => Place.both (P i) (LargeTrees.Rows.coin 0 le_rfl zero_le_one))
    (Sum.elim (fun x => Place.both (dirac (Classical.arbitrary A)) (LargeTrees.Rows.coin (4 * t x) (by linarith [t0 x]) (t1 x)))
      fun x => Place.both (dirac (Classical.arbitrary A)) (LargeTrees.Rows.coin (1/(4 * m x * g x)) (one_div_pos.2 (q0 x)).le ((div_le_one (q0 x)).2 (q1 x))))
  let c₁ : X → (I ⊕ (X ⊕ X) → A × Bool) → Prop := fun x ω => (ω (Sum.inr (Sum.inl x))).2 = true
  let c₂ : X → (I ⊕ (X ⊕ X) → A × Bool) → Prop := fun x ω => (ω (Sum.inr (Sum.inr x))).2 = true
  have hbase : ∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F :=
    mean_base P P' fun i f => Place.both_fst (P i) (LargeTrees.Rows.coin 0 le_rfl zero_le_one) f
  have e₁ (x) : mean (product P') (fun ω => ch (c₁ x ω)) = 4 * t x := (mean_coord P' (Sum.inr (Sum.inl x)) fun z => ch (z.2 = true)).trans ((Place.both_snd _ _ fun b => ch (b = true)).trans (coin_mean _ (mul_nonneg (by norm_num) (t0 x)) (t1 x)))
  have e₂ (x) : mean (product P') (fun ω => ch (c₂ x ω)) = 1/(4 * m x * g x) := (mean_coord P' (Sum.inr (Sum.inr x)) fun z => ch (z.2 = true)).trans ((Place.both_snd _ _ fun b => ch (b = true)).trans (coin_mean _ (one_div_pos.2 (q0 x)).le ((div_le_one (q0 x)).2 (q1 x))))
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
  · have h1 := (Depends.mul' (d₀ x) (D₁ x))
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
    · have h2 (y) : mean (product P') (fun ω => 1 - ch (c₁ y ω)) = 1 - 4 * t y := by rw [sub (product P'), constant, e₁]
      rw [prod_congr rfl fun y _ => h2 y, show ∏ y ∈ riv x, (1 - 4 * t y) = g x by rw [hg], show mean (product P) (fun ω => ch (θ x ω)) = m x by rw [hm]]
      have hm0 : m x ≠ 0 := by have := m1 x; intro h; rw [h] at this; norm_num at this
      have hg0 : g x ≠ 0 := by have := g1 x; intro h; rw [h] at this; norm_num at this
      field_simp; ring
    · exact (disjoint_biUnion_left _ _ _).2 fun y _ => by simp
    · refine disjoint_union_right.2 ⟨(disjoint_biUnion_right _ _ _).2 fun y hy => ?_, by simp⟩
      have : y ≠ x := fun e => hr x (e ▸ hy)
      simpa using this
    · rw [disjoint_left]
      intro i hi hi'
      obtain ⟨j, _, rfl⟩ := mem_image.1 hi
      simp at hi'

/-- Categorical law with prescribed masses on `K`; the rest goes to `none`. -/
def cat {K : Type} [Fintype K] (f : K → ℝ) (h0 : ∀ k, 0 ≤ f k) (h1 : ∑ k, f k ≤ 1) : Law (Option K) where
  mass o := o.elim (1 - ∑ k, f k) f
  pos o := by cases o with
    | none => exact sub_nonneg.2 h1
    | some k => exact h0 k
  total := by rw [Fintype.sum_option]; simp

/-- **Allocation.** Positions `z` available on an event `E z` are divided among colours `k` with probability exactly
`a z k`, as soon as the demands at `z` do not exceed the probability of `E z`. One new trial per position. -/
theorem exists_alloc {Z K : Type} [Fintype Z] [DecidableEq Z] [Fintype K] [Nonempty A] (P : I → Law A) (E : Z → (I → A) → Prop) (β : Z → Finset I)
    (hE : ∀ z, Depends (β z) fun ω => ch (E z ω)) (a : Z → K → ℝ) (a0 : ∀ z k, 0 ≤ a z k) (ha : ∀ z, ∑ k, a z k ≤ mean (product P) fun ω => ch (E z ω)) :
    ∃ (P' : I ⊕ Z → Law (A × Option K)) (col : Z → (I ⊕ Z → A × Option K) → Option K),
      (∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F) ∧
      (∀ z ω k, col z ω = some k → E z fun i => (ω (Sum.inl i)).1) ∧
      (∀ z k, Depends ((β z).image Sum.inl ∪ {Sum.inr z}) fun ω => ch (col z ω = some k)) ∧
      ∀ z k, mean (product P') (fun ω => ch (col z ω = some k)) = a z k := by
  obtain ⟨e, he⟩ : ∃ e : Z → ℝ, e = fun z => mean (product P) fun ω => ch (E z ω) := ⟨_, rfl⟩
  have ha (z) : ∑ k, a z k ≤ e z := by rw [he]; exact ha z
  have e0 (z) : 0 ≤ e z := (sum_nonneg fun k _ => a0 z k).trans (ha z)
  have hdiv (z) : ∑ k, a z k / e z ≤ 1 := by rw [← sum_div]; exact div_le_one_of_le₀ (ha z) (e0 z)
  let P' : I ⊕ Z → Law (A × Option K) := Sum.elim (fun i => Place.both (P i) (dirac none))
    fun z => Place.both (dirac (Classical.arbitrary A)) (cat (fun k => a z k / e z) (fun k => div_nonneg (a0 z k) (e0 z)) (hdiv z))
  let col : Z → (I ⊕ Z → A × Option K) → Option K := fun z ω => if E z fun i => (ω (Sum.inl i)).1 then (ω (Sum.inr z)).2 else none
  have hbase : ∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F :=
    mean_base P P' fun i f => Place.both_fst (P i) (dirac none) f
  have hcol (z) (k) (ω) : ch (col z ω = some k) = ch (E z fun i => (ω (Sum.inl i)).1) * ch ((ω (Sum.inr z)).2 = some k) := by
    by_cases h : E z fun i => (ω (Sum.inl i)).1
    · simp only [col, if_pos h, ch_of h, one_mul]
    · simp [col, if_neg h, ch_not h, ch]
  have d₀ (z) : Depends ((β z).image Sum.inl) fun ω : I ⊕ Z → A × Option K => ch (E z fun i => (ω (Sum.inl i)).1) := fun x y h =>
    hE z _ _ fun i hi => by rw [h _ (mem_image_of_mem _ hi)]
  have d₁ (z) (k) : Depends {Sum.inr z} fun ω : I ⊕ Z → A × Option K => ch ((ω (Sum.inr z)).2 = some k) := fun x y h => by
    dsimp only; rw [h _ (mem_singleton_self _)]
  refine ⟨P', col, hbase, fun z ω k h => ?_, fun z k => ?_, fun z k => ?_⟩
  · by_contra hn
    simp only [col, if_neg hn] at h
    exact absurd h (by simp)
  · rw [show (fun ω => ch (col z ω = some k)) = _ from funext (hcol z k)]
    exact Depends.mul' (d₀ z) (d₁ z k)
  · rw [show (fun ω => ch (col z ω = some k)) = _ from funext (hcol z k), Round.mean_mul_indep P' (d₀ z) (d₁ z k) ?_, hbase fun ω => ch (E z ω)]
    · have h2 : mean (product P') (fun ω => ch ((ω (Sum.inr z)).2 = some k)) = a z k / e z := by
        refine (mean_coord P' (Sum.inr z) fun x => ch (x.2 = some k)).trans ((Place.both_snd _ _ fun o => ch (o = some k)).trans ?_)
        unfold mean
        rw [Fintype.sum_option]
        simp [cat, ch]
      rw [h2, show mean (product P) (fun ω => ch (E z ω)) = e z by rw [he]]
      rcases (e0 z).eq_or_lt with h | h
      · have : a z k = 0 := le_antisymm (((single_le_sum (fun k _ => a0 z k) (mem_univ k)).trans (ha z)).trans h.ge) (a0 z k)
        rw [this, ← h]; simp
      · exact mul_div_cancel₀ _ h.ne'
    · rw [disjoint_left]
      intro i hi hi'
      obtain ⟨j, _, rfl⟩ := mem_image.1 hi
      simp at hi'

end LargeTrees.LongChains
