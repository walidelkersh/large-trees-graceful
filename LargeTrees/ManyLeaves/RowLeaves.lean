import LargeTrees.ManyLeaves.Modular
import LargeTrees.ManyLeaves.Rows

/-!
# Class 2, large sites: the leaves of the rows

`Ar`, `Al`: positions used by the core as ranks and as lengths. **`fill_all`**: leaves at the sites of the batches whose ranks are
the cells of the rows `X` outside `Ar` and whose lengths are the cells outside `Al`, each once.
-/

open Finset

namespace LargeTrees.ManyLeaves

theorem fill_ranks : ∀ a b c d : Bool, a.toNat + b.toNat = c.toNat + d.toNat →
    (((fill a b c d).map fun l => l.2.1 : List (Fin 14)) : Multiset (Fin 14)) =
        (univ.filter fun i : Fin 14 => ¬ ((i = 0 ∧ a = true) ∨ (i = 1 ∧ b = true))).val ∧
      (((fill a b c d).map fun l => l.2.2 : List (Fin 14)) : Multiset (Fin 14)) =
        (univ.filter fun i : Fin 14 => ¬ ((i = 0 ∧ c = true) ∨ (i = 1 ∧ d = true))).val := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide

namespace RowData

variable {L₁ q : ℕ} {D : RowData L₁ q}

/-- The core meets the row `x` only as expected. -/
def Clean (D : RowData L₁ q) (Ar Al : Finset ℤ) (x : ℤ) : Prop :=
  (D.Ref x → (∀ i, i ≠ 0 → i ≠ 1 → D.cl x i ∉ Ar ∧ D.cl x i ∉ Al) ∧
    (if x ∈ Ar then 1 else 0) + (if D.P - x ∈ Ar then 1 else 0) = (if x ∈ Al then 1 else 0) + if D.P - x ∈ Al then 1 else 0) ∧
  (D.Pr x ∨ D.Sur x → ∀ y, D.Cell x y → y ∉ Ar ∧ y ∉ Al)

/-- The sites of the row `x`. -/
def SiteOf (D : RowData L₁ q) (x l : ℤ) : Prop :=
  (D.Ref x ∧ ∃ j, l = site7 D.P (D.t x (D.k x)) (D.s₁ x (D.k x)) (D.s₂ x (D.k x)) (D.ψ x (D.k x)) j) ∨
  (D.Pr x ∧ l = D.P - D.σ (D.k x)) ∨
  (D.Sur x ∧ (l = D.P - D.s (D.k x) ∨ l = D.p (D.k x) ∨ l = D.P - (D.s (D.k x) + (q - 1) * D.p (D.k x))))

/-- Cells of a row as a finite set. -/
theorem Ok.exists_cells (h : D.Ok) (x : ℤ) : ∃ S : Finset ℤ, (∀ y, y ∈ S ↔ D.Cell x y) ∧ S.card ≤ 14 + (q + 1) := by
  classical
  by_cases h1 : D.Ref x
  · have n2 : ¬ D.Pr x := fun h2 => by
      rcases h2 with h2 | h2
      · exact h2.2 ⟨x, h1.2, 0, by norm_num, by simp⟩
      · exact disjoint_left.1 h.disj h1.1 h2.1
    have n3 : ¬ D.Sur x := fun h2 => disjoint_left.1 h.disj h1.1 h2.1
    refine ⟨univ.image (D.cl x), fun y => ?_, card_image_le.trans (by simp)⟩
    simp only [Cell, h1, n2, n3, mem_image, mem_univ, true_and, false_and, or_false]
    exact ⟨fun ⟨i, e⟩ => ⟨i, e.symm⟩, fun ⟨i, e⟩ => ⟨i, e.symm⟩⟩
  by_cases h2 : D.Pr x
  · have n3 : ¬ D.Sur x := fun h3 => by
      rcases h2 with h2 | h2
      · exact disjoint_left.1 h.disj h2.1 h3.1
      · exact h2.2.1 h3.2.2
    refine ⟨{x, D.P - D.σ (D.k x) - x}, fun y => ?_, card_le_two.trans (by omega)⟩
    simp only [Cell, h1, h2, n3, mem_insert, mem_singleton, true_and, false_and, or_false, false_or]
  by_cases h3 : D.Sur x
  · refine ⟨insert x ((range q).image (D.tp x)), fun y => ?_, (card_insert_le _ _).trans (by
      have := card_image_le (s := range q) (f := D.tp x); rw [card_range] at this; omega)⟩
    simp only [Cell, h1, h2, h3, mem_insert, mem_image, mem_range, true_and, false_and, false_or]
    exact or_congr Iff.rfl ⟨fun ⟨i, a, e⟩ => ⟨i, a, e.symm⟩, fun ⟨i, a, e⟩ => ⟨i, a, e.symm⟩⟩
  · exact ⟨∅, fun y => by simp [Cell, h1, h2, h3], by simp⟩

theorem Ok.cl_inj (h : D.Ok) {x : ℤ} (hx : D.Far x) (hr : D.Ref x) : Function.Injective (D.cl x) := fun i i' e => by
  obtain ⟨f1, f2⟩ := h.far x hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.p7 _ hr.2 (D.k x)
  have hl : lo i = lo i' := by
    have b := abs_le.1 (oo_le a1 a2 a3 a4 i); have b' := abs_le.1 (oo_le a1 a2 a3 a4 i')
    rw [Ok.cl_eq, Ok.cl_eq] at e
    split_ifs at e with h1 h2 h2
    · rw [h1, h2]
    · linarith [b.2, b'.2]
    · linarith [b.2, b'.2]
    · rw [Bool.not_eq_true] at h1 h2; rw [h1, h2]
  have h1 := h.cl_res hr i
  have h2 := h.cl_res hr i'
  rw [← e, ← hl, h1] at h2
  exact jj_inj i i' hl (h.τ2 _ hr.2 _ hr.2 _ _ (jj_le i) (jj_le i') h2).2

/-- Leaves of one row. -/
theorem Ok.row (h : D.Ok) {Ar Al : Finset ℤ} {x : ℤ} (hx : D.Far x) (hc : D.Clean Ar Al x) {S : Finset ℤ} (hS : ∀ y, y ∈ S ↔ D.Cell x y) :
    ∃ g : ℤ → ℤ, (S \ Ar).val.map (fun y => |y - g y|) = (S \ Al).val ∧ ∀ y ∈ S \ Ar, D.SiteOf x (g y) := by
  classical
  obtain ⟨f1, f2⟩ := h.far x hx
  have sd : ∀ A : Finset ℤ, (∀ y, D.Cell x y → y ∉ A) → S \ A = S := fun A hA =>
    sdiff_eq_self_of_disjoint (disjoint_left.2 fun y hy => hA y ((hS y).1 hy))
  by_cases h1 : D.Ref x
  · obtain ⟨c1, c2⟩ := hc.1 h1
    have hinj := h.cl_inj hx h1
    obtain ⟨p1, p2, p3, p4, p5⟩ := h.p7 _ h1.2 (D.k x)
    have e0 : D.cl x 0 = x := rfl
    have e1 : D.cl x 1 = D.P - x := rfl
    have hcount : (decide (x ∈ Ar)).toNat + (decide (D.P - x ∈ Ar)).toNat = (decide (x ∈ Al)).toNat + (decide (D.P - x ∈ Al)).toNat := by
      split_ifs at c2 with a b c d b c d <;> simp_all
    obtain ⟨r1, r2⟩ := fill_ranks _ _ _ _ hcount
    obtain ⟨F, hF⟩ : ∃ F, F = fill (decide (x ∈ Ar)) (decide (D.P - x ∈ Ar)) (decide (x ∈ Al)) (decide (D.P - x ∈ Al)) := ⟨_, rfl⟩
    rw [← hF] at r1 r2
    have n2 : ¬ D.Pr x := fun h2 => by
      rcases h2 with h2 | h2
      · exact h2.2 ⟨x, h1.2, 0, by norm_num, by simp⟩
      · exact disjoint_left.1 h.disj h1.1 h2.1
    have n3 : ¬ D.Sur x := fun h2 => disjoint_left.1 h.disj h1.1 h2.1
    have hSi : S = univ.image (D.cl x) := by
      ext y; rw [hS]
      simp only [Cell, h1, n2, n3, mem_image, mem_univ, true_and, false_and, or_false]
      exact ⟨fun ⟨i, e⟩ => ⟨i, e.symm⟩, fun ⟨i, e⟩ => ⟨i, e.symm⟩⟩
    -- the free columns
    have fr : ∀ A : Finset ℤ, (∀ i, i ≠ 0 → i ≠ 1 → D.cl x i ∉ A) → (S \ A).val =
        (univ.filter fun i : Fin 14 => ¬ ((i = 0 ∧ decide (x ∈ A) = true) ∨ (i = 1 ∧ decide (D.P - x ∈ A) = true))).val.map (D.cl x) := by
      intro A hA
      rw [← image_val_of_injOn hinj.injOn]
      congr 1
      ext y
      rw [mem_sdiff, hSi, mem_image, mem_image]
      constructor
      · rintro ⟨⟨i, -, rfl⟩, h2⟩
        refine ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        rintro (⟨rfl, h3⟩ | ⟨rfl, h3⟩)
        · exact h2 (e0 ▸ of_decide_eq_true h3)
        · exact h2 (e1 ▸ of_decide_eq_true h3)
      · rintro ⟨i, hi, rfl⟩
        have h2 := (mem_filter.1 hi).2
        refine ⟨⟨i, mem_univ _, rfl⟩, fun h3 => ?_⟩
        by_cases i0 : i = 0
        · exact h2 (Or.inl ⟨i0, decide_eq_true (by rw [i0, e0] at h3; exact h3)⟩)
        by_cases i1 : i = 1
        · exact h2 (Or.inr ⟨i1, decide_eq_true (by rw [i1, e1] at h3; exact h3)⟩)
        · exact hA i i0 i1 h3
    have hnd : (F.map fun l => l.2.1).Nodup := by rw [← Multiset.coe_nodup, r1]; exact nodup _
    obtain ⟨g, hg⟩ : ∃ g : ℤ → ℤ, ∀ l ∈ F, g (D.cl x l.2.1) = site7 D.P (D.t x (D.k x)) (D.s₁ x (D.k x)) (D.s₂ x (D.k x)) (D.ψ x (D.k x)) l.1 := by
      obtain ⟨g, hg⟩ := exists_factor F.toFinset (fun l => D.cl x l.2.1) (fun l => site7 D.P (D.t x (D.k x)) (D.s₁ x (D.k x)) (D.s₂ x (D.k x)) (D.ψ x (D.k x)) l.1)
        (fun l hl l' hl' e => List.inj_on_of_nodup_map hnd (List.mem_toFinset.1 hl) (List.mem_toFinset.1 hl') (hinj e))
      exact ⟨g, fun l hl => hg l (List.mem_toFinset.2 hl)⟩
    have hlen : ∀ l ∈ F, |D.cl x l.2.1 - g (D.cl x l.2.1)| = D.cl x l.2.2 := fun l hl => by
      rw [hg l hl]
      exact leaf7_len p1 p2 p3 p4 (by linarith) (by linarith) l (fill_sub _ _ _ _ l (hF ▸ hl))
    refine ⟨g, ?_, fun y hy => ?_⟩
    · rw [fr Ar fun i a b => (c1 i a b).1, fr Al fun i a b => (c1 i a b).2, ← r1, ← r2, Multiset.map_map, Multiset.map_coe,
        Multiset.map_coe, List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun l hl => hlen l hl)
    · rw [← mem_val, fr Ar fun i a b => (c1 i a b).1, ← r1, Multiset.map_coe, Multiset.mem_coe, List.map_map] at hy
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      exact Or.inl ⟨h1, l.1, hg l hl⟩
  by_cases h2 : D.Pr x
  · have n3 : ¬ D.Sur x := fun h3 => by
      rcases h2 with h2 | h2
      · exact disjoint_left.1 h.disj h2.1 h3.1
      · exact h2.2.1 h3.2.2
    have hc2 := hc.2 (Or.inl h2)
    obtain ⟨a1, a2, a3, a4⟩ := h.p3 (D.k x)
    have a5 : (0:ℤ) ≤ q * D.p (D.k x) := by positivity
    have hne : x ≠ D.P - D.σ (D.k x) - x := by intro e; linarith
    have hSi : S = {x, D.P - D.σ (D.k x) - x} := by
      ext y; rw [hS]; simp only [Cell, h1, h2, n3, mem_insert, mem_singleton, true_and, false_and, or_false, false_or]
    rw [sd Ar fun y hy => (hc2 y hy).1, sd Al fun y hy => (hc2 y hy).2]
    refine ⟨fun _ => D.P - D.σ (D.k x), ?_, fun y _ => Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    rw [hSi, insert_val_of_not_mem (by rwa [mem_singleton]), singleton_val, Multiset.map_cons, Multiset.map_singleton,
      show |x - (D.P - D.σ (D.k x))| = D.P - D.σ (D.k x) - x by rw [abs_of_neg (by linarith)]; ring,
      show |D.P - D.σ (D.k x) - x - (D.P - D.σ (D.k x))| = x by rw [abs_of_neg (by linarith)]; ring]
    exact Multiset.pair_comm _ _
  by_cases h3 : D.Sur x
  · have hc2 := hc.2 (Or.inr h3)
    obtain ⟨a1, a2, a3, a4⟩ := h.p3 (D.k x)
    have hq := h.hq
    have a5 : (0:ℤ) ≤ q * D.p (D.k x) := by positivity
    have G0 : 0 < D.G := by linarith
    have tb : ∀ i < q, 2 * D.tp x i > D.P := fun i hi => by have := h.top_le (D.k x) hi; unfold tp; linarith
    have tinj : ∀ i i', D.tp x i = D.tp x i' → i = i' := fun i i' e => by
      unfold tp at e
      have : (i : ℤ) * D.p (D.k x) = i' * D.p (D.k x) := by linarith
      exact_mod_cast mul_right_cancel₀ a3.ne' this
    have hSi : S = insert x ((range q).image (D.tp x)) := by
      ext y; rw [hS]; simp only [Cell, h1, h2, h3, mem_insert, mem_image, mem_range, true_and, false_and, false_or]
      exact or_congr Iff.rfl ⟨fun ⟨i, a, e⟩ => ⟨i, a, e.symm⟩, fun ⟨i, a, e⟩ => ⟨i, a, e.symm⟩⟩
    have hxn : x ∉ (range q).image (D.tp x) := fun h' => by
      obtain ⟨i, hi, e⟩ := mem_image.1 h'
      have := tb i (mem_range.1 hi); linarith
    rw [sd Ar fun y hy => (hc2 y hy).1, sd Al fun y hy => (hc2 y hy).2]
    obtain ⟨g, g1, g2, g3⟩ : ∃ g : ℤ → ℤ, g x = D.P - D.s (D.k x) ∧ (∀ i, i + 1 < q → g (D.tp x i) = D.p (D.k x)) ∧
        g (D.tp x (q - 1)) = D.P - (D.s (D.k x) + (q - 1) * D.p (D.k x)) := by
      refine ⟨fun y => if y = x then D.P - D.s (D.k x) else if y = D.tp x (q - 1) then D.P - (D.s (D.k x) + (q - 1) * D.p (D.k x))
        else D.p (D.k x), if_pos rfl, fun i hi => ?_, ?_⟩
      · simp only
        rw [if_neg (fun e => by have := tb i (by omega); linarith), if_neg fun e => by have := tinj _ _ e; omega]
      · simp only
        rw [if_neg (fun e => by have := tb (q - 1) (by omega); linarith), if_pos trivial]
    refine ⟨g, ?_, fun y hy => Or.inr (Or.inr ⟨h3, ?_⟩)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel] at g3
      rw [hSi, insert_val_of_not_mem hxn, image_val_of_injOn fun i _ i' _ e => tinj i i' e, range_val, Multiset.map_cons, g1,
        Multiset.map_map, show |x - (D.P - D.s (D.k x))| = D.tp x 0 by unfold tp; rw [abs_of_neg (by linarith)]; push_cast; ring]
      have hl : |D.tp x m - g (D.tp x m)| = x := by
        rw [g3]; unfold tp; push_cast; rw [abs_of_neg (by linarith)]; ring
      have hm : (Multiset.range m).map ((fun y => |y - g y|) ∘ D.tp x) = (Multiset.range m).map fun i => D.tp x (i + 1) :=
        Multiset.map_congr rfl fun i hi => by
          have hi := Multiset.mem_range.1 hi
          have h4 := h.top_le (D.k x) (show i + 1 < m + 1 by omega)
          simp only [Function.comp_apply]
          rw [g2 i (by omega)]
          have h5 : D.tp x i - D.p (D.k x) = D.tp x (i + 1) := by unfold tp; push_cast; ring
          rw [h5, abs_of_pos (by have := tb (i + 1) (by omega); linarith)]
      rw [Multiset.range_succ, Multiset.map_cons, Multiset.map_cons, hm, Function.comp_apply, hl]
      have h6 : (Multiset.range (m + 1)).map (D.tp x) = D.tp x 0 ::ₘ (Multiset.range m).map fun i => D.tp x (i + 1) := by
        rw [← Multiset.coe_range, ← Multiset.coe_range, List.range_succ_eq_map, Multiset.map_coe, List.map_cons, List.map_map]
        rfl
      rw [← Multiset.map_cons, ← Multiset.range_succ, h6, Multiset.cons_swap]
    · rw [hSi, mem_insert, mem_image] at hy
      rcases hy with rfl | ⟨i, hi, rfl⟩
      · exact Or.inl g1
      · by_cases h4 : i + 1 < q
        · exact Or.inr (Or.inl (g2 i h4))
        · obtain rfl : i = q - 1 := by have := mem_range.1 hi; omega
          exact Or.inr (Or.inr g3)
  · have : S = ∅ := by ext y; rw [hS]; simp [Cell, h1, h2, h3]
    subst this
    exact ⟨fun _ => 0, by simp, by simp⟩

/-- **All rows together.** -/
theorem Ok.fill_all (h : D.Ok) (Ar Al X : Finset ℤ) (hX : ∀ x ∈ X, D.Far x ∧ D.Clean Ar Al x) :
    ∃ (U : Finset ℤ) (g : ℤ → ℤ), (∀ y, y ∈ U ↔ ∃ x ∈ X, D.Cell x y) ∧ (U \ Ar).val.map (fun y => |y - g y|) = (U \ Al).val ∧
      ∀ y ∈ U \ Ar, ∃ x ∈ X, D.Cell x y ∧ D.SiteOf x (g y) := by
  classical
  choose S hS using fun x => h.exists_cells x
  have hr : ∀ x ∈ X, ∃ g : ℤ → ℤ, (S x \ Ar).val.map (fun y => |y - g y|) = (S x \ Al).val ∧ ∀ y ∈ S x \ Ar, D.SiteOf x (g y) :=
    fun x hx => h.row (hX x hx).1 (hX x hx).2 (hS x).1
  choose! g hg1 hg2 using hr
  obtain ⟨r, hr⟩ : ∃ r : ℤ → ℤ, ∀ x ∈ X, ∀ y, D.Cell x y → r y = x := by
    refine ⟨fun y => if e : ∃ x ∈ X, D.Cell x y then e.choose else 0, fun x hx y hy => ?_⟩
    have e : ∃ x ∈ X, D.Cell x y := ⟨x, hx, hy⟩
    simp only [dif_pos e]
    exact h.cell_inj (hX _ e.choose_spec.1).1 (hX x hx).1 e.choose_spec.2 hy
  have mU : ∀ y, y ∈ X.biUnion S ↔ ∃ x ∈ X, D.Cell x y := fun y => by
    rw [mem_biUnion]; exact exists_congr fun x => and_congr_right fun _ => (hS x).1 y
  have hd : ∀ A : Finset ℤ, (X : Set ℤ).PairwiseDisjoint fun x => S x \ A := fun A x hx x' hx' hne =>
    disjoint_left.2 fun y hy hy' => hne (h.cell_inj (hX x hx).1 (hX x' hx').1 (((hS x).1 y).1 (mem_sdiff.1 hy).1)
      (((hS x').1 y).1 (mem_sdiff.1 hy').1))
  have hb : ∀ A : Finset ℤ, X.biUnion S \ A = X.biUnion fun x => S x \ A := fun A => by
    ext y; simp only [mem_sdiff, mem_biUnion]; tauto
  refine ⟨X.biUnion S, fun y => g (r y) y, mU, ?_, fun y hy => ?_⟩
  · rw [val_map_sum, ← Multiset.map_id (X.biUnion S \ Al).val, val_map_sum, hb, hb, sum_biUnion (hd _), sum_biUnion (hd _)]
    refine sum_congr rfl fun x hx => ?_
    rw [← val_map_sum, ← val_map_sum, Multiset.map_id, ← hg1 x hx]
    exact Multiset.map_congr rfl fun y hy => by simp only; rw [hr x hx y (((hS x).1 y).1 (mem_sdiff.1 (mem_def.2 hy)).1)]
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
    obtain ⟨x, hx, h3⟩ := (mU y).1 h1
    refine ⟨x, hx, h3, ?_⟩
    simp only; rw [hr x hx y h3]
    exact hg2 x hx y (mem_sdiff.2 ⟨((hS x).1 y).2 h3, h2⟩)

end RowData

end LargeTrees.ManyLeaves
