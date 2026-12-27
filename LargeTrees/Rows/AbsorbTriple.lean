import LargeTrees.Rows.GadgetUse
import LargeTrees.Rows.Keep

/-!
# An allowed choice absorbs its triple
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m l : ℕ} {u : C → Fin (m+1)}

omit [Fintype C] in
theorem pc_inj : Injective (pc : C → Md C m) := Sum.inl_injective
omit [Fintype C] in
theorem lb_inj : Injective (lb : Fin (m+1) → Md C m) := fun _ _ h => Sum.inl_injective (Sum.inr_injective h)
omit [Fintype C] in
theorem ln_inj : Injective (ln : Fin (m+1) → Md C m) := fun _ _ h => Sum.inr_injective (Sum.inr_injective h)

omit [Fintype C] in
/-- The inside of a path without repetitions. -/
theorem pobj_val {s : Fin (m+1)} {e : Fin l → C} (hc : Injective e)
    (hl : ∀ i j : Fin l, 1 ≤ i.val → 1 ≤ j.val → lab u s e i = lab u s e j → i = j)
    (hd : ∀ i j : Fin l, dst (lab u s e i) (u (e i)) = dst (lab u s e j) (u (e j)) → i = j) : (pobj u s e).val = ins u s e := by
  have h1 : (univ.filter fun j : Fin l => 1 ≤ j.val).image (fun j : Fin l => (lb (lab u s e j) : Md C m)) =
      (Ico 1 l).image fun j => lb (lab u s e j) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, ⟨hj, j.2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩; exact ⟨⟨j, hj'⟩, hj, rfl⟩
  have d1 : Disjoint (univ.image (fun j : Fin l => (pc (e j) : Md C m))) (univ.image (fun j : Fin l => ln (dst (lab u s e j) (u (e j))))) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j', _, h⟩ := mem_image.1 hx'
    simp [pc, ln] at h
  have d2 : Disjoint (univ.image (fun j : Fin l => (pc (e j) : Md C m)) ∪ univ.image (fun j : Fin l => ln (dst (lab u s e j) (u (e j)))))
      ((Ico 1 l).image fun j => lb (lab u s e j)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j', _, h⟩ := mem_image.1 hx'
    rcases mem_union.1 hx with hx | hx <;> obtain ⟨j, _, rfl⟩ := mem_image.1 hx <;> simp [pc, ln, lb] at h
  unfold pobj ins
  rw [h1, val_union d2, val_union d1, image_val_sum (fun i _ j _ h => hc (pc_inj h)), image_val_sum (fun i _ j _ h => hd i j (ln_inj h)),
    image_val_sum (fun i hi j hj h => ?_), sum_add_distrib]
  obtain ⟨a1, a2⟩ := mem_Ico.1 (mem_coe.1 hi)
  obtain ⟨b1, b2⟩ := mem_Ico.1 (mem_coe.1 hj)
  exact congrArg Fin.val (hl ⟨i, a2⟩ ⟨j, b2⟩ a1 b1 (lb_inj h))

omit [Fintype C] in
/-- Combine two paths and the outer objects. -/
theorem sob_val {y : Fin (m+1)} {x₀ : Fin (m+1) → Fin (m+1)} {w : C → Fin (m+1) → Fin (m+1)} {x₂ : C → Fin (m+1)} {x : Cho C m l}
    (h1 : (pobj u y x.2.2.1).val = ins u y x.2.2.1) (h2 : (pobj u (x₂ x.2.1) x.2.2.2).val = ins u (x₂ x.2.1) x.2.2.2)
    (hd : Disjoint (pobj u y x.2.2.1) (pobj u (x₂ x.2.1) x.2.2.2))
    (ho : Disjoint ({pc x.2.1, ln x.1, lb (x₀ x.1), lb (w x.2.1 x.1), lb (x₂ x.2.1)} : Finset (Md C m)) (pobj u y x.2.2.1 ∪ pobj u (x₂ x.2.1) x.2.2.2))
    (n1 : x₀ x.1 ≠ w x.2.1 x.1) (n2 : x₀ x.1 ≠ x₂ x.2.1) (n3 : w x.2.1 x.1 ≠ x₂ x.2.1) :
    (sob u y x₀ w x₂ x).val = ins u y x.2.2.1 + ins u (x₂ x.2.1) x.2.2.2 +
      ({pc x.2.1} + {ln x.1} + {lb (x₀ x.1)} + {lb (w x.2.1 x.1)} + {lb (x₂ x.2.1)}) := by
  unfold sob
  rw [val_union ho, val_union hd, h1, h2, add_comm]
  congr 1
  have h3 : ({pc x.2.1, ln x.1, lb (x₀ x.1), lb (w x.2.1 x.1), lb (x₂ x.2.1)} : Finset (Md C m)) =
      {pc x.2.1} ∪ {ln x.1} ∪ {lb (x₀ x.1)} ∪ {lb (w x.2.1 x.1)} ∪ {lb (x₂ x.2.1)} := by
    ext v; simp only [mem_insert, mem_singleton, mem_union]; tauto
  rw [h3, val_union, val_union, val_union, val_union]
  · rfl
  all_goals
    simp only [disjoint_singleton_right, mem_union, mem_singleton]
    simp [pc, ln, lb, n1, n2, n3, n1.symm, n2.symm, n3.symm]

end LargeTrees.Rows
