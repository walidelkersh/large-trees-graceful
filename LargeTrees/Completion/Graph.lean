import LargeTrees.Completion.Attach

/-! D.3 §5. Use Dumas's reserve_graph directly. The lifting to the ambient
slot type adapts Graceful/PathFamily.within, Populate.within_image and
Reserve.universal_reserve. The activation and cost calculation adapt
Graceful/Switches.row, activate and Graceful/Populate.Stock.populate. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def within (S A : Finset (Slot n)) : Finset ↥S := univ.filter fun i => i.val ∈ A

def privateSlots {p : ℕ} (t : Fin p → Finset (Slot n))
    (H : Fin p → Slot n → Bag n) (D : Fin p → Bag n) : Bag n :=
  ∑ i, ((∑ w ∈ t i, H i w) + D i)

variable {S A R Q U : Finset (Slot n)} {p b k : ℕ} {m : Mode}

theorem within_image (ha : A ⊆ S) : (within S A).image Subtype.val = A := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hu).2
  intro hi
  exact mem_image.mpr ⟨⟨i,ha hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem within_card (ha : A ⊆ S) : (within S A).card = A.card := by
  rw [← card_image_of_injective _ Subtype.val_injective,within_image ha]

theorem reserve_design (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card)
    (hq : 1 ≤ Q.card) (hb : 2*b ≤ Q.card) :
    let d := R.card + Q.card - b
    ∃ t : Fin d → Finset (Slot n), (∑ i, (t i).card) ≤ 96*d ∧
      (∀ i, t i ⊆ R ∪ Q) ∧
      ∀ B ⊆ Q, B.card = b →
        ∃ f : Fin d → Slot n, Injective f ∧ (∀ i, f i ∈ t i) ∧
          univ.image f = R ∪ (Q \ B) := by
  let V := R ∪ Q
  have hs : R ⊆ V := subset_union_left
  have ht : Q ⊆ V := subset_union_right
  have h₁ : within V R ∪ within V Q = univ := by
    ext i
    simp only [within,mem_union,mem_filter,mem_univ,true_and,iff_true]
    exact mem_union.mp i.property
  have h₂ : Disjoint (within V R) (within V Q) := by
    exact disjoint_left.mpr fun i hi hj => disjoint_left.mp hd
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hg := RandomTree.Reserve.reserve_graph _ _ b h₁ h₂
    (by rwa [within_card hs,within_card ht]) (by rwa [within_card ht]) (by rwa [within_card ht])
  rw [within_card hs,within_card ht] at hg
  obtain ⟨t,he,hm⟩ := hg
  refine ⟨fun i => (t i).image Subtype.val,?_,?_,?_⟩
  · simpa only [card_image_of_injective _ Subtype.val_injective] using he
  · intro i
    exact image_subset_iff.mpr (fun w _ => w.property)
  intro B hB hz
  have hv := hB.trans ht
  obtain ⟨f,hi,hf,hf'⟩ := hm (within V B)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hB (mem_filter.mp hi).2⟩) (by rwa [within_card hv])
  refine ⟨Subtype.val ∘ f,Subtype.val_injective.comp hi,fun i => mem_image_of_mem _ (hf i),?_⟩
  rw [← image_image,hf',image_sdiff _ _ Subtype.val_injective,within_image hv,
    ← h₁,image_union,within_image hs,within_image ht,union_sdiff_distrib,
    sdiff_eq_self_of_disjoint (hd.mono_right hB)]

theorem activate_row {H : Slot n → Bag n} {D : Bag n}
    (h : ∀ w ∈ S, Flexible (H w) (D + unitSlot w)) {w : Slot n} (hw : w ∈ S) :
    Tiled ((∑ j ∈ S, H j) + D + unitSlot w) := by
  rw [← sum_erase_add S H hw,add_assoc,add_assoc]
  apply Tiled.add
  · exact Tiled.sum (fun i hi => (h i (mem_of_mem_erase hi)).1)
  simpa only [add_assoc] using (h w hw).2

theorem activate {t : Fin p → Finset (Slot n)} {H : Fin p → Slot n → Bag n} {D : Fin p → Bag n}
    (h : ∀ i, ∀ w ∈ t i, Flexible (H i w) (D i + unitSlot w))
    {f : Fin p → Slot n} (hin : Injective f) (hf : ∀ i, f i ∈ t i) (hs : univ.image f = S) :
    Tiled (privateSlots t H D + bag S) := by
  rw [privateSlots,bag,← hs,sum_image (fun _ _ _ _ he => hin he),← sum_add_distrib]
  exact Tiled.sum (fun i _ => activate_row (h i) (hf i))

theorem Stock.populate (h : Stock U m k) {j : Part} (hj : live m j) (t : Fin p → Finset (Slot n))
    (hf : ∀ i, ∀ w ∈ t i, w ∈ U ∧ part w = j) :
    Make U k (13*p + 2548*(∑ i, (t i).card)) (fun A =>
      ∃ (H : Fin p → Slot n → Bag n) (D : Fin p → Bag n),
        (∀ i, ∀ w ∈ t i, Flexible (H i w) (D i + unitSlot w)) ∧ A = privateSlots t H D) := by
  have h₁ := make_sum (@univ (Fin p) _) (fun _ => 13) (fun _ => Supports U m j)
    (fun _ _ => h.left j hj)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm p 13] at h₁
  apply h₁.seq
  rintro _ ⟨D,hD,rfl⟩
  let P := fun i w A => Flexible A (D i + unitSlot w)
  have h₂ (i : Fin p) (_ : i ∈ (univ : Finset (Fin p))) :=
    make_sum (t i) (fun _ => 2548) (P i) (fun w hw =>
      h.attach (hD i (mem_univ _) _ (hf i w hw).1 (hf i w hw).2))
  have h₃ := make_sum univ _ _ h₂
  simp only [sum_const,smul_eq_mul,mul_comm _ 2548,← mul_sum] at h₃
  refine h₃.map fun _ ⟨A, hA, e⟩ => ?_
  choose H flex total using fun i => hA i (mem_univ i)
  refine ⟨H, D, flex, ?_⟩
  simp only [privateSlots, sum_add_distrib, e, total, add_comm]

theorem Stock.one_part (h : Stock U m k) {j : Part} (hj : live m j)
    (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card) (hq : 1 ≤ Q.card) (hb : 2*b ≤ Q.card)
    (hf : ∀ w ∈ R ∪ Q, w ∈ U ∧ part w = j) :
    Make U k (244621*(R.card+Q.card)) (fun A => CanOmit (A + bag R) Q b) := by
  obtain ⟨t,he,hs,hm⟩ := reserve_design hd hr hq hb
  have hg := h.populate hj t (fun i w hw => hf _ (hs i hw))
  apply (hg.weaken (l:=244621*(R.card+Q.card)) (by omega)).map
  rintro _ ⟨H,D,hHD,rfl⟩ B hB hc
  obtain ⟨f,hi,hf',hs'⟩ := hm B hB hc
  rw [add_assoc,← bag_of_disjoint (hd.mono_right sdiff_subset)]
  exact activate hHD hi hf' hs'

end LargeTrees.Completion
