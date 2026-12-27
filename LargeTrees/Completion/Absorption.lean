import LargeTrees.Completion.Allocate

/-! D.3 §5. Absorption after marking. Adapted from Dumas
Graceful/Absorption, ready_of_parts and absorb. Unlike a single
fixed ratio, the class inventory needs the integral supplement. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def CanOmit (H : Bag n) (Q : Finset (Slot n)) (b : ℕ) : Prop :=
  ∀ B ⊆ Q, B.card = b → Tiled (H + bag (Q \ B))

def Ready (H : Bag n) (Q : Finset (Slot n)) (m : Mode) (L : ℕ) : Prop :=
  ∀ B ⊆ Q, profile B = budget m L → Tiled (H + bag (Q \ B))

def Companion (s : Slot n) (X : Finset (Slot n)) : Prop :=
  X.card = 13 ∧ s ∉ X ∧ Tiled (unitSlot s + bag X)
def Typed (t : Form) (X : Finset (Slot n)) : Prop :=
  profile X = typeVec t ∧ Tiled (bag X)

structure Available (U Q : Finset (Slot n)) (m : Mode) (L : ℕ) : Prop where
  through : ∀ s ∈ U, Supply Q (128*L) (Companion s)
  typed : ∀ t, active m t → Supply Q (128*L) (Typed t)

variable {m : Mode} {L : ℕ} {U Q W B X : Finset (Slot n)} {H : Bag n}

theorem ready_of_parts {A : Part → Bag n}
    (h : ∀ j, CanOmit (A j) (group Q j) (budget m L j)) :
    Ready (∑ j, A j) Q m L := by
  intro B hb hc
  rw [← bag_groups (Q \ B),← sum_add_distrib]
  apply Tiled.sum
  intro j _
  have he : group (Q \ B) j = group Q j \ group B j := by
    ext v
    simp only [group,mem_filter,mem_sdiff]
    tauto
  rw [he]
  apply h j _ _ (congrFun hc j)
  exact filter_subset_filter _ hb

theorem Typed.card {t : Form} (h : Typed t X) : X.card = 14 := by
  rw [← total_profile,h.1,type_total]

theorem Available.spend (ha : Available U Q m L) (hw : W ⊆ U) :
    Make Q (128*L) (W.card*13) (fun D => Tiled (bag W + D)) := by
  have hg := make_uniform (k:=13) W (fun s D => Tiled (unitSlot s + D))
    (fun i hi => (ha.through i (hw hi)).make fun _ _ h => ⟨h.1.le,h.2.2⟩)
  apply hg.map
  rintro _ ⟨f,hf,rfl⟩
  rw [bag,← sum_add_distrib]
  exact Tiled.sum hf

theorem Available.pad (ha : Available U Q m L) (h : Balanced (profile B))
    (hs : Supported m (profile B)) (hl : 7*rows (profile B) ≤ L) :
    Make Q (128*L) (112*L)
      (fun D => Tiled D ∧ profile B + inventory D = budget m L) := by
  obtain ⟨S,hk,ht,hb⟩ := supplement_jobs h hs hl
  have hg := make_uniform (k:=14) S
    (fun i D => inventory D = typeVec i.1 ∧ Tiled D)
    (fun i hi => (ha.typed i.1 (ht i hi)).make fun _ _ hx =>
      ⟨hx.card.le, (inventory_bag _).trans hx.1, hx.2⟩)
  apply (hg.weaken (l:=112*L) (by omega)).map
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨Tiled.sum (fun i hi => (hf i hi).2), ?_⟩
  rw [inventory_sum, sum_congr (s₂:=S) rfl (fun i hi => (hf i hi).1)]
  exact hb

theorem Available.raise (ha : Available U Q m L) (h : Balanced (profile B))
    (hs : Supported m (profile Q)) (hb : B ⊆ Q) (hk : B.card ≤ 2*L) :
    ∃ C ⊆ Q, profile C = budget m L ∧ ∀ A : Bag n, Tiled (A + bag B) → Tiled (A + bag C) := by
  have hsize := h.total
  rw [total_profile] at hsize
  obtain ⟨Y,-,hf,ht,he⟩ := ha.pad h (hs.mono (profile_mono hb)) (by omega) B (by omega)
  rw [inventory_bag] at he
  refine ⟨B ∪ Y, union_subset hb hf.1, (profile_union hf.2).trans he, ?_⟩
  intro A hA
  rw [bag_of_disjoint hf.2,← add_assoc]
  exact hA.add ht

theorem Ready.absorb (hr : Ready H Q m L) (ha : Available U Q m L) (hs : Supported m (profile Q))
    (hw : W ⊆ U) (h : Balanced (profile W)) (hl : 7*W.card ≤ L) :
    Tiled (bag W + (H + bag Q)) := by
  obtain ⟨B,hb,hf,ht⟩ := ha.spend hw ∅ (by rw [card_empty]; omega)
  have hB : Balanced (profile B) := by
    apply ht.remainder _ h
    rw [inventory_add,inventory_bag,inventory_bag,add_comm]
  obtain ⟨C,hc,he,hT⟩ := ha.raise hB hs hf.1 (by omega)
  have h₁ := hT _ ht
  have h₂ := hr C hc he
  rw [← bag_sdiff_add hc]
  convert h₁.add h₂ using 1
  ac_rfl

theorem Ready.tiled (hr : Ready H Q m L) (ha : Available U Q m L) (hs : Supported m (profile Q)) :
    Tiled (H + bag Q) := by
  have h : Balanced (profile (∅ : Finset (Slot n))) := by
    constructor <;> simp [rows,profile,group]
  simpa [bag] using hr.absorb ha hs (empty_subset _) h (by simp)

theorem balanced_remove {V : Finset (Slot n)} (hv : V ⊆ U) (hb : Balanced (profile U)) (ht : Tiled (bag V)) :
    Balanced (profile (U \ V)) := by
  have h := ht.inventory_balanced
  rw [inventory_bag] at h
  exact Balanced.cancel (by rw [profile_sdiff_add hv]; exact hb) h

theorem Ready.finish {V : Finset (Slot n)} (hr : V ⊆ U) (hv : Balanced (profile U))
    (he : bag V = H + bag Q) (hd : Ready H Q m L)
    (ha : Available U Q m L) (hs : Supported m (profile Q))
    (hw : W ⊆ U \ V) (hl : 7*W.card ≤ L) (ht : Tiled (bag ((U \ V) \ W))) :
    Tiled (bag U) := by
  have hv' : Tiled (bag V) := he.symm ▸ hd.tiled ha hs
  have hb := balanced_remove hr hv hv'
  have hW : Balanced (profile W) := by
    have hh := ht.inventory_balanced
    rw [inventory_bag] at hh
    refine Balanced.cancel ?_ hh
    rw [add_comm,profile_sdiff_add hw]
    exact hb
  have h := hd.absorb ha hs (hw.trans sdiff_subset) hW hl
  rw [← bag_sdiff_add hr,← bag_sdiff_add hw,he,add_assoc]
  exact ht.add h

end LargeTrees.Completion
