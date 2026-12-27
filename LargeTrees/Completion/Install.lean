import LargeTrees.Completion.Graph

/-! D.3 §5, simultaneous installation on all live classes.
Adapted from Dumas Graceful/Installed.ready and install. Absent pair
parities have zero quota, so we allocate no graph to them. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

structure Sizes (U R Q : Finset (Slot n)) (m : Mode) (L : ℕ) : Prop where
  disjoint : Disjoint R Q
  inside : R ∪ Q ⊆ U
  support : Supported m (profile U)
  ratio : ∀ j, 2*profile Q j ≤ profile R j
  pos : ∀ j, live m j → 1 ≤ profile Q j
  quota_le : ∀ j, 2*budget m L j ≤ profile Q j

structure Reserve (U V : Finset (Slot n)) (L : ℕ) : Prop where
  inside : V ⊆ U
  tiled : Tiled (bag V)
  finish : ∀ W ⊆ U \ V, 7*W.card ≤ L →
    Tiled (bag ((U \ V) \ W)) → Tiled (bag U)

def Almost (X : Finset (Slot n)) (L : ℕ) :=
  ∃ W ⊆ X, 7*W.card ≤ L ∧ Tiled (bag (X \ W))

variable {U V R Q : Finset (Slot n)} {k L : ℕ} {m : Mode}

theorem Stock.one_group (h : Stock U m k) (hs : Sizes U R Q m L) (j : Part) :
    Make U k (244621*(profile R j + profile Q j))
      (fun A => CanOmit (A + bag (group R j)) (group Q j) (budget m L j)) := by
  by_cases hj : live m j
  · apply h.one_part hj (hs.disjoint.mono (filter_subset _ _) (filter_subset _ _))
      (hs.ratio j) (hs.pos j hj) (hs.quota_le j)
    intro w hw
    rcases mem_union.mp hw with hr|hq
    · exact ⟨hs.inside (mem_union_left _ (mem_filter.mp hr).1),(mem_filter.mp hr).2⟩
    exact ⟨hs.inside (mem_union_right _ (mem_filter.mp hq).1),(mem_filter.mp hq).2⟩
  have hj' : live m j = false := by simpa using hj
  have hr : LargeTrees.Completion.group R j = ∅ := card_eq_zero.mp
    ((hs.support.mono (profile_mono (union_subset_left hs.inside))) j hj')
  have hq : LargeTrees.Completion.group Q j = ∅ := card_eq_zero.mp
    ((hs.support.mono (profile_mono (union_subset_right hs.inside))) j hj')
  apply Make.weaken (k:=0) _ (by omega)
  apply make_zero
  intro B _ _
  simpa [hr,hq,bag] using (@Tiled.empty n)

theorem Stock.ready (h : Stock U m k) (hs : Sizes U R Q m L) :
    Make U k (244621*(R.card+Q.card)) (fun A => Ready (A + bag R) Q m L) := by
  have hh := make_sum univ (fun j => 244621*(profile R j + profile Q j))
    (fun j A => CanOmit (A + bag (group R j)) (group Q j) (budget m L j))
    (fun j _ => h.one_group hs j)
  rw [← mul_sum,sum_add_distrib,sum_profile,sum_profile] at hh
  apply hh.map
  rintro _ ⟨f,hf,rfl⟩
  have ht := ready_of_parts (A:=fun j => f j + bag (group R j)) (fun j => hf j (mem_univ _))
  simpa only [sum_add_distrib,bag_groups] using ht

theorem reserve_of_ready {X : Finset (Slot n)} (hs : Sizes U R Q m L) (ha : Available U Q m L)
    (hb : Balanced (profile U)) (hf : Fresh U (R ∪ Q) X)
    (hr : Ready (bag X + bag R) Q m L) : Reserve U (X ∪ (R ∪ Q)) L := by
  have hV := union_subset hf.1 hs.inside
  have he : bag (X ∪ (R ∪ Q)) = bag X + bag R + bag Q := by
    rw [bag_of_disjoint hf.2.symm,bag_of_disjoint hs.disjoint,add_assoc]
  have hq := hs.support.mono (profile_mono (union_subset_right hs.inside))
  exact ⟨hV,he.symm ▸ hr.tiled ha hq,fun _ => Ready.finish hV hb he hr ha hq⟩

theorem Stock.install (h : Stock U m k) (hs : Sizes U R Q m L) (ha : Available U Q m L)
    (hb : Balanced (profile U)) (hk : 244622*(R.card+Q.card) ≤ k) :
    ∃ V : Finset (Slot n), V.card ≤ 244622*(R.card+Q.card) ∧ Reserve U V L := by
  have h₁ := card_union_le R Q
  obtain ⟨X,hx,hf,hr⟩ := h.ready hs (R ∪ Q) (by omega)
  exact ⟨_,(card_union_le X (R ∪ Q)).trans (by omega),reserve_of_ready hs ha hb hf hr⟩

theorem Reserve.complete (h : Reserve U V L) (ha : Almost (U \ V) L) : Tiled (bag U) := by
  obtain ⟨W,hw,hl,ht⟩ := ha
  exact h.finish W hw hl ht

theorem Stock.finish (h : Stock U m k) (hs : Sizes U R Q m L) (ha : Available U Q m L)
    (hb : Balanced (profile U)) (hk : 244622*(R.card+Q.card) ≤ k)
    (hm : ∀ V ⊆ U, V.card ≤ 244622*(R.card+Q.card) →
      Tiled (bag V) → Balanced (profile (U \ V)) → Almost (U \ V) L) : Tiled (bag U) := by
  obtain ⟨V,hv,hr⟩ := h.install hs ha hb hk
  exact hr.complete (hm V hr.inside hv hr.tiled (balanced_remove hr.inside hb hr.tiled))

end LargeTrees.Completion
