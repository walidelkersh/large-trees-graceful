import LargeTrees.Completion.Switches
import LargeTrees.Completion.Budget

/-! Adapted from Dumas, Graceful/Allocate.lean, Fresh through make_sum.
We use an upper bound on the number of slots. In D.3, unlike the two-edge
case, the three switch constructions have different costs. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

variable {m k l : ℕ} {U V B X Y : Finset (Slot n)} {P Q : Bag n → Prop}

def Fresh (U B X : Finset (Slot n)) := X ⊆ U ∧ Disjoint B X

def Supply (U : Finset (Slot n)) (m : ℕ) (T : Finset (Slot n) → Prop) :=
  ∀ B : Finset (Slot n), B.card ≤ m → ∃ X, Fresh U B X ∧ T X

def Make (U : Finset (Slot n)) (m k : ℕ) (P : Bag n → Prop) :=
  ∀ B : Finset (Slot n), B.card+k ≤ m → ∃ X, X.card ≤ k ∧ Fresh U B X ∧ P (bag X)

theorem Fresh.join (h : Fresh U B X) (g : Fresh U (B ∪ X) Y) :
    Fresh U B (X ∪ Y) ∧ Disjoint X Y := by
  obtain ⟨hb,hx⟩ := disjoint_union_left.mp g.2
  exact ⟨⟨union_subset h.1 g.1,disjoint_union_right.mpr ⟨h.2,hb⟩⟩,hx⟩

theorem Fresh.sdiff (h : Fresh U B X) : X ⊆ U \ B := subset_sdiff.mpr ⟨h.1,h.2.symm⟩

theorem Make.map (h : Make U m k P) (f : ∀ A, P A → Q A) : Make U m k Q := by
  intro B hB
  obtain ⟨Z,hs,hf,hp⟩ := h B hB
  exact ⟨Z,hs,hf,f _ hp⟩

theorem Make.weaken (h : Make U m k P) (hk : k ≤ l) : Make U m l P := by
  intro B hb
  obtain ⟨Z,hz,hf,hp⟩ := h B (by omega)
  exact ⟨Z,hz.trans hk,hf,hp⟩

theorem Make.seq (h : Make U m k P) (f : ∀ A, P A → Make U m l fun D => Q (A + D)) : Make U m (k+l) Q := fun B hB => by
  obtain ⟨X, cX, fX, pX⟩ := h B (by omega)
  obtain ⟨Y, cY, fY, pY⟩ := f _ pX (B ∪ X) (by have := card_union_le B X; omega)
  have both := fX.join fY
  exact ⟨X ∪ Y, (card_union_le X Y).trans (by omega), both.1, (bag_of_disjoint both.2).symm ▸ pY⟩

theorem Supply.make {T : Finset (Slot n) → Prop} (h : Supply U m T)
    (f : ∀ X, X ⊆ U → T X → X.card ≤ k ∧ P (bag X)) : Make U m k P := by
  intro B hb
  obtain ⟨X,hf,hx⟩ := h B (by omega)
  exact ⟨X,(f X hf.1 hx).1,hf,(f X hf.1 hx).2⟩

theorem make_zero (h : P 0) : Make U m 0 P := fun _ _ => ⟨∅, le_rfl, by simp [Fresh], by simpa [bag] using h⟩

/-- One supply after the other: the resources for all `i ∈ s` together. -/
theorem make_sum {I : Type} (s : Finset I) (a : I → ℕ) (p : I → Bag n → Prop) (h : ∀ i ∈ s, Make U m (a i) (p i)) :
    Make U m (∑ i ∈ s, a i) fun A => ∃ f : I → Bag n, (∀ i ∈ s, p i (f i)) ∧ A = ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => exact make_zero ⟨0, by simp, by simp⟩
  | cons i s hi ih =>
    simp only [sum_cons, forall_mem_cons] at h ⊢
    refine h.1.seq fun A hA => (ih h.2).map fun D ⟨f, hf, hD⟩ => ?_
    have old : ∀ j ∈ s, (if j = i then A else f j) = f j := fun j hj => if_neg fun e : j = i => hi (e ▸ hj)
    exact ⟨fun j => if j = i then A else f j, ⟨by simpa using hA, fun j hj => by simpa only [old j hj] using hf j hj⟩,
      by beta_reduce; rw [if_pos rfl, sum_congr rfl old, hD]⟩

theorem make_uniform {I : Type} (s : Finset I) (p : I → Bag n → Prop)
    (h : ∀ i ∈ s, Make U m k (p i)) :
    Make U m (s.card*k) (fun A => ∃ f : I → Bag n,
      (∀ i ∈ s, p i (f i)) ∧ A = ∑ i ∈ s, f i) := by
  simpa only [sum_const, smul_eq_mul] using make_sum s (fun _ => k) p h

theorem Supply.extract {T : Finset (Slot n) → Prop} (h : Supply U m T)
    (f : ∀ X, X ⊆ U → T X → ∃ Y ⊆ X, Y.card ≤ k ∧ P (bag Y)) : Make U m k P := by
  intro B hb
  obtain ⟨X,hf,ht⟩ := h B (by omega)
  obtain ⟨Y,hy,hk,hp⟩ := f X hf.1 ht
  exact ⟨Y,hk,⟨hy.trans hf.1,hf.2.mono_right hy⟩,hp⟩

end LargeTrees.Completion
