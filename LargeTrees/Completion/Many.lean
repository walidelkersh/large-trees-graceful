import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! D.3 §3. Finite counting with a prescribed projection. This permits
each new interior label to be chosen after the preceding ones, since
the resulting row records every choice. Compare the union counts in
Graceful/Expansion.lean, using disjoint fibres here. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function
open scoped Classical
variable {n : ℕ}
variable {X Y : Type} {a b : ℝ} {P Q : X → Prop} {R : Y → Prop}

def Many (a : ℝ) (P : X → Prop) :=
  ∃ T : Finset X, a ≤ T.card ∧ ∀ x ∈ T, P x

theorem Many.one {x : X} (hx : P x) : Many 1 P := ⟨{x}, by simp,by simpa using hx⟩

theorem Many.exists_point (h : Many a P) (ha : 0 < a) : ∃ x, P x := by
  obtain ⟨T,ht,hP⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp (ha.trans_le ht))
  exact ⟨x,hP x hx⟩

theorem Many.weaken (h : Many a P) (hab : b ≤ a) : Many b P := by
  obtain ⟨T,ht,hP⟩ := h
  exact ⟨T,hab.trans ht,hP⟩

theorem Many.mono (h : Many a P) (hi : ∀ x, P x → Q x) : Many a Q := by
  obtain ⟨T,ht,hP⟩ := h
  exact ⟨T,ht,fun x hx => hi x (hP x hx)⟩

theorem Many.card (h : Many a P) (S : Finset X) (hi : ∀ x, P x → x ∈ S) : a ≤ S.card := by
  obtain ⟨T,ht,hP⟩ := h
  exact ht.trans (Nat.cast_le.mpr (card_le_card fun x hx => hi x (hP x hx)))

theorem Many.map (h : Many a P) (f : X → Y)
    (hinj : ∀ x, P x → ∀ y, P y → f x = f y → x = y)
    (hi : ∀ x, P x → R (f x)) : Many a R := by
  obtain ⟨T,ht,hP⟩ := h
  have hh : Set.InjOn f T := fun x hx y hy => hinj x (hP x hx) y (hP y hy)
  refine ⟨T.image f,by rwa [card_image_of_injOn hh],?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hi x (hP x hx)

theorem Many.avoid (h : Many a P) (B : Finset X) (hb : b + B.card ≤ a) :
    Many b (fun x => P x ∧ x ∉ B) := by
  obtain ⟨T,ht,hP⟩ := h
  refine ⟨T \ B,?_,fun x hx => ⟨hP x (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩⟩
  have hc : (T.card:ℝ) ≤ (T \ B).card + (B.card:ℝ) :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=T) (t:=B))
  linarith

theorem Many.fibre (h : Many a P) (f : Y → X) (hb : 0 ≤ b)
    (hi : ∀ x, P x → Many b (fun y => f y = x ∧ R y)) :
    Many (a*b) R := by
  obtain ⟨T,ht,hP⟩ := h
  unfold Many at hi
  choose! V hv hm using hi
  have hd : (T : Set X).PairwiseDisjoint V := by
    intro x hx y hy he
    apply disjoint_left.mpr
    intro z hz hw
    exact he ((hm x (hP x hx) z hz).1.symm.trans (hm y (hP y hy) z hw).1)
  refine ⟨T.biUnion V,?_,?_⟩
  · rw [card_biUnion hd,Nat.cast_sum]
    refine (mul_le_mul_of_nonneg_right ht hb).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=T) (f:=fun _ => b) (g:=fun x => ((V x).card:ℝ))
        (fun x hx => hv x (hP x hx)))
  intro y hy
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  exact (hm x (hP x hx) y hy).2

theorem Many.step (h : Many a P) (f : Y → X) {k : ℕ} (ha : 0 ≤ a)
    (hi : ∀ x, P x → Many (a^k) (fun y => f y = x ∧ R y)) :
    Many (a^(k+1)) R := by
  rw [pow_succ']
  exact h.fibre f (pow_nonneg ha k) hi

end LargeTrees.Completion
