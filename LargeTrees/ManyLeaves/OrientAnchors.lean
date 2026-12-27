import LargeTrees.ManyLeaves.Prepare

/-!
# Class 2, large sites: orientation of the anchors

**`exists_orientation`**: the argument of `graceful_of_piles` without core: two vertices with leaves can be named `a`, `b` so that one of the
port cases applies to the tree rooted at `b`; the vertices of the port form a set of at most four vertices. Otherwise the tree is graceful.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem exists_orientation (ht : G.IsTree) (u v : Fin n) (huv : u ≠ v) : Graceful G ∨
    ∃ (a b : Fin n) (T : Prune.Rooted G b) (X₀ : Finset (Fin n)), ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ X₀.card ≤ 4 ∧
      T.p a ∈ X₀ ∧ T.p (T.p a) ∈ X₀ ∧ (T.p a = b ∨ T.p (T.p a) ≠ b ∨ (∃ x ∈ X₀, x ≠ a ∧ T.p x = T.p a) ∨
        ((∀ x, T.p x = T.p a → x = a) ∧ ∃ x ∈ X₀, ∃ y₀ ∈ X₀, x ≠ b ∧ y₀ ≠ b ∧ T.p x = a ∧ T.p y₀ = x)) := by
  have side : ∀ (a b : Fin n) (T : Prune.Rooted G b), ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
      (T.p a = b ∨ T.p (T.p a) ≠ b ∨ (∃ x, x ≠ a ∧ T.p x = T.p a) ∨
        ((∀ x, T.p x = T.p a → x = a) ∧ ∃ x y₀, x ≠ b ∧ y₀ ≠ b ∧ T.p x = a ∧ T.p y₀ = x)) →
      ∃ (a b : Fin n) (T : Prune.Rooted G b) (X₀ : Finset (Fin n)), ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ X₀.card ≤ 4 ∧
      T.p a ∈ X₀ ∧ T.p (T.p a) ∈ X₀ ∧ (T.p a = b ∨ T.p (T.p a) ≠ b ∨ (∃ x ∈ X₀, x ≠ a ∧ T.p x = T.p a) ∨
        ((∀ x, T.p x = T.p a → x = a) ∧ ∃ x ∈ X₀, ∃ y₀ ∈ X₀, x ≠ b ∧ y₀ ≠ b ∧ T.p x = a ∧ T.p y₀ = x)) := by
    intro a b T hab hc
    have mk := fun x₁ x₂ h => (⟨a, b, T, {T.p a, T.p (T.p a), x₁, x₂}, hab, card_le_four, by simp, by simp, h⟩ :
      ∃ (a b : Fin n) (T : Prune.Rooted G b) (X₀ : Finset (Fin n)), ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ X₀.card ≤ 4 ∧
      T.p a ∈ X₀ ∧ T.p (T.p a) ∈ X₀ ∧ (T.p a = b ∨ T.p (T.p a) ≠ b ∨ (∃ x ∈ X₀, x ≠ a ∧ T.p x = T.p a) ∨
        ((∀ x, T.p x = T.p a → x = a) ∧ ∃ x ∈ X₀, ∃ y₀ ∈ X₀, x ≠ b ∧ y₀ ≠ b ∧ T.p x = a ∧ T.p y₀ = x)))
    rcases hc with h1 | h1 | ⟨x, h2, h3⟩ | ⟨h1, x, y₀, h3, h4, h5, h6⟩
    · exact mk a a (Or.inl h1)
    · exact mk a a (Or.inr (Or.inl h1))
    · exact mk x x (Or.inr (Or.inr (Or.inl ⟨x, by simp, h2, h3⟩)))
    · exact mk x y₀ (Or.inr (Or.inr (Or.inr ⟨h1, x, by simp, y₀, by simp, h3, h4, h5, h6⟩)))
  obtain ⟨T⟩ := Prune.rooted ht v
  have uv : (u = u ∧ v = v) ∨ (u = v ∧ v = u) := Or.inl ⟨rfl, rfl⟩
  by_cases hA : T.p u = v
  · exact Or.inr (side u v T uv (Or.inl hA))
  by_cases hB : T.p (T.p u) ≠ v
  · exact Or.inr (side u v T uv (Or.inr (Or.inl hB)))
  rw [not_not] at hB
  by_cases hD : ∃ x, x ≠ u ∧ T.p x = T.p u
  · exact Or.inr (side u v T uv (Or.inr (Or.inr (Or.inl hD))))
  have hbare : ∀ x, T.p x = T.p u → x = u := fun x e => by_contra fun h1 => hD ⟨x, h1, e⟩
  by_cases hF : ∃ x y₀, x ≠ v ∧ y₀ ≠ v ∧ T.p x = u ∧ T.p y₀ = x
  · exact Or.inr (side u v T uv (Or.inr (Or.inr (Or.inr ⟨hbare, hF⟩))))
  obtain ⟨w', hw'⟩ : ∃ w', w' = T.p u := ⟨_, rfl⟩
  rw [← hw'] at hA hB hbare
  have huw : G.Adj u w' := hw' ▸ T.step u huv
  have hwv : G.Adj w' v := by have := T.step w' hA; rwa [hB] at this
  have hwu : w' ≠ u := huw.ne'
  by_cases hE : ∃ x y₀, x ≠ w' ∧ x ≠ v ∧ y₀ ≠ v ∧ T.p x = v ∧ T.p y₀ = x
  · -- the arm is at `v`: exchange the anchors
    obtain ⟨x, y₀, h2, h3, h4, h5, h6⟩ := hE
    obtain ⟨T'⟩ := Prune.rooted ht u
    have e1 : T'.p w' = u := T'.first huw
    have e2 : T'.p v = w' := (T'.all hwv.symm).resolve_right fun e => huv (e1.symm.trans e)
    have hxv : G.Adj v x := by have := T.step x h3; rw [h5] at this; exact this.symm
    have hyx : G.Adj x y₀ := by have := T.step y₀ h4; rw [h6] at this; exact this.symm
    have e3 : T'.p x = v := (T'.all hxv).resolve_left fun e => h2 (e.symm.trans e2)
    have e4 : T'.p y₀ = x := (T'.all hyx).resolve_left fun e => h4 (e.symm.trans e3)
    refine Or.inr (side v u T' (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr ⟨fun z e => ?_, x, y₀, fun e => ?_, fun e => ?_, e3, e4⟩))))
    · rw [e2] at e
      have hzu : z ≠ u := fun e' => hwu (by rw [← e, e', T'.top])
      have h7 := T'.step z hzu
      rw [e] at h7
      rcases T.all h7 with h8 | h8
      · exact absurd (hbare z h8) hzu
      · rw [← h8, hB]
    · rw [e, ← hw'] at h5; exact hA h5
    · rw [e, ← hw'] at h6; exact h2 h6.symm
  -- a double star
  left
  refine graceful_double_star T u huv (hw' ▸ hA) (hw' ▸ hB) (hw' ▸ hwu) fun x hxu hxv hxw => ?_
  rw [← hw'] at hxw
  by_contra hcon
  rw [not_or] at hcon
  have main : ∀ m, ∀ x, Prune.rank G v x = m → x ≠ u → x ≠ v → x ≠ w' → T.p x = u ∨ T.p x = v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hxu hxv hxw
      by_contra hcon
      rw [not_or] at hcon
      have hpw : T.p x ≠ w' := fun e => hxu (hbare x e)
      rcases ih _ (hm ▸ T.decrease x hxv) (T.p x) rfl hcon.1 hcon.2 hpw with h6 | h6
      · exact hF ⟨T.p x, x, hcon.2, hxv, h6, rfl⟩
      · exact hE ⟨T.p x, x, hpw, hcon.2, hxv, h6, rfl⟩
  exact not_or.2 hcon (main _ x rfl hxu hxv hxw)

end LargeTrees.ManyLeaves
