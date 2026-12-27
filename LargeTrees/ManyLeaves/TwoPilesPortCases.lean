import LargeTrees.ManyLeaves.TwoPiles

/-!
# Two large piles: all port cases

`graceful_of_piles` roots the tree at the anchor that makes one of the port cases of
`graceful_of_sections` apply; otherwise the tree is a double star with a subdivided edge.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem graceful_of_piles (ht : G.IsTree) (u v : Fin n) (huv : u ≠ v) (hdu : 2 ≤ pile G u)
    (hdv : 2 ≤ pile G v) (C : Finset (Fin n)) (hC1 : ∀ x, x ∉ C → G.degree x = 1)
    (hCu : (univ.filter fun y => y ∉ C ∧ G.Adj u y).card = pile G u)
    (hCv : (univ.filter fun y => y ∉ C ∧ G.Adj v y).card = pile G v)
    (heven : ∀ x, x ≠ u → x ≠ v → Even (univ.filter fun y => y ∉ C ∧ G.Adj x y).card)
    (hleaf : ∀ x, x ≠ u → x ≠ v → x ∈ leafParents G → ∃ y ∈ C, G.Adj x y ∧ G.degree y = 1)
    (hCc : C.card + leafCount G ≤ n + 2 * (leafParents G).card)
    {L M H w p q P W s J : ℕ} {R Z : Finset (ZMod L)}
    (h : PileParams n C.card (leafParents G).card M H w p q P W s J R Z)
    (hs₁ : PileSlack n C.card q P s J R Z (pile G u) (pile G v))
    (hs₂ : PileSlack n C.card q P s J R Z (pile G v) (pile G u)) : Graceful G := by
  have hn : 2 ≤ n := by
    have h1 := u.isLt
    have h2 := v.isLt
    have h3 : u.val ≠ v.val := fun e => huv (Fin.ext e)
    omega
  have deg : ∀ x, 2 ≤ pile G x → G.degree x ≠ 1 := fun x hx e => by
    have h1 : pile G x ≤ G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_le_card fun y hy => (G.mem_neighborFinset x y).2 (mem_filter.1 hy).2.1
    omega
  have hu : u ∈ C := by_contra fun h1 => deg u hdu (hC1 u h1)
  have hv : v ∈ C := by_contra fun h1 => deg v hdv (hC1 v h1)
  have side : ∀ (a b : Fin n) (T : Prune.Rooted G b), a ≠ b → a ∈ C → b ∈ C →
      (univ.filter fun y => y ∉ C ∧ G.Adj a y).card = pile G a →
      (univ.filter fun y => y ∉ C ∧ G.Adj b y).card = pile G b →
      (∀ x, x ≠ a → x ≠ b → Even (univ.filter fun y => y ∉ C ∧ G.Adj x y).card) →
      PileSlack n C.card q P s J R Z (pile G a) (pile G b) →
      (T.p a = b ∨ T.p (T.p a) ≠ b ∨ (∃ x ∈ C, x ≠ a ∧ T.p x = T.p a) ∨
        ((∀ x ∈ C, T.p x = T.p a → x = a) ∧
          ∃ x y₀, y₀ ∈ C ∧ x ≠ b ∧ y₀ ≠ b ∧ T.p x = a ∧ T.p y₀ = x)) → Graceful G := by
    intro a b T hab ha hb hCa hCb hev hsl hc
    obtain ⟨x₁, x₂, hc'⟩ : ∃ x₁ x₂ : Fin n, T.p a = b ∨ T.p (T.p a) ≠ b ∨
        (∃ x ∈ C, x ∈ ({a, T.p a, T.p (T.p a), x₁, x₂} : Finset (Fin n)) ∧ x ≠ a ∧ T.p x = T.p a) ∨
        ((∀ x ∈ C, T.p x = T.p a → x = a) ∧ ∃ x y₀, y₀ ∈ C ∧
          x ∈ ({a, T.p a, T.p (T.p a), x₁, x₂} : Finset (Fin n)) ∧
          y₀ ∈ ({a, T.p a, T.p (T.p a), x₁, x₂} : Finset (Fin n)) ∧
          x ≠ b ∧ y₀ ≠ b ∧ T.p x = a ∧ T.p y₀ = x) := by
      rcases hc with h1 | h1 | ⟨x, h1, h2, h3⟩ | ⟨h1, x, y₀, h2, h3, h4, h5, h6⟩
      · exact ⟨a, a, Or.inl h1⟩
      · exact ⟨a, a, Or.inr (Or.inl h1)⟩
      · exact ⟨x, x, Or.inr (Or.inr (Or.inl ⟨x, h1, by simp, h2, h3⟩))⟩
      · exact ⟨x, y₀, Or.inr (Or.inr (Or.inr ⟨h1, x, y₀, h2, by simp, by simp, h3, h4, h5, h6⟩))⟩
    exact graceful_of_rooted_piles ht hn T a hab C _ ha hb hC1 hCa hCb hev hCc card_le_five
      (by simp) (by simp) (by simp) hc' h hsl
  obtain ⟨T⟩ := Prune.rooted ht v
  by_cases hA : T.p u = v
  · exact side u v T huv hu hv hCu hCv heven hs₁ (Or.inl hA)
  by_cases hB : T.p (T.p u) ≠ v
  · exact side u v T huv hu hv hCu hCv heven hs₁ (Or.inr (Or.inl hB))
  rw [not_not] at hB
  by_cases hD : ∃ x ∈ C, x ≠ u ∧ T.p x = T.p u
  · exact side u v T huv hu hv hCu hCv heven hs₁ (Or.inr (Or.inr (Or.inl hD)))
  have hbare : ∀ x ∈ C, T.p x = T.p u → x = u := fun x hx e => by_contra fun h1 => hD ⟨x, hx, h1, e⟩
  by_cases hF : ∃ x y₀, y₀ ∈ C ∧ x ≠ v ∧ y₀ ≠ v ∧ T.p x = u ∧ T.p y₀ = x
  · exact side u v T huv hu hv hCu hCv heven hs₁ (Or.inr (Or.inr (Or.inr ⟨hbare, hF⟩)))
  obtain ⟨w', hw'⟩ : ∃ w', w' = T.p u := ⟨_, rfl⟩
  rw [← hw'] at hA hB hbare
  have huw : G.Adj u w' := hw' ▸ T.step u huv
  have hwv : G.Adj w' v := by have := T.step w' hA; rwa [hB] at this
  have hwu : w' ≠ u := huw.ne'
  by_cases hE : ∃ x y₀, y₀ ∈ C ∧ x ≠ w' ∧ x ≠ v ∧ y₀ ≠ v ∧ T.p x = v ∧ T.p y₀ = x
  · -- the arm is at `v`: exchange the anchors
    obtain ⟨x, y₀, h1, h2, h3, h4, h5, h6⟩ := hE
    obtain ⟨T'⟩ := Prune.rooted ht u
    have e1 : T'.p w' = u := T'.first huw
    have e2 : T'.p v = w' := (T'.all hwv.symm).resolve_right fun e => huv (e1.symm.trans e)
    have hxv : G.Adj v x := by have := T.step x h3; rw [h5] at this; exact this.symm
    have hyx : G.Adj x y₀ := by have := T.step y₀ h4; rw [h6] at this; exact this.symm
    have e3 : T'.p x = v := (T'.all hxv).resolve_left fun e => h2 (e.symm.trans e2)
    have e4 : T'.p y₀ = x := (T'.all hyx).resolve_left fun e => h4 (e.symm.trans e3)
    refine side v u T' huv.symm hv hu hCv hCu (fun x a b => heven x b a) hs₂
      (Or.inr (Or.inr (Or.inr ⟨fun z hz e => ?_, x, y₀, h1, fun e => ?_, fun e => ?_, e3, e4⟩)))
    · rw [e2] at e
      have hzu : z ≠ u := fun e' => hwu (by rw [← e, e', T'.top])
      have h7 := T'.step z hzu
      rw [e] at h7
      rcases T.all h7 with h8 | h8
      · exact absurd (hbare z hz h8) hzu
      · rw [← h8, hB]
    · rw [e, ← hw'] at h5; exact hA h5
    · rw [e, ← hw'] at h6; exact h2 h6.symm
  -- a double star
  refine graceful_double_star T u huv (hw' ▸ hA) (hw' ▸ hB) (hw' ▸ hwu) fun x hxu hxv hxw => ?_
  rw [← hw'] at hxw
  have hcl := parent_mem T hv hC1
  have hwl : ∀ x, T.p x = w' → x ≠ u → False := fun x e hxu => by
    have hxC : x ∉ C := fun h1 => hxu (hbare x h1 e)
    have hxv : x ≠ v := fun e' => hxC (e' ▸ hv)
    have h1 := T.step x hxv
    rw [e] at h1
    obtain ⟨z, h2, h3, h4⟩ := hleaf w' hwu hA (mem_filter.2 ⟨mem_univ _, x, h1.symm, hC1 x hxC⟩)
    rcases T.all h3 with h5 | h5
    · rw [← h5, hB] at h4; exact deg v hdv h4
    · rw [hbare z h2 h5] at h4; exact deg u hdu h4
  have main : ∀ m, ∀ x, Prune.rank G v x = m → x ≠ u → x ≠ v → x ≠ w' → T.p x = u ∨ T.p x = v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hxu hxv hxw
      by_contra hcon
      rw [not_or] at hcon
      have hpw : T.p x ≠ w' := fun e => hwl x e hxu
      have ha := ih _ (hm ▸ T.decrease x hxv) (T.p x) rfl hcon.1 hcon.2 hpw
      -- a child of `p x` in the core
      obtain ⟨b, hb, hbv, hpb⟩ : ∃ b ∈ C, b ≠ v ∧ T.p b = T.p x := by
        by_cases hxC : x ∈ C
        · exact ⟨x, hxC, hxv, rfl⟩
        obtain ⟨z, h2, h3, h4⟩ := hleaf (T.p x) hcon.1 hcon.2
          (mem_filter.2 ⟨mem_univ _, x, (T.step x hxv).symm, hC1 x hxC⟩)
        refine ⟨z, h2, fun e => deg v hdv (e ▸ h4), (T.all h3).resolve_left fun h5 => ?_⟩
        rcases ha with h6 | h6
        · exact deg u hdu (by rw [← h6, h5]; exact h4)
        · exact deg v hdv (by rw [← h6, h5]; exact h4)
      rcases ha with h6 | h6
      · exact hF ⟨T.p x, b, hb, hcon.2, hbv, h6, hpb⟩
      · exact hE ⟨T.p x, b, hb, hpw, hcon.2, hbv, h6, hpb⟩
  rw [← hw'] at *
  exact main _ x rfl hxu hxv hxw

end LargeTrees.ManyLeaves
