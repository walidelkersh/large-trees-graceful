import LargeTrees.Place.Families
import LargeTrees.Start.PeriodicPattern

/-!
# Unbalanced subtrees

A subtree `Q` with many leaf parents contains a subtree `P` with classes `A, B` and `(A-B)^2 ≥ 4 |P|` (`unbal`): remove one
leaf for each leaf parent of one class if necessary. Such a tree is a `Shape` with speeds `3A+B`, `A+3B` (`shapeOf`).
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph RandomTree RandomTree.Prune Function LargeTrees.Place LargeTrees.Start
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}

/-- A vertex set that spans a tree. -/
def Sub (G : SimpleGraph (Fin (m+1))) (Q : Finset (Fin (m+1))) : Prop := Q.card ≤ (internal G Q).card + 1

/-- Removing leaves. -/
theorem Sub.remove {Q Λ : Finset (Fin (m+1))} {par : Fin (m+1) → Fin (m+1)} (h : Sub G Q) (hΛ : Λ ⊆ Q)
    (hp : ∀ v ∈ Λ, ∀ w, G.Adj v w → w = par v) : Sub G (Q \ Λ) := by
  have h1 : internal G Q ⊆ internal G (Q \ Λ) ∪ Λ.image fun v => s(v, par v) := by
    intro a ha
    induction a using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 ha
      by_cases hi : i ∈ Λ
      · exact mem_union_right _ (mem_image.2 ⟨i, hi, by rw [hp i hi j h1]⟩)
      by_cases hj : j ∈ Λ
      · exact mem_union_right _ (mem_image.2 ⟨j, hj, by rw [hp j hj i h1.symm]; exact Sym2.eq_swap⟩)
      exact mem_union_left _ (Fam.mem_internal.2 ⟨h1, mem_sdiff.2 ⟨h2, hi⟩, mem_sdiff.2 ⟨h3, hj⟩⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h3 := card_sdiff_add_card_eq_card hΛ
  unfold Sub at h ⊢
  omega

/-- A vertex outside a subtree has at most one neighbour in it. -/
theorem Sub.prev (ht : G.IsTree) {Q : Finset (Fin (m+1))} (h : Sub G Q) {v : Fin (m+1)} (hv : v ∉ Q) :
    (previous G Q v).card ≤ 1 := by
  have h1 := internal_le (X:=insert v Q) ht ⟨v, mem_insert_self _ _⟩
  rw [internal_add hv, card_insert_of_not_mem hv] at h1
  unfold Sub at h
  omega

/-- **Unbalanced subtree.** `W`: leaf parents in `Q` with leaves `lf`. -/
theorem unbal {Q W : Finset (Fin (m+1))} {lf : Fin (m+1) → Fin (m+1)} {col : Fin (m+1) → Bool} {κ : ℕ} (hQ : Sub G Q)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hlf : ∀ v ∈ W, lf v ∈ Q ∧ G.Adj v (lf v) ∧ ∀ w, G.Adj (lf v) w → w = v) (h1 : 64*κ ≤ W.card) (h2 : Q.card ≤ κ*W.card)
    (h0 : 0 < W.card) :
    ∃ P ⊆ Q, Sub G P ∧ P.Nonempty ∧ (4*P.card : ℤ) ≤ ((P.filter fun v => col v = true).card - (P.filter fun v => col v = false).card : ℤ)^2 := by
  have split (P : Finset (Fin (m+1))) : (P.filter fun v => col v = true).card + (P.filter fun v => col v = false).card = P.card := by
    rw [← filter_card_add_filter_neg_card_eq_card (s:=P) fun v => col v = true]
    simp only [Bool.not_eq_true]
  have ar {P : Finset (Fin (m+1))} (hP : P ⊆ Q) (h : (W.card:ℤ) ≤ 4*((P.filter fun v => col v = true).card - (P.filter fun v => col v = false).card : ℤ) ∨
      (W.card:ℤ) ≤ 4*((P.filter fun v => col v = false).card - (P.filter fun v => col v = true).card : ℤ)) :
      (4*P.card : ℤ) ≤ ((P.filter fun v => col v = true).card - (P.filter fun v => col v = false).card : ℤ)^2 := by
    have h3 : (P.card : ℤ) ≤ κ*W.card := by exact_mod_cast (card_le_card hP).trans h2
    have h4 : (64*κ : ℤ) ≤ W.card := by exact_mod_cast h1
    have h5 : (0:ℤ) ≤ W.card := Int.natCast_nonneg _
    generalize ((P.filter fun v => col v = true).card : ℤ) = a at h ⊢
    generalize ((P.filter fun v => col v = false).card : ℤ) = b at h ⊢
    have h6 : (W.card:ℤ)^2 ≤ 16*(a-b)^2 := by
      rcases h with h | h
      · nlinarith only [h, h5]
      · nlinarith only [h, h5]
    have h7 := mul_le_mul_of_nonneg_right h4 h5
    nlinarith only [h3, h6, h7]
  let W₁ (o : Bool) := W.filter fun v => col v = o
  -- remove the leaves of the leaf parents of the class `o`
  have rem (o : Bool) : Sub G (Q \ (W₁ o).image lf) ∧ ((Q \ (W₁ o).image lf).filter fun v => col v = o).card = (Q.filter fun v => col v = o).card ∧
      ((Q \ (W₁ o).image lf).filter fun v => col v = !o).card + (W₁ o).card = (Q.filter fun v => col v = !o).card := by
    have a1 {v} (hv : v ∈ W₁ o) := hlf v (mem_filter.1 hv).1
    have a2 {v} (hv : v ∈ W₁ o) : col (lf v) = !o := by
      have h3 := hcol _ _ (a1 hv).2.1
      rw [(mem_filter.1 hv).2] at h3
      cases o <;> cases h4 : col (lf v) <;> simp_all
    have a3 : (W₁ o).image lf ⊆ Q := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx; exact (a1 hv).1
    have a4 : Set.InjOn lf (W₁ o : Set (Fin (m+1))) := fun v hv v' hv' he =>
      (a1 hv').2.2 v (he ▸ (a1 hv).2.1.symm)
    refine ⟨hQ.remove (par:=fun x => if h : ∃ v ∈ W₁ o, lf v = x then h.choose else x) a3 fun x hx w hw => ?_, ?_, ?_⟩
    · obtain ⟨v, hv, h3⟩ := mem_image.1 hx
      have h4 : ∃ v ∈ W₁ o, lf v = x := ⟨v, hv, h3⟩
      simp only [dif_pos h4]
      obtain ⟨h5, h6⟩ := h4.choose_spec
      exact (a1 h5).2.2 w (by rw [h6]; exact hw)
    · congr 1; ext x
      simp only [mem_filter, mem_sdiff]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h3 => ?_⟩, h.2⟩⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 h3
      rw [a2 hv] at h; cases o <;> simp at h
    · rw [← card_image_of_injOn a4]
      have h3 : (Q \ (W₁ o).image lf).filter (fun v => col v = !o) = (Q.filter fun v => col v = !o) \ (W₁ o).image lf := by
        ext x; simp only [mem_filter, mem_sdiff]; tauto
      rw [h3]
      exact card_sdiff_add_card_eq_card fun x hx => mem_filter.2 ⟨a3 hx, by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx; exact a2 hv⟩
  have hWs : (W₁ true).card + (W₁ false).card = W.card := split W
  have ne {P : Finset (Fin (m+1))} (h : (W.card:ℤ) ≤ 4*((P.filter fun v => col v = true).card - (P.filter fun v => col v = false).card : ℤ) ∨
      (W.card:ℤ) ≤ 4*((P.filter fun v => col v = false).card - (P.filter fun v => col v = true).card : ℤ)) : P.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    simp only [filter_empty, card_empty] at h; omega
  by_cases h3 : (W.card:ℤ) ≤ 4*((Q.filter fun v => col v = true).card - (Q.filter fun v => col v = false).card : ℤ) ∨
      (W.card:ℤ) ≤ 4*((Q.filter fun v => col v = false).card - (Q.filter fun v => col v = true).card : ℤ)
  · exact ⟨Q, Subset.rfl, hQ, ne h3, ar Subset.rfl h3⟩
  push_neg at h3
  by_cases h4 : W.card ≤ 2*(W₁ true).card
  · obtain ⟨r1, r2, r3⟩ := rem true
    simp only [Bool.not_true] at r3
    have h5 : (W.card:ℤ) ≤ 4*(((Q \ (W₁ true).image lf).filter fun v => col v = true).card - ((Q \ (W₁ true).image lf).filter fun v => col v = false).card : ℤ) := by
      omega
    exact ⟨_, sdiff_subset, r1, ne (.inl h5), ar sdiff_subset (.inl h5)⟩
  · obtain ⟨r1, r2, r3⟩ := rem false
    simp only [Bool.not_false] at r3
    have h5 : (W.card:ℤ) ≤ 4*(((Q \ (W₁ false).image lf).filter fun v => col v = false).card - ((Q \ (W₁ false).image lf).filter fun v => col v = true).card : ℤ) := by
      omega
    exact ⟨_, sdiff_subset, r1, ne (.inr h5), ar sdiff_subset (.inr h5)⟩

/-- Codes of bipartite graphs with at most `L` vertices. -/
abbrev Code (L : ℕ) := Σ s : Fin (L+1), (Fin s → Bool) × Finset (Fin s × Fin s)

/-- Unbalanced trees. -/
structure Code.Ok {L : ℕ} (c : Code L) : Prop where
  bip : ∀ e ∈ c.2.2, c.2.1 e.1 = true ∧ c.2.1 e.2 = false
  tree : c.2.2.card + 1 = c.1.val
  bal : (4*c.1.val : ℤ) ≤ ((univ.filter fun v => c.2.1 v = true).card - (univ.filter fun v => c.2.1 v = false).card : ℤ)^2

/-- Speeds of an unbalanced tree. -/
theorem fit_of {A B n e : ℕ} (hn : A + B = n) (he : e + 1 = n) (h : (4*n : ℤ) ≤ ((A:ℤ) - B)^2) :
    0 < 3*A+B ∧ 0 < A+3*B ∧ (A*(A+3*B) + B*(3*A+B))*((3*A+B) + (A+3*B)) < 2*e*((3*A+B)*(A+3*B)) := by
  have hn0 : 0 < A + B := by omega
  refine ⟨by omega, by omega, ?_⟩
  have h1 : (n:ℤ) = A + B := by exact_mod_cast hn.symm
  have h2 : (e:ℤ) = A + B - 1 := by
    have : (e:ℤ) + 1 = n := by exact_mod_cast he
    linarith only [this, h1]
  zify
  rw [h2]
  rw [h1] at h
  have h3 : (0:ℤ) < A + B := by exact_mod_cast hn0
  have h4 := mul_le_mul_of_nonneg_right h h3.le
  nlinarith only [h, h3, h4]

/-- The shape of an unbalanced tree. -/
def shapeOf {L : ℕ} (c : Code L) (h : c.Ok) : Shape (Fin c.1) where
  cl := c.2.1
  Ed := c.2.2
  ne := by
    have h1 := h.tree
    have h2 := h.bal
    rw [← card_pos]
    by_contra h3
    have h4 : c.1.val = 1 := by omega
    have h5 : (univ.filter fun v => c.2.1 v = true).card + (univ.filter fun v => c.2.1 v = false).card = 1 := by
      have h6 := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin c.1))) fun v => c.2.1 v = true
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h6
      rw [h6, h4]
    have h7 : (c.1.val : ℤ) = 1 := by exact_mod_cast h4
    rw [h7] at h2
    generalize (univ.filter fun v => c.2.1 v = true).card = a at h2 h5
    generalize (univ.filter fun v => c.2.1 v = false).card = b at h2 h5
    rcases (by omega : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h2
  bip := h.bip
  c β := if β then 3*(univ.filter fun v => c.2.1 v = true).card + (univ.filter fun v => c.2.1 v = false).card else
    (univ.filter fun v => c.2.1 v = true).card + 3*(univ.filter fun v => c.2.1 v = false).card
  cpos := by
    have h6 := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin c.1))) fun v => c.2.1 v = true
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h6
    obtain ⟨h1, h2, _⟩ := fit_of h6 h.tree h.bal
    intro β; cases β
    · simpa using h2
    · simpa using h1
  fit := by
    have h6 := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin c.1))) fun v => c.2.1 v = true
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h6
    simpa using (fit_of h6 h.tree h.bal).2.2

/-- Code of a subtree. -/
theorem exists_code {L : ℕ} {P : Finset (Fin (m+1))} {col : Fin (m+1) → Bool} (ht : G.IsTree) (hP : Sub G P) (hn : P.Nonempty)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) (hL : P.card ≤ L)
    (hb : (4*P.card : ℤ) ≤ ((P.filter fun v => col v = true).card - (P.filter fun v => col v = false).card : ℤ)^2) :
    ∃ c : Code L, c.Ok ∧ ∃ e : Fin c.1 → Fin (m+1), Injective e ∧ univ.image e = P ∧
      ∀ v v', G.Adj (e v) (e v') ↔ (v, v') ∈ c.2.2 ∨ (v', v) ∈ c.2.2 := by
  let e : Fin P.card → Fin (m+1) := fun i => (P.equivFin.symm i).1
  have he : Injective e := fun i j h => P.equivFin.symm.injective (Subtype.ext h)
  have heP : univ.image e = P := by
    ext v
    refine ⟨fun h => ?_, fun h => mem_image.2 ⟨P.equivFin ⟨v, h⟩, mem_univ _, by simp [e]⟩⟩
    obtain ⟨i, _, rfl⟩ := mem_image.1 h; exact (P.equivFin.symm i).2
  let Ed : Finset (Fin P.card × Fin P.card) := univ.filter fun p => G.Adj (e p.1) (e p.2) ∧ col (e p.1) = true
  have hEd (v v') : G.Adj (e v) (e v') ↔ (v, v') ∈ Ed ∨ (v', v) ∈ Ed := by
    simp only [Ed, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have h1 := hcol _ _ h
      cases h2 : col (e v)
      · rw [h2] at h1; exact .inr ⟨h.symm, by cases h3 : col (e v') <;> simp_all⟩
      · exact .inl ⟨h, rfl⟩
    · rintro (h | h)
      exacts [h.1, h.1.symm]
  have cnt (o : Bool) : (univ.filter fun v => col (e v) = o).card = (P.filter fun v => col v = o).card := by
    have h1 : P.filter (fun v => col v = o) = (univ.filter fun v => col (e v) = o).image e := by
      ext v
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨i, _, rfl⟩ := mem_image.1 (heP.ge h2)
        exact ⟨i, h3, rfl⟩
      · rintro ⟨i, h2, rfl⟩
        exact ⟨heP.le (mem_image_of_mem _ (mem_univ _)), h2⟩
    rw [h1, card_image_of_injective _ he]
  refine ⟨⟨⟨P.card, by omega⟩, fun v => col (e v), Ed⟩, ⟨fun f hf => ?_, ?_, ?_⟩, e, he, heP, hEd⟩
  · obtain ⟨_, h1, h2⟩ := mem_filter.1 hf
    have h3 := hcol _ _ h1
    refine ⟨h2, ?_⟩
    rw [h2] at h3
    exact Bool.eq_false_iff.2 fun h4 => h3 h4.symm
  · show Ed.card + 1 = P.card
    have h1 : Ed.card = (internal G P).card := by
      refine card_bij (fun p _ => s(e p.1, e p.2)) (fun p hp => ?_) (fun p hp p' hp' h => ?_) fun a ha => ?_
      · exact Fam.mem_internal.2 ⟨(mem_filter.1 hp).2.1, heP.le (mem_image_of_mem _ (mem_univ _)),
          heP.le (mem_image_of_mem _ (mem_univ _))⟩
      · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (he h1) (he h2)
        · have h3 := hcol _ _ (mem_filter.1 hp).2.1
          rw [(mem_filter.1 hp).2.2, h2, (mem_filter.1 hp').2.2] at h3
          exact (h3 rfl).elim
      · induction a using Sym2.inductionOn with
        | _ i j =>
          obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 ha
          obtain ⟨v, _, rfl⟩ := mem_image.1 (heP.ge h2)
          obtain ⟨v', _, rfl⟩ := mem_image.1 (heP.ge h3)
          rcases (hEd v v').1 h1 with h4 | h4
          · exact ⟨(v, v'), h4, rfl⟩
          · exact ⟨(v', v), h4, Sym2.eq_swap⟩
    have h2 := internal_le ht hn
    unfold Sub at hP
    omega
  · show (4*(P.card : ℕ) : ℤ) ≤ _
    rw [cnt true, cnt false]; exact hb

end LargeTrees.Struct
