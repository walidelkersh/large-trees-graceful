import LargeTrees.LeafParents.Frame
import LargeTrees.Struct.Supply

/-!
# Choice of the distinguished parents

`exists_pi`: among leaf parents of bounded degree a positive proportion is independent and has no common neighbours outside `X`.
`cand_count`: few leaf parents are lost by the side conditions.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function LargeTrees.Struct
open scoped Classical

theorem exists_indep {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {c : ℕ} : ∀ (n : ℕ) (P : Finset α), P.card ≤ n →
    (∀ v ∈ P, (P.filter (r v)).card ≤ c) → ∃ I ⊆ P, P.card ≤ (c+1)*I.card ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ r u v := by
  intro n
  induction n with
  | zero => exact fun P hP _ => ⟨∅, empty_subset _, by omega, by simp⟩
  | succ n ih =>
    intro P hP h
    rcases P.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    let Q := P.filter fun u => u ≠ v ∧ ¬ r v u
    have hQ : Q ⊆ P := filter_subset _ _
    have h1 : P ⊆ Q ∪ insert v (P.filter (r v)) := fun u hu => by
      simp only [Q, mem_union, mem_filter, mem_insert]; tauto
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    have h3 := h v hv
    have h4 : Q.card < P.card := card_lt_card ⟨hQ, fun h5 => (mem_filter.1 (h5 hv)).2.1 rfl⟩
    obtain ⟨I, i1, i2, i3⟩ := ih Q (by omega) fun u hu => (card_le_card (filter_subset_filter _ hQ)).trans (h u (hQ hu))
    have h5 : v ∉ I := fun h5 => (mem_filter.1 (i1 h5)).2.1 rfl
    refine ⟨insert v I, insert_subset hv (i1.trans hQ), ?_, fun a ha b hb hab => ?_⟩
    · rw [card_insert_of_not_mem h5, Nat.mul_succ]; omega
    · rcases mem_insert.1 ha with h7 | h7 <;> rcases mem_insert.1 hb with h8 | h8
      · exact (hab (h7.trans h8.symm)).elim
      · rw [h7]; exact (mem_filter.1 (i1 h8)).2.2
      · rw [h8]; exact fun h6 => (mem_filter.1 (i1 h7)).2.2 (hs _ _ h6)
      · exact i3 a h7 b h8 hab

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))}

theorem exists_pi (ht : G.IsTree) (hm : 2 ≤ m) {X Cand : Finset (Fin (m+1))} {lf : Fin (m+1) → Fin (m+1)} {Δ k : ℕ}
    (h1 : ∀ v ∈ Cand, G.Adj v (lf v) ∧ G.degree (lf v) = 1 ∧ G.degree v ≤ Δ ∧ ∀ u, G.Adj v u → u ∉ X → G.degree u ≤ Δ)
    (hk : k*(Δ*Δ+Δ+1) ≤ Cand.card) : ∃ Λ par, Λ.card = k ∧ Pendant G Λ par ∧ (∀ v ∈ Λ, par v ∈ Cand ∧ v = lf (par v)) ∧
      (∀ v ∉ X, ∀ u ∈ Λ.image par, ∀ u' ∈ Λ.image par, G.Adj v u → G.Adj v u' → u = u') ∧
      ∀ u ∈ Λ.image par, ∀ u' ∈ Λ.image par, ¬ G.Adj u u' := by
  obtain ⟨I, i1, i2, i3⟩ := exists_indep (r:=fun u v => G.Adj u v ∨ ∃ x, x ∉ X ∧ G.Adj u x ∧ G.Adj v x) (c:=Δ*Δ+Δ)
    (fun a b h => h.imp (fun h => h.symm) fun ⟨x, h2, h3, h4⟩ => ⟨x, h2, h4, h3⟩) _ Cand le_rfl fun v hv => by
      obtain ⟨_, _, h3, h4⟩ := h1 v hv
      have h5 : Cand.filter (fun u => G.Adj v u ∨ ∃ x, x ∉ X ∧ G.Adj v x ∧ G.Adj u x) ⊆
          ((G.neighborFinset v).filter fun x => x ∉ X).biUnion (fun x => G.neighborFinset x) ∪ G.neighborFinset v := fun u hu => by
        rcases (mem_filter.1 hu).2 with h6 | ⟨x, h6, h7, h8⟩
        · exact mem_union_right _ ((mem_neighborFinset _ _ _).2 h6)
        · exact mem_union_left _ (mem_biUnion.2 ⟨x, mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 h7, h6⟩, (mem_neighborFinset _ _ _).2 h8.symm⟩)
      refine le_trans (le_of_eq (by congr)) ((card_le_card h5).trans ((card_union_le _ _).trans (Nat.add_le_add (b:=Δ*Δ) ?_
        ((card_neighborFinset_eq_degree G v).le.trans h3))))
      refine (card_biUnion_le_card_mul _ _ Δ fun x hx => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · rw [card_neighborFinset_eq_degree]
        exact h4 x ((mem_neighborFinset _ _ _).1 (mem_filter.1 hx).1) (mem_filter.1 hx).2
      · refine (card_le_card (filter_subset _ _)).trans ?_
        rw [card_neighborFinset_eq_degree]; exact h3
  have i4 : k ≤ I.card := by
    refine Nat.le_of_mul_le_mul_right (c:=Δ*Δ+Δ+1) ?_ (Nat.succ_pos _)
    rw [Nat.mul_comm I.card]; exact hk.trans i2
  obtain ⟨J, j1, j2⟩ := exists_subset_card_eq i4
  have hJ {v} (hv : v ∈ J) := h1 v (i1 (j1 hv))
  have uniq {u v} (hu : u ∈ J) (hv : v ∈ J) (he : lf u = lf v) : u = v := by
    have h2 := (hJ hu).1
    rw [he] at h2
    exact leaf_only (hJ hv).1 (hJ hv).2.1 h2.symm
  let par : Fin (m+1) → Fin (m+1) := fun l => if h : ∃ u ∈ J, lf u = l then h.choose else l
  have hp {u} (hu : u ∈ J) : par (lf u) = u := by
    have h : ∃ u' ∈ J, lf u' = lf u := ⟨u, hu, rfl⟩
    simp only [par]; rw [dif_pos h]
    exact uniq h.choose_spec.1 hu h.choose_spec.2
  have hI : (J.image lf).image par = J := by
    rw [image_image]
    ext u
    refine ⟨fun h => ?_, fun h => mem_image.2 ⟨u, h, hp h⟩⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h
    show par (lf v) ∈ J
    rw [hp hv]; exact hv
  refine ⟨J.image lf, par, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn fun u hu v hv h => uniq hu hv h, j2]
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    rw [hp hu]; exact (hJ hu).1.symm
  · intro v hv w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    rw [hp hu]; exact leaf_only (hJ hu).1 (hJ hu).2.1 hw
  · intro v hv h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    rw [hp hu] at h
    obtain ⟨u', hu', h2⟩ := mem_image.1 h
    have h3 := lp_deg ht hm (v:=u) (mem_filter.2 ⟨mem_univ _, lf u, (hJ hu).1, (hJ hu).2.1⟩)
    rw [← h2, (hJ hu').2.1] at h3
    omega
  · intro v hv v' hv' h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hv)
    obtain ⟨u', hu', rfl⟩ := mem_image.1 (mem_coe.1 hv')
    rw [hp hu, hp hu'] at h; rw [h]
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    rw [hp hu]; exact ⟨i1 (j1 hu), rfl⟩
  · rw [hI]
    intro v hv u hu u' hu' h2 h3
    exact Classical.byContradiction fun h4 => i3 u (j1 hu) u' (j1 hu') h4 (.inr ⟨v, hv, h2.symm, h3.symm⟩)
  · rw [hI]
    intro u hu u' hu' h2
    exact i3 u (j1 hu) u' (j1 hu') h2.ne (.inl h2)

/-- Leaf parents with all side conditions. -/
def Cand (G : SimpleGraph (Fin (m+1))) (Pool X Rz O : Finset (Fin (m+1))) (rep lf : Fin (m+1) → Fin (m+1)) (Δ : ℕ)
    (Q : Fin (m+1) → Prop) : Finset (Fin (m+1)) :=
  Pool.filter fun v => (v ∉ X ∧ v ∉ Rz ∧ rep v ∉ O ∧ lf v ∉ X ∧ lf v ∉ Rz) ∧ (G.degree v ≤ Δ ∧ ∀ u, G.Adj v u → u ∉ X → G.degree u ≤ Δ) ∧ Q v

theorem mem_cand {Pool X Rz O : Finset (Fin (m+1))} {rep lf : Fin (m+1) → Fin (m+1)} {Δ : ℕ} {Q : Fin (m+1) → Prop} {v : Fin (m+1)} :
    v ∈ Cand G Pool X Rz O rep lf Δ Q ↔ v ∈ Pool ∧ (v ∉ X ∧ v ∉ Rz ∧ rep v ∉ O ∧ lf v ∉ X ∧ lf v ∉ Rz) ∧
      (G.degree v ≤ Δ ∧ ∀ u, G.Adj v u → u ∉ X → G.degree u ≤ Δ) ∧ Q v := mem_filter

theorem cand_count {Pool X HD Rz O : Finset (Fin (m+1))} {rep lf : Fin (m+1) → Fin (m+1)} {Δ : ℕ} {Q : Fin (m+1) → Prop}
    (hl : ∀ v ∈ Pool, G.Adj v (lf v) ∧ G.degree (lf v) = 1) (hX : HD ⊆ X) :
    Pool.card ≤ (Cand G Pool X Rz O rep lf Δ Q).card + 2*X.card + 2*Rz.card + (Omt X O rep).card +
      2*∑ v ∈ univ.filter (fun v => v ∉ HD ∧ Δ < G.degree v), G.degree v + (Pool.filter fun v => ¬ Q v).card := by
  obtain ⟨Hi, hHi⟩ : ∃ Hi, Hi = univ.filter (fun v => v ∉ HD ∧ Δ < G.degree v) := ⟨_, rfl⟩
  rw [← hHi]
  have hH {v} : v ∈ Hi ↔ v ∉ HD ∧ Δ < G.degree v := by rw [hHi, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have inj (Y : Finset (Fin (m+1))) : (Pool.filter fun v => lf v ∈ Y).card ≤ Y.card :=
    card_le_card_of_injOn lf (fun v hv => (mem_filter.1 hv).2) fun u hu v hv he => by
      have hu := hl u (mem_filter.1 hu).1
      have hv := hl v (mem_filter.1 hv).1
      have he : lf u = lf v := he
      rw [he] at hu
      exact leaf_only hv.1 hv.2 hu.1.symm
  have h1 : Pool ⊆ Cand G Pool X Rz O rep lf Δ Q ∪ X ∪ Rz ∪ Omt X O rep ∪ (Pool.filter fun v => lf v ∈ X) ∪
      (Pool.filter fun v => lf v ∈ Rz) ∪ Hi ∪ Hi.biUnion (fun u => G.neighborFinset u) ∪ (Pool.filter fun v => ¬ Q v) := fun v hv => by
    by_contra h2
    simp only [mem_union, not_or, Cand, mem_filter, mem_biUnion, mem_neighborFinset, hH, Frame.mem_omt, not_exists, not_and, not_not, not_lt] at h2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h2
    have h11 {u} (hu : u ∉ X) : u ∉ HD := fun h => hu (hX h)
    refine h2 hv ⟨h3, h4, h5 h3, h6 hv, h7 hv⟩ ⟨h8 (h11 h3), fun u hu hux => ?_⟩ (h10 hv)
    by_contra h12
    exact h9 u ⟨h11 hux, not_le.1 h12⟩ hu.symm
  have h2 : Hi.card ≤ ∑ v ∈ Hi, G.degree v := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun v hv => by have := (hH.1 hv).2; omega
  have h3 : (Hi.biUnion fun u => G.neighborFinset u).card ≤ ∑ v ∈ Hi, G.degree v :=
    card_biUnion_le.trans (le_of_eq (sum_congr rfl fun v _ => card_neighborFinset_eq_degree _ _))
  have h4 := inj X
  have h5 := inj Rz
  refine (card_le_card h1).trans ?_
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  have k1 := card_union_le (Cand G Pool X Rz O rep lf Δ Q ∪ X ∪ Rz ∪ Omt X O rep ∪ (Pool.filter fun v => lf v ∈ X) ∪
      (Pool.filter fun v => lf v ∈ Rz) ∪ Hi) (Hi.biUnion fun u => G.neighborFinset u)
  have k2 := card_union_le (Cand G Pool X Rz O rep lf Δ Q ∪ X ∪ Rz ∪ Omt X O rep ∪ (Pool.filter fun v => lf v ∈ X) ∪
      (Pool.filter fun v => lf v ∈ Rz)) Hi
  have k3 := card_union_le (Cand G Pool X Rz O rep lf Δ Q ∪ X ∪ Rz ∪ Omt X O rep ∪ (Pool.filter fun v => lf v ∈ X)) (Pool.filter fun v => lf v ∈ Rz)
  have k4 := card_union_le (Cand G Pool X Rz O rep lf Δ Q ∪ X ∪ Rz ∪ Omt X O rep) (Pool.filter fun v => lf v ∈ X)
  have k5 := card_union_le (Cand G Pool X Rz O rep lf Δ Q ∪ X ∪ Rz) (Omt X O rep)
  have k6 := card_union_le (Cand G Pool X Rz O rep lf Δ Q ∪ X) Rz
  have k7 := card_union_le (Cand G Pool X Rz O rep lf Δ Q) X
  omega

end LargeTrees.Place
