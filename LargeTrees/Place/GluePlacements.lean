import Mathlib
import Graceful.GreedyStep

/-!
# Gluing placements

`Glue.valid`: pairwise compatible placements over a fixed valid start give a valid labelling.
`repair`: missing lengths are supplied one at a time by prepared vertices with a free neighbour.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

variable {m : ℕ} {E : Type} {G : SimpleGraph (Fin (m+1))} {Y₀ : Finset (Fin (m+1))}
  {f₀ : Fin (m+1) → Fin (m+1)} {M : Finset E} {Z : E → Finset (Fin (m+1))}
  {g : E → Fin (m+1) → Fin (m+1)}

/-- `g` on `Z`, else `f`. -/
def over (f : Fin (m+1) → Fin (m+1)) (Z : Finset (Fin (m+1))) (g : Fin (m+1) → Fin (m+1)) :
    Fin (m+1) → Fin (m+1) := fun v => if v ∈ Z then g v else f v

/-- Lengths added by a placement. -/
def fresh (G : SimpleGraph (Fin (m+1))) (Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1))
    (Z : Finset (Fin (m+1))) (g : Fin (m+1) → Fin (m+1)) : Finset ℕ :=
  (internal G (Y₀ ∪ Z) \ internal G Y₀).image (partialLength (over f₀ Z g))

structure Glue (G : SimpleGraph (Fin (m+1))) (Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1))
    (M : Finset E) (Z : E → Finset (Fin (m+1))) (g : E → Fin (m+1) → Fin (m+1)) : Prop where
  base : Valid G Y₀ f₀
  out : ∀ e ∈ M, Disjoint (Z e) Y₀
  ok : ∀ e ∈ M, Valid G (Y₀ ∪ Z e) (over f₀ (Z e) (g e))
  apart : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint (Z e) (Z e')
  sep : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ u ∈ Z e, ∀ v ∈ Z e', ¬ G.Adj u v
  labels : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint ((Z e).image (g e)) ((Z e').image (g e'))
  lens : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
    Disjoint (fresh G Y₀ f₀ (Z e) (g e)) (fresh G Y₀ f₀ (Z e') (g e'))

/-- The glued labelling. -/
def glued (f₀ : Fin (m+1) → Fin (m+1)) (M : Finset E) (Z : E → Finset (Fin (m+1)))
    (g : E → Fin (m+1) → Fin (m+1)) (v : Fin (m+1)) : Fin (m+1) :=
  if h : ∃ e, e ∈ M ∧ v ∈ Z e then g h.choose v else f₀ v

namespace Glue

theorem at_mem (h : Glue G Y₀ f₀ M Z g) {e : E} (he : e ∈ M) {v : Fin (m+1)} (hv : v ∈ Z e) :
    glued f₀ M Z g v = g e v := by
  have h1 : ∃ e, e ∈ M ∧ v ∈ Z e := ⟨e, he, hv⟩
  unfold glued
  rw [dif_pos h1]
  by_cases h2 : h1.choose = e
  · rw [h2]
  · exact absurd hv (disjoint_left.1 (h.apart _ h1.choose_spec.1 _ he h2) h1.choose_spec.2)

theorem off {v : Fin (m+1)} (hv : ∀ e ∈ M, v ∉ Z e) : glued f₀ M Z g v = f₀ v :=
  dif_neg fun ⟨e, he, h⟩ => hv e he h

theorem start (h : Glue G Y₀ f₀ M Z g) {v : Fin (m+1)} (hv : v ∈ Y₀) : glued f₀ M Z g v = f₀ v :=
  off fun e he h1 => disjoint_left.1 (h.out e he) h1 hv

theorem agree (h : Glue G Y₀ f₀ M Z g) {e : E} (he : e ∈ M) :
    Set.EqOn (glued f₀ M Z g) (over f₀ (Z e) (g e)) ↑(Y₀ ∪ Z e) := fun v hv => by
  unfold over
  split
  next h1 => exact h.at_mem he h1
  next h1 => exact h.start ((mem_union.1 (mem_coe.1 hv)).resolve_right h1)

theorem split (h : Glue G Y₀ f₀ M Z g) {a : Sym2 (Fin (m+1))}
    (ha : a ∈ internal G (Y₀ ∪ M.biUnion Z)) :
    a ∈ internal G Y₀ ∨ ∃ e ∈ M, a ∈ internal G (Y₀ ∪ Z e) := by
  induction a using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨h1, h2⟩ := mem_inter.1 ha
    obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.1 h2
    have hadj : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 h1)
    rcases mem_union.1 hi with hi | hi <;> rcases mem_union.1 hj with hj | hj
    · exact Or.inl (mem_inter.2 ⟨h1, mk_mem_sym2_iff.2 ⟨hi, hj⟩⟩)
    · obtain ⟨e, he, hj⟩ := mem_biUnion.1 hj
      exact Or.inr ⟨e, he, mem_inter.2 ⟨h1, mk_mem_sym2_iff.2 ⟨mem_union_left _ hi, mem_union_right _ hj⟩⟩⟩
    · obtain ⟨e, he, hi⟩ := mem_biUnion.1 hi
      exact Or.inr ⟨e, he, mem_inter.2 ⟨h1, mk_mem_sym2_iff.2 ⟨mem_union_right _ hi, mem_union_left _ hj⟩⟩⟩
    · obtain ⟨e, he, hi⟩ := mem_biUnion.1 hi
      obtain ⟨e', he', hj⟩ := mem_biUnion.1 hj
      by_cases hee : e = e'
      · subst hee
        exact Or.inr ⟨e, he, mem_inter.2 ⟨h1, mk_mem_sym2_iff.2
          ⟨mem_union_right _ hi, mem_union_right _ hj⟩⟩⟩
      · exact absurd hadj (h.sep e he e' he' hee i hi j hj)

theorem sub {e : E} (he : e ∈ M) : Y₀ ∪ Z e ⊆ Y₀ ∪ M.biUnion Z :=
  union_subset_union Subset.rfl (subset_biUnion_of_mem Z he)

theorem len_eq (h : Glue G Y₀ f₀ M Z g) {e : E} (he : e ∈ M) {a : Sym2 (Fin (m+1))}
    (ha : a ∈ internal G (Y₀ ∪ Z e)) :
    partialLength (glued f₀ M Z g) a = partialLength (over f₀ (Z e) (g e)) a :=
  same_length G (h.agree he) ha

/-- **Compatible placements glue.** -/
theorem valid (h : Glue G Y₀ f₀ M Z g) : Valid G (Y₀ ∪ M.biUnion Z) (glued f₀ M Z g) := by
  refine ⟨fun u hu v hv huv => ?_, fun a ha b hb hab => ?_⟩
  · have same {e : E} (he : e ∈ M) (h1 : u ∈ Y₀ ∪ Z e) (h2 : v ∈ Y₀ ∪ Z e) : u = v :=
      (h.ok e he).inj (mem_coe.2 h1) (mem_coe.2 h2)
        ((h.agree he (mem_coe.2 h1)).symm.trans (huv.trans (h.agree he (mem_coe.2 h2))))
    rcases mem_union.1 (mem_coe.1 hu) with hu | hu <;> rcases mem_union.1 (mem_coe.1 hv) with hv | hv
    · exact h.base.inj (mem_coe.2 hu) (mem_coe.2 hv) ((h.start hu).symm.trans (huv.trans (h.start hv)))
    · obtain ⟨e, he, hv⟩ := mem_biUnion.1 hv
      exact same he (mem_union_left _ hu) (mem_union_right _ hv)
    · obtain ⟨e, he, hu⟩ := mem_biUnion.1 hu
      exact same he (mem_union_right _ hu) (mem_union_left _ hv)
    · obtain ⟨e, he, hu⟩ := mem_biUnion.1 hu
      obtain ⟨e', he', hv⟩ := mem_biUnion.1 hv
      by_cases hee : e = e'
      · subst hee; exact same he (mem_union_right _ hu) (mem_union_right _ hv)
      · refine absurd (mem_image_of_mem (g e') hv) (disjoint_left.1 (h.labels e he e' he' hee) ?_)
        rw [← h.at_mem he' hv, ← huv, h.at_mem he hu]
        exact mem_image_of_mem _ hu
  · have ha := h.split (mem_coe.1 ha)
    have hb := h.split (mem_coe.1 hb)
    have same {e : E} (he : e ∈ M) (h1 : a ∈ internal G (Y₀ ∪ Z e)) (h2 : b ∈ internal G (Y₀ ∪ Z e)) :
        a = b := (h.ok e he).diff (mem_coe.2 h1) (mem_coe.2 h2)
          ((h.len_eq he h1).symm.trans (hab.trans (h.len_eq he h2)))
    have up {e : E} {c : Sym2 (Fin (m+1))} (hc : c ∈ internal G Y₀) : c ∈ internal G (Y₀ ∪ Z e) :=
      internal_mono G subset_union_left hc
    have old {c : Sym2 (Fin (m+1))} (hc : c ∈ internal G Y₀) :
        partialLength (glued f₀ M Z g) c = partialLength f₀ c :=
      same_length G (fun v hv => h.start (mem_coe.1 hv)) hc
    by_cases h1 : a ∈ internal G Y₀
    · rcases hb with hb | ⟨e, he, hb⟩
      · exact h.base.diff (mem_coe.2 h1) (mem_coe.2 hb) ((old h1).symm.trans (hab.trans (old hb)))
      · exact same he (up h1) hb
    · obtain ⟨e, he, ha⟩ := ha.resolve_left h1
      by_cases h2 : b ∈ internal G Y₀
      · exact same he ha (up h2)
      · obtain ⟨e', he', hb⟩ := hb.resolve_left h2
        by_cases hee : e = e'
        · subst hee; exact same he ha hb
        · refine absurd (mem_image_of_mem _ (mem_sdiff.2 ⟨hb, h2⟩))
            (disjoint_left.1 (h.lens e he e' he' hee) ?_)
          rw [← h.len_eq he' hb, ← hab, h.len_eq he ha]
          exact mem_image_of_mem _ (mem_sdiff.2 ⟨ha, h1⟩)

theorem lengths_eq (h : Glue G Y₀ f₀ M Z g) : lengths G (Y₀ ∪ M.biUnion Z) (glued f₀ M Z g) =
    lengths G Y₀ f₀ ∪ M.biUnion fun e => fresh G Y₀ f₀ (Z e) (g e) := by
  have old {c : Sym2 (Fin (m+1))} (hc : c ∈ internal G Y₀) :
      partialLength (glued f₀ M Z g) c = partialLength f₀ c :=
    same_length G (fun v hv => h.start (mem_coe.1 hv)) hc
  ext d
  rw [mem_union, mem_biUnion]
  constructor
  · intro hd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
    by_cases h1 : a ∈ internal G Y₀
    · exact Or.inl (mem_image.2 ⟨a, h1, (old h1).symm⟩)
    · obtain ⟨e, he, ha⟩ := (h.split ha).resolve_left h1
      exact Or.inr ⟨e, he, mem_image.2 ⟨a, mem_sdiff.2 ⟨ha, h1⟩, (h.len_eq he ha).symm⟩⟩
  · rintro (hd | ⟨e, he, hd⟩)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
      exact mem_image.2 ⟨a, internal_mono G subset_union_left ha, old ha⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
      have ha := (mem_sdiff.1 ha).1
      exact mem_image.2 ⟨a, internal_mono G (sub he) ha, h.len_eq he ha⟩

end Glue

/-- **Repairs.** Every `h ∈ B` is a missing length; `R h` lists labels for the free neighbour `n r` of
a prepared vertex `r` that realise it. -/
theorem repair {Y : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)} (hf : Valid G Y f)
    {R : Finset (Fin (m+1))} {n : Fin (m+1) → Fin (m+1)} (hn : Set.InjOn n ↑R)
    (hR : ∀ r ∈ R, n r ∉ Y ∧ previous G Y (n r) = {r}) (hsep : ∀ r ∈ R, ∀ r' ∈ R, ¬ G.Adj (n r) (n r'))
    {P : Finset (Fin (m+1))} (hP : Disjoint P (Y.image f)) :
    ∀ B : Finset ℕ, Disjoint B (lengths G Y f) →
      (∀ d ∈ B, 2*B.card ≤ (R.filter fun r => ∃ x ∈ P, distLabel x (f r) = d).card) →
      (∀ d ∈ B, ∀ x ∈ P, (R.filter fun r => distLabel x (f r) = d).card ≤ 1) →
      ∃ (Q : Finset (Fin (m+1))) (k : Fin (m+1) → Fin (m+1)), Q ⊆ R ∧ Q.card = B.card ∧
        Extension G Y (Y ∪ Q.image n) f k P B ∧ B ⊆ lengths G (Y ∪ Q.image n) k := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ _ _
    refine ⟨∅, f, empty_subset _, rfl, ?_, empty_subset _⟩
    rw [image_empty, union_empty]
    exact ⟨Subset.rfl, hf, fun _ _ => rfl, fun v h1 h2 => absurd h1 h2, fun e h1 h2 => absurd h1 h2⟩
  | @insert d B hd ih =>
    intro hB hc h1
    rw [card_insert_of_not_mem hd] at hc
    obtain ⟨hdl, hB'⟩ := disjoint_insert_left.1 hB
    obtain ⟨Q, k, hQ, hQc, hk, hl⟩ := ih hB' (fun d' hd' => le_trans (by omega)
      (hc d' (mem_insert_of_mem hd'))) fun d' hd' => h1 d' (mem_insert_of_mem hd')
    set A := Y ∪ Q.image n with hA
    -- a prepared vertex not yet used, with an unused label
    let U := Q ∪ ((Q.image fun r => k (n r)) ∩ P).biUnion fun x => R.filter fun r => distLabel x (f r) = d
    have hU : U.card ≤ 2*B.card := by
      refine (card_union_le _ _).trans ?_
      have h2 : (((Q.image fun r => k (n r)) ∩ P).biUnion fun x =>
          R.filter fun r => distLabel x (f r) = d).card ≤ Q.card*1 :=
        card_biUnion_le_card_mul _ _ _ (fun x hx => h1 d (mem_insert_self _ _) x (mem_inter.1 hx).2) |>.trans
          (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans card_image_le))
      omega
    obtain ⟨r, hr, hrU⟩ := exists_mem_not_mem_of_card_lt_card
      (lt_of_le_of_lt hU (lt_of_lt_of_le (by omega) (hc d (mem_insert_self _ _))))
    obtain ⟨hrR, x, hxP, hxd⟩ := mem_filter.1 hr
    have hrQ : r ∉ Q := fun h => hrU (mem_union_left _ h)
    have hxQ : x ∉ Q.image fun r => k (n r) := fun h => hrU (mem_union_right _ (mem_biUnion.2
      ⟨x, mem_inter.2 ⟨h, hxP⟩, mem_filter.2 ⟨hrR, hxd⟩⟩))
    have hrY : r ∈ Y := (mem_inter.1 ((hR r hrR).2 ▸ mem_singleton_self r)).1
    have hv : n r ∉ A := by
      rw [hA, mem_union, not_or]
      refine ⟨(hR r hrR).1, fun h => ?_⟩
      obtain ⟨r', hr', he⟩ := mem_image.1 h
      exact hrQ (hn (mem_coe.2 (hQ hr')) (mem_coe.2 hrR) he ▸ hr')
    have hprev : previous G A (n r) = {r} := by
      rw [← (hR r hrR).2]
      ext i
      simp only [previous, mem_inter, hA, mem_union]
      constructor
      · rintro ⟨hi | hi, h2⟩
        · exact ⟨hi, h2⟩
        · obtain ⟨r', hr', rfl⟩ := mem_image.1 hi
          exact absurd ((G.mem_neighborFinset _ _).1 h2) (hsep r hrR r' (hQ hr'))
      · exact fun h => ⟨Or.inl h.1, h.2⟩
    have hkr : k r = f r := hk.agree (mem_coe.2 hrY)
    have hxA : x ∉ A.image k := by
      intro h
      obtain ⟨u, hu, he⟩ := mem_image.1 h
      rcases mem_union.1 hu with hu | hu
      · refine disjoint_left.1 hP hxP (mem_image.2 ⟨u, hu, ?_⟩)
        rw [← hk.agree (mem_coe.2 hu), he]
      · obtain ⟨r', hr', rfl⟩ := mem_image.1 hu
        exact hxQ (mem_image.2 ⟨r', hr', he⟩)
    have hdA : d ∉ lengths G A k := by
      intro h
      obtain ⟨e, he, h2⟩ := mem_image.1 h
      by_cases h3 : e ∈ internal G Y
      · exact hdl (mem_image.2 ⟨e, h3, by rw [← h2, same_length G hk.agree h3]⟩)
      · exact hd (h2 ▸ hk.dif e he h3)
    have hk' : Extension G Y A f k P (insert d B) :=
      ⟨hk.sub, hk.ok, hk.agree, hk.pos, fun e h2 h3 => mem_insert_of_mem (hk.dif e h2 h3)⟩
    have step : Extension G A (insert (n r) A) k (update k (n r) x) P (insert d B) := by
      refine hk.ok.step hv hxA ?_ ?_
      · rw [hprev, image_singleton, hkr]
        refine mem_filter.2 ⟨hxP, fun y hy => ?_, fun a ha b hb _ => ?_⟩
        · rw [mem_singleton.1 hy, hxd]; exact mem_insert_self _ _
        · rw [mem_singleton.1 (mem_coe.1 ha), mem_singleton.1 (mem_coe.1 hb)]
      · intro i hi
        rw [hprev] at hi
        rw [mem_singleton.1 hi, hkr, hxd]; exact hdA
    have hset : Y ∪ (insert r Q).image n = insert (n r) A := by
      rw [image_insert, hA, union_insert]
    refine ⟨insert r Q, update k (n r) x, insert_subset hrR hQ, ?_, ?_, ?_⟩
    · rw [card_insert_of_not_mem hrQ, card_insert_of_not_mem hd, hQc]
    · rw [hset]; exact hk'.chain step
    · rw [hset]
      intro d' hd'
      rcases mem_insert.1 hd' with rfl | hd'
      · refine mem_image.2 ⟨s(n r, r), mem_inter.2 ⟨mem_edgeFinset.2 (G.mem_edgeSet.2 ?_),
          mk_mem_sym2_iff.2 ⟨mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ hrY)⟩⟩, ?_⟩
        · exact (G.mem_neighborFinset _ _).1 (mem_inter.1 ((hR r hrR).2 ▸ mem_singleton_self r)).2
        · show distLabel (update k (n r) x (n r)) (update k (n r) x r) = d'
          rw [update_self, update_of_ne (fun he : r = n r => (hR r hrR).1 (he ▸ hrY)), hkr, hxd]
      · obtain ⟨e, he, h2⟩ := mem_image.1 (hl hd')
        exact mem_image.2 ⟨e, internal_mono G (subset_insert _ _) he, by
          rw [same_length G step.agree he, h2]⟩

end LargeTrees.Place
