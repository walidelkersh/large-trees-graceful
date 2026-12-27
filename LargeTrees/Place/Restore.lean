import Graceful.Start
import LargeTrees.Reduction
import LargeTrees.Rows.Numbers

/-!
# Restoring the leaves (`parents.tex`, `finish.tex`: "Each row restores its parent's own leaf")

`Λ` is a set of leaves with different parents outside `Λ`. If the rest of the tree is labelled with
distinct labels and lengths, and the parent labels, unused labels and unused lengths split into rows
`(a, y, |a - y|)`, then the tree is graceful.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows
open scoped Classical

/-- A member of `T` is a sum of rows, read off part by part. -/
theorem rows_of_mem {S : Type} (O : Obj S) {M : Multiset S} (h : M ∈ O.T) :
    ∃ R : Multiset (S × S × S), (∀ e ∈ R, O.IsRow e.1 e.2.1 e.2.2) ∧
      M.filter (fun s => O.part s = 0) = R.map (fun e => e.1) ∧
      M.filter (fun s => O.part s = 1) = R.map (fun e => e.2.1) ∧
      M.filter (fun s => O.part s = 2) = R.map (fun e => e.2.2) := by
  induction h using AddSubmonoid.closure_induction with
  | mem M hM =>
    obtain ⟨a, y, d, hr, rfl⟩ := hM
    obtain ⟨h0, h1, h2, _⟩ := id hr
    refine ⟨{(a, y, d)}, fun e he => ?_, ?_, ?_, ?_⟩
    · rw [Multiset.mem_singleton.1 he]; exact hr
    all_goals simp [Multiset.filter_add, Multiset.filter_singleton, h0, h1, h2]
  | one => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | mul M N _ _ hM hN =>
    obtain ⟨R, r, r0, r1, r2⟩ := hM
    obtain ⟨R', r', r0', r1', r2'⟩ := hN
    refine ⟨R + R', fun e he => (Multiset.mem_add.1 he).elim (r e) (r' e), ?_, ?_, ?_⟩ <;>
      simp only [Multiset.filter_add, Multiset.map_add, *]

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {Λ : Finset (Fin (m+1))}
  {par : Fin (m+1) → Fin (m+1)} {g : Fin (m+1) → Fin (m+1)}

/-- Injective labels with injective lengths make a tree graceful. -/
theorem perm_of_valid (ht : G.IsTree) (h : Valid G univ g) : ∃ f : Equiv.Perm (Fin (m+1)), (∀ a, f a = g a) ∧
    Set.BijOn (Sym2.lift ⟨fun i j => ((f i).val - ((f j).val : ℤ)).natAbs, fun i j => by dsimp; omega⟩) ↑G.edgeFinset (Set.Icc 1 (m+1 - 1)) := by
  have hi : Function.Injective g := fun a b hab => h.inj (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab
  let f : Equiv.Perm (Fin (m+1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hi)
  refine ⟨f, fun _ => rfl, ?_⟩
  have hint : internal G univ = G.edgeFinset := by simp [internal]
  have hd : Set.InjOn (partialLength g) ↑G.edgeFinset := by rw [← hint]; exact h.diff
  have hm : Set.MapsTo (partialLength g) ↑G.edgeFinset (Set.Icc 1 (m+1-1)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      have ha : G.Adj i j := by simpa using he
      have hne : g i ≠ g j := fun hh => ha.ne (hi hh)
      have h1 : (g i).val ≠ (g j).val := fun hh => hne (Fin.ext hh)
      have h2 := (g i).isLt
      have h3 := (g j).isLt
      show 1 ≤ distLabel (g i) (g j) ∧ distLabel (g i) (g j) ≤ m+1-1
      unfold distLabel
      omega
  refine ⟨hm, hd, ?_⟩
  have hc := ht.card_edgeFinset
  rw [Fintype.card_fin] at hc
  have h4 : G.edgeFinset.image (partialLength g) = Icc 1 (m+1-1) := by
    refine eq_of_subset_of_card_le (fun d hd' => ?_) ?_
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hd'
      exact mem_Icc.2 (hm (mem_coe.2 he))
    · rw [card_image_of_injOn hd, Nat.card_Icc]; omega
  intro d hd'
  obtain ⟨e, he, h5⟩ := mem_image.1 (h4 ▸ mem_Icc.2 hd' : d ∈ G.edgeFinset.image (partialLength g))
  exact ⟨e, mem_coe.2 he, h5⟩

theorem graceful_of_valid (ht : G.IsTree) (h : Valid G univ g) : Graceful G := by
  obtain ⟨f, -, hf⟩ := perm_of_valid ht h
  exact ⟨f, hf⟩

/-- The three sets left by a labelling `g` of the vertices outside `Λ`. -/
def left (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1))) (par g : Fin (m+1) → Fin (m+1)) :
    Fin 3 → Finset ℕ
  | 0 => Λ.image fun v => (g (par v)).val
  | 1 => (univ \ Λᶜ.image g).image Fin.val
  | 2 => Icc 1 m \ lengths G Λᶜ g

/-- `Λ` consists of leaves with different parents, all outside `Λ`. -/
structure Pendant (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1)))
    (par : Fin (m+1) → Fin (m+1)) : Prop where
  adj : ∀ v ∈ Λ, G.Adj v (par v)
  only : ∀ v ∈ Λ, ∀ w, G.Adj v w → w = par v
  out : ∀ v ∈ Λ, par v ∉ Λ
  inj : Set.InjOn par ↑Λ

theorem graceful_of_rows (ht : G.IsTree) (hΛ : Pendant G Λ par) (hg : Valid G Λᶜ g)
    (h : (objs m (left G Λ par g)).val ∈ (num m).T) : Graceful G := by
  obtain ⟨R, hR, r0, r1, r2⟩ := rows_of_mem _ h
  have key (i : Fin 3) (s : Nm m) : s ∈ (objs m (left G Λ par g)).val.filter (fun s => (num m).part s = i) ↔
      s.1 = i ∧ s.2.val ∈ left G Λ par g i := by
    rw [Multiset.mem_filter, mem_val, objs, mem_filter]
    show ((s ∈ univ ∧ s.2.val ∈ left G Λ par g s.1) ∧ s.1 = i) ↔ _
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨mem_univ _, h1.symm ▸ h2⟩, h1⟩
  have nd (i : Fin 3) := (objs m (left G Λ par g)).nodup.filter (fun s => (num m).part s = i)
  have i0 : ∀ e ∈ R, ∀ e' ∈ R, e.1 = e'.1 → e = e' :=
    fun e he e' he' hh => Multiset.inj_on_of_nodup_map (r0 ▸ nd 0) e he e' he' hh
  have i1 : ∀ e ∈ R, ∀ e' ∈ R, e.2.1 = e'.2.1 → e = e' :=
    fun e he e' he' hh => Multiset.inj_on_of_nodup_map (r1 ▸ nd 1) e he e' he' hh
  have i2 : ∀ e ∈ R, ∀ e' ∈ R, e.2.2 = e'.2.2 → e = e' :=
    fun e he e' he' hh => Multiset.inj_on_of_nodup_map (r2 ▸ nd 2) e he e' he' hh
  have ex (v : Fin (m+1)) (hv : v ∈ Λ) : ∃ e ∈ R, e.1 = ((0 : Fin 3), g (par v)) := by
    have h1 := (key 0 (0, g (par v))).2 ⟨rfl, mem_image_of_mem _ hv⟩
    rw [r0] at h1
    exact Multiset.mem_map.1 h1
  choose! E hE hE0 using ex
  have y1 (v) (hv : v ∈ Λ) : (E v).2.1.1 = 1 ∧ (E v).2.1.2.val ∈ left G Λ par g 1 :=
    (key 1 _).1 (r1 ▸ Multiset.mem_map_of_mem _ (hE v hv))
  have y2 (v) (hv : v ∈ Λ) : (E v).2.2.1 = 2 ∧ (E v).2.2.2.val ∈ left G Λ par g 2 :=
    (key 2 _).1 (r2 ▸ Multiset.mem_map_of_mem _ (hE v hv))
  have inj (v w) (hv : v ∈ Λ) (hw : w ∈ Λ) (he : E v = E w) : v = w := by
    have h1 := (hE0 v hv).symm.trans ((congrArg _ he).trans (hE0 w hw))
    have h2 : g (par v) = g (par w) := (Prod.ext_iff.1 h1).2
    exact hΛ.inj hv hw (hg.inj (by simpa using hΛ.out v hv) (by simpa using hΛ.out w hw) h2)
  let f : Fin (m+1) → Fin (m+1) := fun v => if v ∈ Λ then (E v).2.1.2 else g v
  have fin (v) (hv : v ∈ Λ) : f v = (E v).2.1.2 := if_pos hv
  have fout (v) (hv : v ∉ Λ) : f v = g v := if_neg hv
  have new (v) (hv : v ∈ Λ) (w) (hw : w ∉ Λ) : f v ≠ f w := by
    rw [fin v hv, fout w hw]
    intro hh
    obtain ⟨x, hx, hx'⟩ := mem_image.1 (y1 v hv).2
    rw [Fin.ext hx', hh] at hx
    exact (mem_sdiff.1 hx).2 (mem_image_of_mem _ (mem_compl.2 hw))
  have len (v) (hv : v ∈ Λ) : distLabel (f v) (g (par v)) = (E v).2.2.2.val := by
    have h1 := (hR _ (hE v hv)).2.2.2
    rw [hE0 v hv] at h1
    rw [fin v hv, ← show _ = (E v).2.2.2.val from h1]
    show ((((E v).2.1.2.val : ℕ) : ℤ) - (g (par v)).val).natAbs =
      (((g (par v)).val : ℤ) - (E v).2.1.2.val).natAbs
    omega
  -- every edge is an old one or `s(v, par v)`
  have edge (e) (he : e ∈ internal G univ) :
      (e ∈ internal G Λᶜ ∧ partialLength f e = partialLength g e) ∨
        ∃ v ∈ Λ, e = s(v, par v) ∧ partialLength f e = (E v).2.2.2.val := by
    have he' : e ∈ G.edgeFinset := (mem_inter.1 he).1
    induction e using Sym2.inductionOn with
    | _ i j =>
      have ha : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he')
      by_cases hi : i ∈ Λ
      · right
        have h1 := hΛ.only i hi j ha
        subst h1
        refine ⟨i, hi, rfl, ?_⟩
        show distLabel (f i) (f (par i)) = _
        rw [fout _ (hΛ.out i hi), len i hi]
      by_cases hj : j ∈ Λ
      · right
        have h1 := hΛ.only j hj i ha.symm
        subst h1
        refine ⟨j, hj, Sym2.eq_swap, ?_⟩
        rw [Sym2.eq_swap]
        show distLabel (f j) (f (par j)) = _
        rw [fout _ (hΛ.out j hj), len j hj]
      · left
        refine ⟨mem_inter.2 ⟨he', mk_mem_sym2_iff.2 ⟨mem_compl.2 hi, mem_compl.2 hj⟩⟩, ?_⟩
        show distLabel (f i) (f j) = distLabel (g i) (g j)
        rw [fout i hi, fout j hj]
  have old (e) (he : e ∈ internal G Λᶜ) (v) (hv : v ∈ Λ) :
      partialLength g e ≠ (E v).2.2.2.val := fun hh =>
    (mem_sdiff.1 (y2 v hv).2).2 (hh ▸ mem_image_of_mem _ he)
  refine graceful_of_valid (g:=f) ht ⟨fun v _ w _ hh => ?_, fun e he e' he' hh => ?_⟩
  · by_cases hv : v ∈ Λ <;> by_cases hw : w ∈ Λ
    · rw [fin v hv, fin w hw] at hh
      exact inj v w hv hw (i1 _ (hE v hv) _ (hE w hw)
        (Prod.ext ((y1 v hv).1.trans (y1 w hw).1.symm) hh))
    · exact absurd hh (new v hv w hw)
    · exact absurd hh.symm (new w hw v hv)
    · rw [fout v hv, fout w hw] at hh
      exact hg.inj (by simpa using hv) (by simpa using hw) hh
  · rcases edge e (mem_coe.1 he) with ⟨h1, h2⟩ | ⟨v, hv, h1, h2⟩ <;>
      rcases edge e' (mem_coe.1 he') with ⟨h1', h2'⟩ | ⟨w, hw, h1', h2'⟩
    · exact hg.diff (mem_coe.2 h1) (mem_coe.2 h1') (h2.symm.trans (hh.trans h2'))
    · exact absurd (h2.symm.trans (hh.trans h2')) (old e h1 w hw)
    · exact absurd (h2'.symm.trans (hh.symm.trans h2)) (old e' h1' v hv)
    · have h3 : (E v).2.2 = (E w).2.2 := Prod.ext ((y2 v hv).1.trans (y2 w hw).1.symm)
        (Fin.ext (h2.symm.trans (hh.trans h2')))
      rw [h1, h1', inj v w hv hw (i2 _ (hE v hv) _ (hE w hw) h3)]

end LargeTrees.Place
