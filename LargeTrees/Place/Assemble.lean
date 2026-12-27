import LargeTrees.Place.Closure
import LargeTrees.Place.GluePlacements
import LargeTrees.Place.Tokens

/-!
# From a matching of placements to the state before the greedy step
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding Function LargeTrees.Rows
open scoped Classical

variable {m H : ℕ} {C : Colours m H} {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph (Fin (m+1))} {Λ Y₀ : Finset (Fin (m+1))} {par f₀ : Fin (m+1) → Fin (m+1)}
  {s : E → Finset (Tok m H ι)} {Z : E → Finset (Fin (m+1))} {g : E → Fin (m+1) → Fin (m+1)}

/-- Placements `e` of the vertices `Z e` with labels `g e`, and the tokens they use. -/
structure Pieces (C : Colours m H) (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1)))
    (par : Fin (m+1) → Fin (m+1)) (Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1))
    (s : E → Finset (Tok m H ι)) (Z : E → Finset (Fin (m+1)))
    (g : E → Fin (m+1) → Fin (m+1)) : Prop where
  base : Valid G Y₀ f₀
  sub₀ : Y₀ ⊆ Λᶜ
  zero : ∃ v ∈ Y₀, (f₀ v).val = 0
  par₀ : ∀ v ∈ Λ, par v ∉ Y₀
  sub : ∀ e, Z e ⊆ Λᶜ
  out : ∀ e, Disjoint (Z e) Y₀
  ok : ∀ e, Valid G (Y₀ ∪ Z e) (over f₀ (Z e) (g e))
  lab : ∀ e, ∀ v ∈ Z e, ∃ t ∈ s e, ((1, g e v) : Nm m) ∈ C.own t
  len : ∀ e, ∀ d ∈ fresh G Y₀ f₀ (Z e) (g e), ∃ t ∈ s e, (ob 2 d : Nm m) ∈ C.own t
  par : ∀ e, ∀ v ∈ Λ, par v ∈ Z e → Tok.A (g e (par v)) ∈ s e
  sep : ∀ e e', Disjoint (s e) (s e') → Disjoint (Z e) (Z e') ∧ ∀ u ∈ Z e, ∀ v ∈ Z e', ¬ G.Adj u v

theorem fresh_le {Z' : Finset (Fin (m+1))} {g' : Fin (m+1) → Fin (m+1)} {d : ℕ}
    (hd : d ∈ fresh G Y₀ f₀ Z' g') : d ≤ m := by
  obtain ⟨a, _, rfl⟩ := mem_image.1 hd
  induction a using Sym2.inductionOn with
  | _ i j => exact dist_le _ _

omit [Fintype E] [Fintype ι] in
theorem Pieces.glue (hP : Pieces C G Λ par Y₀ f₀ s Z g) {M : Finset E} (hM : Matching s M)
    {y : Fin (m+1) → Col H} (hav : ∀ e ∈ M, ∀ t ∈ s e, C.av y t) : Glue G Y₀ f₀ M Z g := by
  have clash {e e' : E} (he : e ∈ M) (he' : e' ∈ M) (hne : e ≠ e') {t t' : Tok m H ι} (ht : t ∈ s e)
      (ht' : t' ∈ s e') {o : Nm m} (h1 : o ∈ C.own t) (h2 : o ∈ C.own t') : False := by
    by_cases htt : t = t'
    · subst htt; exact disjoint_left.1 (hM e he e' he' hne) ht ht'
    · exact disjoint_left.1 (Colours.own_disj (hav e he t ht) (hav e' he' t' ht') htt) h1 h2
  refine ⟨hP.base, fun e _ => hP.out e, fun e _ => hP.ok e,
    fun e he e' he' hne => (hP.sep e e' (hM e he e' he' hne)).1,
    fun e he e' he' hne => (hP.sep e e' (hM e he e' he' hne)).2, fun e he e' he' hne => ?_,
    fun e he e' he' hne => ?_⟩
  · rw [disjoint_left]
    intro x h1 h2
    obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
    obtain ⟨v, hv, hvu⟩ := mem_image.1 h2
    obtain ⟨t, ht, h3⟩ := hP.lab e u hu
    obtain ⟨t', ht', h4⟩ := hP.lab e' v hv
    rw [hvu] at h4
    exact clash he he' hne ht ht' h3 h4
  · rw [disjoint_left]
    intro d h1 h2
    obtain ⟨t, ht, h3⟩ := hP.len e d h1
    obtain ⟨t', ht', h4⟩ := hP.len e' d h2
    exact clash he he' hne ht ht' h3 h4

/-- Prepared vertices `r` of the start, with a free neighbour `n r`. -/
structure Ready (G : SimpleGraph (Fin (m+1))) (Λ Y₀ : Finset (Fin (m+1)))
    (Z : E → Finset (Fin (m+1))) (R : Finset (Fin (m+1))) (n : Fin (m+1) → Fin (m+1)) : Prop where
  inj : Set.InjOn n ↑R
  mem : ∀ r ∈ R, r ∈ Y₀ ∧ G.Adj (n r) r ∧ n r ∈ Λᶜ ∧ n r ∉ Y₀ ∧ ∀ e, n r ∉ Z e
  only : ∀ r ∈ R, ∀ u, G.Adj (n r) u → u ≠ r → u ∉ Y₀ ∧ ∀ e, u ∉ Z e
  sep : ∀ r ∈ R, ∀ r' ∈ R, ¬ G.Adj (n r) (n r')

omit [Fintype E] [Fintype ι] in
/-- **The state before the greedy step.** -/
theorem assemble (ht : G.IsTree) (hΛ : Pendant G Λ par) (hP : Pieces C G Λ par Y₀ f₀ s Z g) {M : Finset E} (hM : Matching s M)
    {y : Fin (m+1) → Col H} (hav : ∀ e ∈ M, ∀ t ∈ s e, C.av y t)
    {G₀ : Finset (Nm m)} (hG₀ : G₀ = drawn (Colours.sel H) y) (hbase : ∀ o ∈ G₀, 1 ≤ o.2.val)
    {R : Finset (Fin (m+1))} {n : Fin (m+1) → Fin (m+1)} (hR : Ready G Λ Y₀ Z R n)
    {J : ℕ} (hJ : 2*J ≤ m) {ρ₁ : ℝ} {Y₁ : Finset (Fin (m+1))} (hY₁ : Y₁ = Y₀ ∪ M.biUnion Z)
    {F : Fin (m+1) → Fin (m+1)} (hF : F = glued f₀ M Z g)
    {B : Finset ℕ} (hB : B = (Icc 1 m).filter fun d => m < d + J ∧ d ∉ lengths G Y₁ F)
    (small : (Y₀.card : ℝ) + B.card ≤ ρ₁*J)
    (free : ((Λᶜ \ Y₁).card : ℝ) ≤ ρ₁*m)
    (anch : ((univ.filter fun o : Nm m => o ∈ G₀ ∧ o.1 = 0).card : ℝ) ≤
      ((univ.filter fun u => u ∈ Λ.image par ∧ u ∈ Y₁).card : ℝ) + ρ₁*J)
    (len : ∀ k, J ≤ k → k ≤ m → (((Icc 1 m).filter fun d =>
      m - d ≤ k ∧ d ∉ lengths G Y₁ F ∧ (ob 2 d : Nm m) ∉ G₀).card : ℝ) ≤ ρ₁*k)
    (ord : ∀ Q ⊆ R, ∀ v ∈ Λᶜ \ (Y₁ ∪ Q.image n), (previous G (Y₁ ∪ Q.image n) v).card ≤ 2)
    (rep : ∀ d ∈ B, 2*B.card ≤ (R.filter fun r => ∃ x : Fin (m+1), ((ob 1 x.val : Nm m) ∈ G₀ ∧
      x ∉ Y₀.image f₀) ∧ distLabel x (f₀ r) = d).card)
    (parity : (∃ v ∈ Λᶜ, Even (G.degree v) ∧ v ∉ Y₁ ∧ v ∉ R.image n) ∨
      ((∀ v ∈ Λᶜ, Even (G.degree v) → v ∈ Y₀) ∧
        (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (f₀ v).val) % 2 = 0)) :
    ∃ Y f, Stage G Λ par J ρ₁ G₀ Y f := by
  have hgl := hP.glue hM hav
  have hval : Valid G Y₁ F := by rw [hY₁, hF]; exact hgl.valid
  have hF0 {v} (hv : v ∈ Y₀) : F v = f₀ v := by rw [hF]; exact hgl.start hv
  have hF1 {e} (he : e ∈ M) {v} (hv : v ∈ Z e) : F v = g e v := by rw [hF]; exact hgl.at_mem he hv
  have hY0 : Y₀ ⊆ Y₁ := by rw [hY₁]; exact subset_union_left
  have hmem {v} (hv : v ∈ Y₁) : v ∈ Y₀ ∨ ∃ e ∈ M, v ∈ Z e := by
    rw [hY₁] at hv
    exact (mem_union.1 hv).imp_right fun h => mem_biUnion.1 h
  have hfree {e} (he : e ∈ M) {v} (hv : v ∈ Z e) : (ob 1 (F v).val : Nm m) ∉ G₀ := by
    obtain ⟨t, ht, h1⟩ := hP.lab e v hv
    rw [ob_fin, hF1 he hv, hG₀]
    exact disjoint_left.1 (Colours.own_free (hav e he t ht)) h1
  have hlen {d} (hd : d ∈ lengths G Y₁ F) (hd' : d ∉ lengths G Y₀ f₀) : (ob 2 d : Nm m) ∉ G₀ := by
    rw [hY₁, hF, hgl.lengths_eq, mem_union, mem_biUnion] at hd
    obtain ⟨e, he, hd⟩ := hd.resolve_left hd'
    obtain ⟨t, ht, h1⟩ := hP.len e d hd
    rw [hG₀]
    exact disjoint_left.1 (Colours.own_free (hav e he t ht)) h1
  let P : Finset (Fin (m+1)) := univ.filter fun x => (ob 1 x.val : Nm m) ∈ G₀ ∧ x ∉ Y₀.image f₀
  have hPd : Disjoint P (Y₁.image F) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx'
    rcases hmem hv with hv | ⟨e, he, hv⟩
    · exact h2 (mem_image.2 ⟨v, hv, (hF0 hv).symm⟩)
    · exact hfree he hv h1
  have hBd : Disjoint B (lengths G Y₁ F) := by
    rw [disjoint_left, hB]
    exact fun d hd => (mem_filter.1 hd).2.2
  have hRF {r} (hr : r ∈ R) : F r = f₀ r := hF0 (hR.mem r hr).1
  obtain ⟨Q, k, hQ, hQc, hk, hl⟩ := repair hval hR.inj (fun r hr => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hR.mem r hr
      have h6 : n r ∉ Y₁ := fun h => (hmem h).elim h4 fun ⟨e, _, h7⟩ => h5 e h7
      refine ⟨h6, ?_⟩
      ext u
      rw [mem_singleton]
      constructor
      · intro hu
        obtain ⟨h7, h8⟩ := mem_inter.1 hu
        by_contra hne
        obtain ⟨h9, h10⟩ := hR.only r hr u ((G.mem_neighborFinset _ _).1 h8) hne
        exact (hmem h7).elim h9 fun ⟨e, _, h11⟩ => h10 e h11
      · rintro rfl
        exact mem_inter.2 ⟨hY0 h1, (G.mem_neighborFinset _ _).2 h2⟩) hR.sep hPd B hBd
    (fun d hd => (rep d hd).trans (card_le_card fun r hr => by
      obtain ⟨h1, x, h2, h3⟩ := mem_filter.1 hr
      exact mem_filter.2 ⟨h1, x, mem_filter.2 ⟨mem_univ _, h2⟩, by rw [hRF h1]; exact h3⟩))
    (fun d hd x _ => card_le_one.2 fun r hr r' hr' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hr
      obtain ⟨h3, h4⟩ := mem_filter.1 hr'
      rw [hB] at hd
      obtain ⟨h5, h6, _⟩ := mem_filter.1 hd
      refine hval.inj (mem_coe.2 (hY0 (hR.mem r h1).1)) (mem_coe.2 (hY0 (hR.mem r' h3).1)) (Fin.ext ?_)
      have := x.isLt
      have := (F r).isLt
      have := (F r').isLt
      unfold distLabel at h2 h4
      omega)
  have hkF {v} (hv : v ∈ Y₁) : k v = F v := hk.agree (mem_coe.2 hv)
  have hnew {v} (hv : v ∈ Y₁ ∪ Q.image n) (h1 : v ∉ Y₁) : (ob 1 (k v).val : Nm m) ∈ G₀ :=
    (mem_filter.1 (hk.pos v hv h1)).2.1
  have hQi : ((Q.image n).card : ℝ) ≤ B.card := by
    rw [← hQc]; exact_mod_cast card_image_le
  have hkl {d} (hd : d ∈ lengths G Y₁ F) : d ∈ lengths G (Y₁ ∪ Q.image n) k := by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    exact mem_image.2 ⟨e, internal_mono G hk.sub he, same_length G hk.agree he⟩
  have hsub : Y₁ ∪ Q.image n ⊆ Λᶜ := by
    refine union_subset (fun v hv => ?_) (fun v hv => ?_)
    · rcases hmem hv with hv | ⟨e, _, hv⟩
      exacts [hP.sub₀ hv, hP.sub e hv]
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 hv
      exact (hR.mem r (hQ hr)).2.2.1
  have hpar {v} (hv : v ∈ Λ) (h1 : par v ∈ Y₁) : (ob 0 (F (par v)).val : Nm m) ∈ G₀ := by
    obtain ⟨e, he, h2⟩ := (hmem h1).resolve_left (hP.par₀ v hv)
    rw [ob_fin, hF1 he h2, hG₀]
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h3 : (y (g e (par v))).1.1 = 0 := hav e he _ (hP.par e v hv h2)
    simpa [Colours.sel] using h3
  refine ⟨Y₁ ∪ Q.image n, k, hk.ok, hsub, ?_, ?_, orderable_of ht (ord Q hQ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, h0⟩ := hP.zero
    exact ⟨v, mem_union_left _ (hY0 hv), by rw [hkF (hY0 hv), hF0 hv]; exact h0⟩
  · intro v hv h1 h0
    by_cases h2 : par v ∈ Y₁
    · have h3 := hbase _ (hpar hv h2)
      rw [ob_fin, ← hkF h2] at h3
      exact absurd h0 (Nat.one_le_iff_ne_zero.1 h3)
    · have h3 := hbase _ (hnew h1 h2)
      rw [ob_fin] at h3
      exact absurd h0 (Nat.one_le_iff_ne_zero.1 h3)
  · exact (Nat.cast_le.2 (card_le_card (sdiff_subset_sdiff Subset.rfl hk.sub))).trans free
  · have h1 : (Λ.filter fun v => par v ∈ Y₁ ∪ Q.image n ∧ (ob 0 (k (par v)).val : Nm m) ∉ G₀).card ≤
        (Q.image n).card := by
      refine card_le_card_of_injOn par (fun v hv => ?_) fun u hu v hv huv =>
        hΛ.inj (mem_coe.2 (mem_filter.1 hu).1) (mem_coe.2 (mem_filter.1 hv).1) huv
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 hv
      refine mem_coe.2 ((mem_union.1 h3).resolve_left fun h5 => h4 ?_)
      rw [hkF h5]; exact hpar h2 h5
    have h2 : (0:ℝ) ≤ Y₀.card := Nat.cast_nonneg _
    linarith only [(Nat.cast_le (α:=ℝ)).2 h1, hQi, small, h2]
  · let A0 := univ.filter fun o : Nm m => o ∈ G₀ ∧ o.1 = 0
    let T := univ.filter fun u => u ∈ Λ.image par ∧ u ∈ Y₁
    let hit : Finset (Nm m) := T.image fun u => ob 0 (F u).val
    have h1 : hit ⊆ A0 := fun o ho => by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 ho
      obtain ⟨h2, h3⟩ := (mem_filter.1 hu).2
      obtain ⟨v, hv, rfl⟩ := mem_image.1 h2
      exact mem_filter.2 ⟨mem_univ _, hpar hv h3, rfl⟩
    have h2 : hit.card = T.card := card_image_of_injOn fun u hu v hv huv => by
      have huv : (ob 0 (F u).val : Nm m) = ob 0 (F v).val := huv
      rw [ob_fin, ob_fin] at huv
      exact hval.inj (mem_coe.2 (mem_filter.1 hu).2.2) (mem_coe.2 (mem_filter.1 hv).2.2)
        (congrArg Prod.snd huv)
    have h3 : (univ.filter fun o : Nm m => o ∈ G₀ ∧ o.1 = 0 ∧
        ∀ v ∈ Λ, par v ∈ Y₁ ∪ Q.image n → o.2.val ≠ (k (par v)).val) ⊆ A0 \ hit := fun o ho => by
      obtain ⟨h4, h5, h6⟩ := (mem_filter.1 ho).2
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h4, h5⟩, fun h7 => ?_⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.1 h7
      obtain ⟨h8, h9⟩ := (mem_filter.1 hu).2
      obtain ⟨v, hv, rfl⟩ := mem_image.1 h8
      exact h6 v hv (hk.sub h9) (by rw [ob_fin, hkF h9])
    have h4 := card_le_card h3
    rw [card_sdiff h1, h2] at h4
    have h5 : T.card ≤ A0.card := h2 ▸ card_le_card h1
    have h6 : ((A0.card - T.card : ℕ) : ℝ) = A0.card - T.card := Nat.cast_sub h5
    have h7 := (Nat.cast_le (α:=ℝ)).2 h4
    rw [h6] at h7
    have h8 : (A0.card : ℝ) ≤ T.card + ρ₁*J := anch
    exact h7.trans (by linarith only [h8])
  · have h1 : ((Y₁ ∪ Q.image n).filter fun v => (ob 1 (k v).val : Nm m) ∈ G₀) ⊆ Y₀ ∪ Q.image n :=
      fun v hv => by
        obtain ⟨h2, h3⟩ := mem_filter.1 hv
        rcases mem_union.1 h2 with h2 | h2
        · rcases hmem h2 with h4 | ⟨e, he, h4⟩
          · exact mem_union_left _ h4
          · rw [hkF h2] at h3; exact absurd h3 (hfree he h4)
        · exact mem_union_right _ h2
    have h2 := (Nat.cast_le (α:=ℝ)).2 ((card_le_card h1).trans (card_union_le _ _))
    push_cast at h2
    linarith only [h2, hQi, small]
  · intro d h1 h2 h3
    by_cases h4 : d ∈ lengths G Y₁ F
    · exact hkl h4
    · exact hl (by rw [hB]; exact mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h3, h4⟩)
  · intro k' h1 h2
    refine le_trans (Nat.cast_le.2 (card_le_card fun d hd => ?_)) (len k' h1 h2)
    obtain ⟨h3, h4, h5, h6⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨h3, h4, fun h7 => h5 (hkl h7), h6⟩
  · have h1 : ((lengths G (Y₁ ∪ Q.image n) k).filter fun d => (ob 2 d : Nm m) ∈ G₀) ⊆
        lengths G Y₀ f₀ ∪ B := fun d hd => by
      obtain ⟨h2, h3⟩ := mem_filter.1 hd
      obtain ⟨e, he, rfl⟩ := mem_image.1 h2
      by_cases h4 : e ∈ internal G Y₁
      · refine mem_union_left _ (Classical.byContradiction fun h5 => hlen ?_ h5 h3)
        exact mem_image.2 ⟨e, h4, (same_length G hk.agree h4).symm⟩
      · exact mem_union_right _ (hk.dif e he h4)
    have h2 : (lengths G Y₀ f₀).card ≤ Y₀.card := by
      obtain ⟨v, hv, _⟩ := hP.zero
      exact card_image_le.trans ((Nat.le_succ _).trans (internal_le ht ⟨v, hv⟩))
    have h3 := (Nat.cast_le (α:=ℝ)).2 ((card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right h2 _)))
    push_cast at h3
    exact h3.trans small
  · rcases parity with ⟨v, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨v, mem_sdiff.2 ⟨h1, fun h5 => ?_⟩, h2⟩
      exact (mem_union.1 h5).elim h3 fun h6 => h4 (image_subset_image hQ h6)
    · refine Or.inr ⟨fun v hv hv' => mem_union_left _ (hY0 (h1 v hv hv')), ?_⟩
      rw [← h2]
      congr 1
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨h3, h4⟩ := mem_filter.1 hv
      have h5 := h1 v h3 h4
      rw [hkF (hY0 h5), hF0 h5]

end LargeTrees.Place
