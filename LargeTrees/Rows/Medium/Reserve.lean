import LargeTrees.Rows.Medium.Jobs

/-!
# The reserve of a medium pile: assembly
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function Template
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {p l r : ℕ} {ε c₀ c' g₀ g₁ g₂ : ℝ} {lo hi Δ : ℤ}
  {E : Finset (Md C m)} {T : Fin 3 → Finset (Md C m)} {β : Fin 3 → ℝ}

theorem card_flex (r q : ℕ) : (flex r q).card = q := by
  have : flex r q = univ.map (Fin.natAddEmb r) := by
    ext i
    simp only [flex, mem_filter, mem_univ, true_and, mem_map, Fin.natAddEmb_apply]
    exact ⟨fun h => ⟨⟨i.val - r, by omega⟩, Fin.ext (by simp; omega)⟩, by rintro ⟨a, rfl⟩; simp⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

section
variable {S : Type} [DecidableEq S] {O : Obj S} {n a b h : ℕ} {Sl : Finset (Slot n (a+b))} {Ω : Finset (Ob n (a+b))} {P core : Finset S}
  {f : Cls → Ix n (a+b) → S}

/-- Flexible objects come from places. -/
theorem Asg.keepQ_sub (hΩ : ∀ w, .inl w ∈ Ω) {x : S} (hx : x ∈ keepQ a b (fun j v => f j (.inl v))) : ∃ j, ∃ v ∈ Ω, x = f j (.inl v) := by
  obtain ⟨j, _, h1⟩ := mem_biUnion.1 hx
  obtain ⟨i, _, rfl⟩ := mem_image.1 h1
  exact ⟨j, _, hΩ i, rfl⟩

theorem Asg.keepR_sub {x : S} (hx : x ∈ keepR a b Ω (fun j v => f j (.inl v))) : ∃ j, ∃ v ∈ Ω, x = f j (.inl v) := by
  obtain ⟨j, _, h1⟩ := mem_biUnion.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
  exact ⟨j, v, (mem_sdiff.1 hv).1, rfl⟩

theorem Asg.core_sub (h : Asg O Sl Ω P core f) : core ⊆ keepQ a b (fun j v => f j (.inl v)) := fun x hx => by
  have h1 := h.core (O.cls x) (mem_filter.2 ⟨hx, rfl⟩)
  exact mem_biUnion.2 ⟨O.cls x, mem_univ _, h1⟩

/-- Balanced flexible subsets exist. -/
theorem Asg.part (ha : Asg O Sl Ω P core f) (hΩ : ∀ w, .inl w ∈ Ω) (hh : h ≤ b) :
    ∃ X ⊆ keepQ a b (fun j v => f j (.inl v)), ∀ j, O.cnt X.val j = h := by
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (s:=flex a b) (n:=h) (by rw [card_flex]; exact hh)
  refine ⟨univ.biUnion fun j => B.image fun i => f j (.inl (.inl i)), biUnion_mono fun j _ => image_subset_image hB, fun j => ?_⟩
  have h1 : (univ.biUnion fun j => B.image fun i => f j (.inl (.inl i))).filter (fun s => O.cls s = j) = B.image fun i => f j (.inl (.inl i)) := by
    ext x
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨k, _, hx⟩, hc⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      rw [ha.cls (ix_inl.2 (hΩ i))] at hc
      exact hc ▸ hx
    · intro hx
      refine ⟨⟨j, mem_univ _, hx⟩, ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact ha.cls (ix_inl.2 (hΩ i))
  rw [cnt_finset, h1, card_image_of_injOn, hBc]
  intro i _ i' _ he
  exact Sum.inl_injective (Sum.inl_injective (ha.inj j (ix_inl.2 (hΩ i)) (ix_inl.2 (hΩ i')) he))

end

set_option maxHeartbeats 1000000 in
/-- **The reserve.** -/
theorem Trio.reserve (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (hc : Centres u θ G (2*l+1) p l r ε c₀) (hS : Size m l r lo hi Δ)
    (hp : 2*p ≤ l) (hm : 1 ≤ m) (hε : 0 ≤ ε) (hβ : ∀ p, 0 ≤ β p) (hEc : ∀ c, pc c ∈ E) {b h : ℕ} (hb : 1 ≤ b) (hh : 2*h ≤ b)
    (h1 : β 1 * m ≤ b) (h2 : 11001 * (b:ℝ) ≤ g₂ * m) {c₂ ca t₀ J : ℝ} (hc2 : 0 < c₂) (hc12 : c₂ + l * (6*(β 1 + β 2)) ≤ c') (hca : 0 < ca)
    (hca' : ca + (β 1 + β 2) + 2*ε ≤ g₀) (hθ : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀) (hJ : 10422 * (b:ℝ) ≤ J)
    (hs : (5 + 6*l : ℝ) * ((J * (9 * t₀ + 27 / ((m+1 : ℕ) : ℝ)) + 9 * (6 * (β 1 + β 2)) +
      6 * (l * (3 * (6 * (β 1 + β 2)) + J * t₀))) / (g₀/2 * ca * c₂^2)) ≤ 1/4) :
    ∃ H R Q : Finset (Md C m), Disjoint R Q ∧ Disjoint H (R ∪ Q) ∧ H ∪ (R ∪ Q) ⊆ E ∧ Es E ∩ T 1 ⊆ Q ∧
      (∃ K : Finset C, (K.card : ℝ) ≤ J * (5 + 6*l) ∧ H ∪ (R ∪ Q) ⊆ (T 0 ∪ (T 1 ∪ T 2)) ∪ K.image pc) ∧
      (∀ X ⊆ Q, (∀ j, (med u).cnt X.val j = h) → H.val + (R.val + (Q \ X).val) ∈ (med u).T) ∧
      ∃ X ⊆ Q, ∀ j, (med u).cnt X.val j = h := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hβ12 : 0 ≤ β 1 + β 2 := add_nonneg (hβ 1) (hβ 2)
  have hg₀ : 0 < g₀ := by linarith only [hca, hca', hβ12, hε]
  have : Nonempty (Md C m) := ⟨lb 0⟩
  obtain ⟨n, Sl, Ω, t, a1, a2, hΩ, h3, hts, h4, hmatch⟩ := template (r:=2*b) (q:=b) (h:=h) le_rfl hb hh
  obtain ⟨f, ha⟩ := Asg.exists (O:=med u) (r:=2*b) (q:=b) (Sl:=Sl) (Ω:=Ω) hΩ (P:=Pl E T) (core:=Es E ∩ T 1)
    (inter_subset_inter_left subset_union_left) (fun k => by
      have h5 : (((med u).grp (Es E ∩ T 1) k).card : ℝ) ≤ b :=
        ((Nat.cast_le.2 (card_le_card ((filter_subset _ _).trans inter_subset_right))).trans (hT.cnt 1)).trans h1
      exact_mod_cast h5) (fun k => by
      have h5 : ((ixs Sl Ω).card : ℝ) ≤ 11001 * b := by
        have := card_ixs a1 a2
        exact_mod_cast this.trans (by omega)
      have h6 : (((med u).grp (Es E ∩ T 2) k).card : ℝ) ≤ (((med u).grp (Pl E T) k).card : ℝ) :=
        Nat.cast_le.2 (card_le_card (filter_subset_filter _ (inter_subset_inter_left subset_union_right)))
      exact_mod_cast ((h5.trans h2).trans (hT.pool k)).trans h6)
  -- the triples
  have hP (x : Jb Sl t) (q) := ha.plc_mem hts x q
  choose tc htc htc' using fun x : Jb Sl t => of_cls0 (ha.plc_cls hts x 0)
  choose tl htl htl' using fun x : Jb Sl t => of_cls1 (ha.plc_cls hts x 1)
  choose td htd htd' using fun x : Jb Sl t => of_cls2 (ha.plc_cls hts x 2)
  have hsh (x) : 5 * (td x).val ≤ 2 * m := by
    have h5 := hP x 2
    rw [htd x] at h5
    exact (mem_filter.1 (mem_inter.1 h5).1).2 _ rfl
  have htlE (x) : lb (tl x) ∈ E := htl x ▸ Eo_sub E (Es_sub E (mem_inter.1 (hP x 1)).1)
  have htdE (x) : ln (td x) ∈ E := htd x ▸ Eo_sub E (Es_sub E (mem_inter.1 (hP x 2)).1)
  have hE := hT.env hc hS hp hβ hc2 hc12
  have hch := hT.charges hc hβ ha hts h3 h4 htl htd hsh
  have hJb : (Fintype.card (Jb Sl t) : ℝ) ≤ J := by
    have h5 := card_jobs (t:=t) h3 a1
    have h6 : (Fintype.card (Jb Sl t) : ℝ) ≤ 10422 * b := by exact_mod_cast h5.trans (by omega)
    exact h6.trans hJ
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hden : 0 < g₀/2 * ca * c₂^2 := by positivity
  obtain ⟨H, b1, b2, b3, b4, b5⟩ := hE.reserve hm hΩ hmatch (e:=fun j v => f j (.inl v)) (K:=cmp f) (tc:=tc) (tl:=tl) (td:=td)
    (fun j v hv v' hv' he => Sum.inl_injective (ha.inj j (ix_inl.2 hv) (ix_inl.2 hv') he)) (fun j v hv => ha.cls (ix_inl.2 hv)) ha.cmp_disj
    (fun j s hs' => disjoint_left.2 fun w hw => hT.pl_gav (ha.cmp_sub hs' hw))
    (fun x => by rw [ha.plc_sum x, htc x, htl x, htd x])
    (fun x => hT.job hc hm hg₀.le hca' ⟨_, rfl⟩ (par_of (htc' x) (htl' x) (htd' x)) (hsh x) (htlE x) (htdE x)) (by positivity) hca hch hθ ht0 (by
      refine le_trans ?_ hs
      push_cast
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden.le) (by positivity)
      have e1 : 0 ≤ 9 * t₀ + 27 / ((m:ℝ)+1) := by positivity
      have e2 := mul_le_mul_of_nonneg_right hJb e1
      have e3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJb ht0) hl0
      linarith only [e2, e3])
  have hcmp : ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => cmp f x.1 x.2) ⊆ Pl E T :=
    biUnion_subset.2 fun x hx => ha.cmp_sub (mem_product.1 hx).2
  have hRQ {w} (hw : w ∈ keepR (2*b) b Ω (fun j v => f j (.inl v)) ∪ keepQ (2*b) b (fun j v => f j (.inl v))) : ∃ j, ∃ v ∈ Ω, w = f j (.inl v) := by
    rcases mem_union.1 hw with hw | hw
    · exact Asg.keepR_sub hw
    · exact Asg.keepQ_sub hΩ hw
  have hRQP {w} (hw : w ∈ keepR (2*b) b Ω (fun j v => f j (.inl v)) ∪ keepQ (2*b) b (fun j v => f j (.inl v))) : w ∈ Pl E T := by
    obtain ⟨j, v, hv, rfl⟩ := hRQ hw
    exact ha.sub (ix_inl.2 hv)
  obtain ⟨K, hK⟩ : ∃ K : Finset C, K = univ.filter fun c => pc c ∈ H \ ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => cmp f x.1 x.2) := ⟨_, rfl⟩
  have hgav {w} (hw : w ∈ gav (Yg E T) ∅ (Ug E T)) : w ∈ E ∧ ((∃ c, w = pc c) ∨ w ∈ T 0) := by
    rcases w with c | y | d
    · exact ⟨hEc c, .inl ⟨c, rfl⟩⟩
    · have h5 := mem_inter.1 (mem_Yg1.1 (gav_lb.1 hw)); exact ⟨Eo_sub E h5.1, .inr h5.2⟩
    · have h5 := mem_inter.1 (mem_Yg2.1 (gav_ln.1 hw)); exact ⟨Eo_sub E h5.1, .inr h5.2⟩
  refine ⟨H, keepR (2*b) b Ω (fun j v => f j (.inl v)), keepQ (2*b) b (fun j v => f j (.inl v)), b4, ?_, ?_, ha.core_sub, ⟨K, ?_, ?_⟩, b5,
    ha.part hΩ (by omega)⟩
  · refine disjoint_left.2 fun w hw hw' => ?_
    rcases mem_union.1 (b1 hw) with h5 | h5
    · obtain ⟨x, hx, h6⟩ := mem_biUnion.1 h5
      obtain ⟨j, v, hv, rfl⟩ := hRQ hw'
      exact ha.cmp_ob (mem_product.1 hx).2 hv h6
    · exact hT.pl_gav (hRQP hw') h5
  · refine union_subset (fun w hw => ?_) fun w hw => Pl_subE (hRQP hw)
    rcases mem_union.1 (b1 hw) with h5 | h5
    · exact Pl_subE (hcmp h5)
    · exact (hgav h5).1
  · have h5 : K.card ≤ (H \ ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => cmp f x.1 x.2)).card := by
      refine card_le_card_of_injOn pc (fun c hc' => ?_) fun c _ c' _ he => pc_inj he
      rw [hK] at hc'
      exact mem_coe.2 (mem_filter.1 (mem_coe.1 hc')).2
    have h6 : (K.card : ℝ) ≤ Fintype.card (Jb Sl t) * (5 + 6*l) := by exact_mod_cast h5.trans b3
    exact h6.trans (mul_le_mul_of_nonneg_right hJb (by positivity))
  · refine union_subset (fun w hw => ?_) fun w hw => mem_union_left _ (mem_union_right _ (Pl_sub1 (hRQP hw)))
    by_cases h5 : w ∈ ((univ : Finset Cls) ×ˢ Sl).biUnion (fun x => cmp f x.1 x.2)
    · exact mem_union_left _ (mem_union_right _ (Pl_sub1 (hcmp h5)))
    · rcases (hgav ((mem_union.1 (b1 hw)).resolve_left h5)).2 with ⟨c, rfl⟩ | h6
      · exact mem_union_right _ (mem_image_of_mem _ (by rw [hK]; exact mem_filter.2 ⟨mem_univ _, mem_sdiff.2 ⟨hw, h5⟩⟩))
      · exact mem_union_left _ (mem_union_left _ h6)

end LargeTrees.Rows
