import LargeTrees.LongChains.Contacts.RowsAndContacts
import LargeTrees.LongChains.Contacts.SiteEdges

/-!
# Class 4: `PalCore` versions of `LongChains/Rows/AllPlaced`, `State`, `LongChains/Contacts/Placement`, `LongChains/Contacts/RowsAndContacts` (`LongChains/Labelling/Main`: see `LongChains/Class4/LabelRest.lean`)

Reuses `rows_part`, `repair_fin`, `lab_end`, `Part.joinCut`, `contact_join`, `Roles.con`,
`ConTree`, `PoolGood`, `dld_use`, `cnt_abs`, `RowPk`, `hitF`, `unpl`, without the fields `pal.law` and `pal.dep`, and generalizing the index type `Tr2 H` to any `I`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Minimal coloring properties needed after placement (all fields except `law`, `dep`, `mn`, `bdep`). -/
structure PalCore {H : ℕ} {I K A : Type} (cut : ℕ) (base : (I → A) → Completion.Draw H → Hue)
    (col : Fin 4 × Fin H → (I → A) → Option K) : Prop where
  c0 : ∀ x k ω, col (0, x) ω = some k → base ω (false, x) = 2
  c1 : ∀ x k ω, col (1, x) ω = some k → Val H x ∧ ∀ y : Fin H, y.1 ∈ cell H (1, x) → base ω (false, y) = 2
  c2 : ∀ x k ω, col (2, x) ω = some k → base ω (false, x) = 0
  c3 : ∀ d k ω, col (3, d) ω = some k → d.1 ≤ cut → base ω (true, d) ≠ 1
  dis : ∀ z z' k k' ω, z.1 ≠ 3 → z'.1 ≠ 3 → z ≠ z' → col z ω = some k → col z' ω = some k' → Disjoint (cell H z) (cell H z')

section
variable {I₀ V 𝓛 K Kc A : Type} [Fintype I₀] [DecidableEq I₀] [Fintype V] [Fintype 𝓛] [Fintype K] [Fintype A]
  {H cut n r : ℕ} {c p₀ : ℝ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}
  {P : I₀ → Law A} {base : (I₀ → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (I₀ → A) → Option Kc}
  {B : K → ℝ}

/-- `rows_all` for `PalCore` on any trial index type `I₀`. -/
theorem rows_allC (hH : 0 < H) (pal : PalCore cut base col) (D : ∀ k, Fam P H n r c p₀ (B k))
    {y : I₀ → A} {ι : K → Kc} (hι : Function.Injective ι) (hav : ∀ k x, (D k).av x y → col x y = some (ι k))
    {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V}
    {lk : ∀ ρ : (k : K) × (D k).R, (D ρ.1).Req → 𝓛}
    (pk : RowPk a b (famF D) pv lk) (F G : Finset ℕ) {e : K → ℝ}
    (hD : ∀ k, (D k).Done y (e k)) :
    ∃ (M : Finset ((k : K) × (D k).R)) (g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H) (q : V → ℕ),
      Part H a b (rowS (famF D) pv M) q ∧
      (∀ ρ ∈ M, ∀ i σ, Act (famF D ρ) i σ → (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i)) ∧
      (∀ ρ ∈ M, ∀ s z, (famF D ρ s).slot (g ρ) = some z → z ∈ (D ρ.1).X₀ ∧ col z y = some (ι ρ.1)) ∧
      (∀ v ∈ rowS (famF D) pv M, q v ∉ F ∧ ∃ ρ ∈ M, ∃ s z, (famF D ρ s).slot (g ρ) = some z ∧ z.1 ≠ 3 ∧ q v ∈ cell H z) ∧
      (∀ l, Ins a b (rowS (famF D) pv M) l → ∃ ρ ∈ M, ∃ s x, (famF D ρ s).slot (g ρ) = some (3, x) ∧ llen a b q l = x.1 ∧ x.1 ∉ G) ∧
      (∀ ρ ∈ M, ∀ s x, (famF D ρ s).slot (g ρ) = some (3, x) → ∃ l, Ins a b (rowS (famF D) pv M) l ∧ llen a b q l = x.1) ∧
      (∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ e k + (hitF (D k) F G).card) ∧
      ∀ k i, ∑ z ∈ univ.filter ((D k).W i), (D k).load z - (e k + (Fintype.card (D k).Req)*(hitF (D k) F G).card) ≤
        (univ.filter fun z => (D k).W i z ∧ ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z).card := by
  choose M₀ g₀ d1 d2 d3 d4 using hD
  let f : ∀ ρ : (k : K) × (D k).R, (D ρ.1).Req → Rq (D ρ.1).J := famF D
  let g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H := fun ρ => g₀ ρ.1 ρ.2
  let hit : (k : K) × (D k).R → Prop := fun ρ => ∃ s z, (f ρ s).slot (g ρ) = some z ∧ ((z.1 ≠ 3 ∧ ∃ w ∈ F, w ∈ cell H z) ∨ (z.1 = 3 ∧ z.2.1 ∈ G))
  let M₁ : Finset ((k : K) × (D k).R) := univ.filter fun ρ => ρ.2 ∈ M₀ ρ.1
  let M := M₁.filter fun ρ => ¬ hit ρ
  have m1 {ρ} (h : ρ ∈ M₁) : ρ.2 ∈ M₀ ρ.1 := (mem_filter.1 h).2
  have sub : M ⊆ M₁ := filter_subset _ _
  have cl {ρ} (h : ρ ∈ M₁) {s z} (hz : (f ρ s).slot (g ρ) = some z) : col z y = some (ι ρ.1) :=
    hav _ _ (((d1 ρ.1 ρ.2 (m1 h)).2.1 s z hz).2)
  have one : ∀ ρ ∈ M₁, ∀ ρ' ∈ M₁, ∀ s s' z, (f ρ s).slot (g ρ) = some z → (f ρ' s').slot (g ρ') = some z →
      (⟨ρ, s⟩ : (ρ : (k : K) × (D k).R) × (D ρ.1).Req) = ⟨ρ', s'⟩ := by
    rintro ⟨k, ρ⟩ h ⟨k', ρ'⟩ h' s s' z hz hz'
    have e1 : k = k' := hι (Option.some.inj ((cl h hz).symm.trans (cl h' hz')))
    subst e1
    by_cases e2 : ρ = ρ'
    · subst e2
      by_cases e3 : s = s'
      · rw [e3]
      · exact absurd hz' ((d1 k ρ (m1 h)).2.2 s s' z e3 hz)
    · exact absurd hz' (d2 k ρ (m1 h) ρ' (m1 h') e2 s s' z hz)
  let good : Set (Fin 4 × Fin H) := {z | ∃ k, col z y = some (ι k)}
  have dis : ∀ x ∈ good, ∀ z ∈ good, x.1 ≠ 3 → z.1 ≠ 3 → x ≠ z → Disjoint (cell H x) (cell H z) :=
    fun x ⟨k, hk⟩ z ⟨k', hk'⟩ h1 h2 h3 => pal.dis x z _ _ y h1 h2 h3 hk hk'
  have lost (k : K) : (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit).card ≤ (hitF (D k) F G).card := by
    have ex : ∀ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit →
        ∃ w, w ∈ hitF (D k) F G ∧ ∃ s z, (f ⟨k, ρ⟩ s).slot (g ⟨k, ρ⟩) = some z ∧
          Sum.elim (fun u => z.1 ≠ 3 ∧ u ∈ cell H z) (fun u => z.1 = 3 ∧ z.2.1 = u) w := fun ρ h => by
      obtain ⟨h0, s, z, h1, h2⟩ := mem_filter.1 h
      have h5 := ((d1 k ρ (m1 h0)).2.1 s z h1).1
      rcases h2 with ⟨h2, w, h3, h4⟩ | ⟨h2, h3⟩
      · exact ⟨.inl w, inl_mem_disjSum.2 (mem_filter.2 ⟨h3, z, h5, h2, h4⟩), s, z, h1, h2, h4⟩
      · exact ⟨.inr z.2.1, inr_mem_disjSum.2 (mem_filter.2 ⟨h3, z, h5, h2, rfl⟩), s, z, h1, h2, rfl⟩
    choose! w h3 h4 using ex
    refine card_le_card_of_injOn w (fun ρ h => h3 ρ (mem_filter.1 (mem_coe.1 h)).2) fun ρ h ρ' h' e => ?_
    have k0 := (mem_filter.1 (mem_coe.1 h)).2; have k0' := (mem_filter.1 (mem_coe.1 h')).2
    have k1 := (mem_filter.1 k0).1; have k2 := (mem_filter.1 k0').1
    obtain ⟨s, z, h1, h2⟩ := h4 ρ k0
    obtain ⟨s', z', h1', h2'⟩ := h4 ρ' k0'
    have e : w ρ = w ρ' := e
    have e1 : z = z' := by
      rw [← e] at h2'
      rcases hw : w ρ with u | u <;> rw [hw] at h2 h2'
      · have h2 : z.1 ≠ 3 ∧ u ∈ cell H z := h2
        have h2' : z'.1 ≠ 3 ∧ u ∈ cell H z' := h2'
        exact Classical.byContradiction fun hne => Set.disjoint_left.1 (dis _ ⟨_, cl k1 h1⟩ _ ⟨_, cl k2 h1'⟩ h2.1 h2'.1 hne) h2.2 h2'.2
      · have h2 : z.1 = 3 ∧ z.2.1 = u := h2
        have h2' : z'.1 = 3 ∧ z'.2.1 = u := h2'
        exact Prod.ext (h2.1.trans h2'.1.symm) (Fin.ext (h2.2.trans h2'.2.symm))
    have e2 : (⟨k, ρ⟩ : (k : K) × (D k).R) = ⟨k, ρ'⟩ := congrArg Sigma.fst (one _ k1 _ k2 _ _ _ h1 (e1 ▸ h1'))
    exact eq_of_heq (Sigma.mk.inj_iff.1 e2).2
  obtain ⟨q, p1, p2, p3, p4⟩ := rows_part (a := a) (b := b) hH f g (M : Set ((k : K) × (D k).R)) pv lk (S := rowS f pv M) good
    (fun _ => mem_rowS) (fun ρ _ ρ' _ i i' σ σ' h1 h2 h3 => pk.inj ρ ρ' i i' σ σ' h1 h2 h3)
    (fun ρ hρ s x hx => ⟨_, cl (sub hρ) hx⟩) (fun ρ hρ s => (d1 ρ.1 ρ.2 (m1 (sub hρ))).1 s)
    (fun ρ hρ ρ' hρ' s s' x h1 h2 => one ρ (sub hρ) ρ' (sub hρ') s s' x h1 h2) dis
    (fun x ⟨k, hk⟩ h1 => by
      obtain ⟨x1, x2⟩ := x; dsimp only at h1; subst h1
      have := (pal.c1 x2 _ y hk).1; exact ⟨this.1, this.2.2.1, this.2.2.2⟩)
    (fun l hl => by
      obtain ⟨h1, h2⟩ := hl
      obtain ⟨ρ', hρ', j, τ, h3, h4⟩ := mem_rowS.1 h2
      rcases ha : a l with c | v
      · obtain ⟨ρ₀, s, i₀, σ₀, h7, rfl⟩ := pk.ct l c ρ' j τ ha h3 h4.symm
        obtain ⟨h8, -, h10⟩ := pk.fix ρ₀ s i₀ σ₀ c h7
        have e0 : ρ' = ρ₀ := congrArg Sigma.fst (pk.inj _ _ _ _ _ _ h3 h8 (h4.trans h10))
        exact ⟨ρ₀, e0 ▸ hρ', s, rfl, .inr ⟨i₀, σ₀, c, h7, h8, rfl, h10⟩⟩
      · obtain ⟨ρ, hρ, i, σ, h5, h6⟩ := mem_rowS.1 (h1 v ha)
        obtain ⟨ρ₀, s, i₀, j₀, σ₀, τ₀, h7, rfl⟩ := pk.all l ρ i σ ρ' j τ h5 h3 (by rw [ha, h6]) h4.symm
        obtain ⟨h8, h9, h10⟩ := pk.real ρ₀ s i₀ j₀ σ₀ τ₀ h7
        have hρ₀ : ρ₀ ∈ M := by
          rcases h10 with ⟨_, g2⟩ | ⟨_, g2⟩
          · have e0 : ρ' = ρ₀ := congrArg Sigma.fst (pk.inj _ _ _ _ _ _ h3 h9 (h4.trans g2)); exact e0 ▸ hρ'
          · have e0 : ρ' = ρ₀ := congrArg Sigma.fst (pk.inj _ _ _ _ _ _ h3 h8 (h4.trans g2)); exact e0 ▸ hρ'
        exact ⟨ρ₀, hρ₀, s, rfl, .inl ⟨i₀, j₀, σ₀, τ₀, h7, h8, h9, ha ▸ h10⟩⟩)
  have inS {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (f ρ) i σ) : pv ρ i σ ∈ rowS f pv M := mem_rowS.2 ⟨ρ, hρ, i, σ, h, rfl⟩
  refine ⟨M, g, q, p1, p2, fun ρ hρ s z hz => ⟨((d1 ρ.1 ρ.2 (m1 (sub hρ))).2.1 s z hz).1, cl (sub hρ) hz⟩,
    fun v hv => ?_, fun l hl => ?_, fun ρ hρ s x hx => ?_, fun k i => ?_, fun k i => ?_⟩
  · obtain ⟨ρ, hρ, s, z, h1, h2, h3⟩ := p3 v hv
    exact ⟨fun hF => (mem_filter.1 (mem_coe.1 hρ)).2 ⟨s, z, h1, .inl ⟨h2, _, hF, h3⟩⟩, ρ, hρ, s, z, h1, h2, h3⟩
  · obtain ⟨ρ, hρ, s, x, h1, h2⟩ := p4 l hl
    exact ⟨ρ, hρ, s, x, h1, h2, fun h3 => (mem_filter.1 (mem_coe.1 hρ)).2 ⟨s, _, h1, .inr ⟨rfl, h3⟩⟩⟩
  · have hx' : (f ρ s).slot (g ρ) = some (3, x) := hx
    rcases h : f ρ s with _ | ⟨c, i⟩ | ⟨i, j, σ, τ⟩ | ⟨i, σ, c⟩
    · rw [h] at hx'; exact absurd hx' (by simp [Rq.slot])
    · rw [h] at hx'
      have h1 := congrArg (fun z : Fin 4 × Fin H => z.1.val) (Option.some.inj hx')
      have h2 := c.2; have h1 : c.1 = 3 := h1; omega
    · obtain ⟨h1, h2, h3⟩ := pk.real ρ s i j σ τ h
      rw [h] at hx'
      have h4 : ln i j σ τ (g ρ) = x.1 := by
        unfold Rq.slot at hx'; dsimp only at hx'
        by_cases h' : ln i j σ τ (g ρ) < H
        · rw [dif_pos h'] at hx'; exact congrArg (fun z : Fin 4 × Fin H => z.2.val) (Option.some.inj hx')
        · rw [dif_neg h'] at hx'; exact absurd hx' (by simp)
      refine ⟨lk ρ s, ?_, ?_⟩
      · rcases h3 with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · exact ⟨fun v hv => Sum.inr.inj (g1.symm.trans hv) ▸ inS hρ h1, by rw [g2]; exact inS hρ h2⟩
        · exact ⟨fun v hv => Sum.inr.inj (g1.symm.trans hv) ▸ inS hρ h2, by rw [g2]; exact inS hρ h1⟩
      · rw [← h4]; unfold llen ln
        have q1 := p2 ρ hρ i σ h1; have q2 := p2 ρ hρ j τ h2
        rcases h3 with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · rw [g1, g2]; show ((q _ : ℤ) - (q _ : ℤ)).natAbs = _; rw [q1, q2]
        · rw [g1, g2]; show ((q _ : ℤ) - (q _ : ℤ)).natAbs = _; rw [q1, q2, ← Int.natAbs_neg, neg_sub]
    · obtain ⟨h1, g1, g2⟩ := pk.fix ρ s i σ c h
      rw [h] at hx'
      have h4 : fxl i σ c (g ρ) = x.1 := by
        unfold Rq.slot at hx'; dsimp only at hx'
        by_cases h' : fxl i σ c (g ρ) < H
        · rw [dif_pos h'] at hx'; exact congrArg (fun z : Fin 4 × Fin H => z.2.val) (Option.some.inj hx')
        · rw [dif_neg h'] at hx'; exact absurd hx' (by simp)
      refine ⟨lk ρ s, ⟨fun v hv => (by rw [g1] at hv; cases hv), by rw [g2]; exact inS hρ h1⟩, ?_⟩
      rw [← h4]; unfold llen fxl
      rw [g1, g2]; show ((c : ℤ) - (q _ : ℤ)).natAbs = _; rw [p2 ρ hρ i σ h1, ← Int.natAbs_neg, neg_sub]
  · have h1 : (univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card ≤
        (univ.filter fun ρ => (D k).cls ρ = i ∧ ρ ∉ M₀ k).card + (hitF (D k) F G).card := by
      refine (card_le_card (t := (univ.filter fun ρ => (D k).cls ρ = i ∧ ρ ∉ M₀ k) ∪
          univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit) fun ρ hρ => ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (lost k) _))
      obtain ⟨-, h2, h3⟩ := mem_filter.1 hρ
      by_cases h4 : ρ ∈ M₀ k
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩,
          Classical.byContradiction fun h5 => h3 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, h5⟩)⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h4⟩)
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_add] at h2
    exact h2.trans (add_le_add_right (d3 k i) _)
  · have h1 := (D k).used_ge (M := M₀ k) (g := g₀ k) (e := e k)
      (fun ρ hρ s s' x hs h2 => (d1 k ρ hρ).2.2 s s' x hs h2) (d2 k) (d4 k) i
    have h2 : (univ.filter fun z => (D k).W i z ∧ ∃ ρ ∈ M₀ k, ∃ s, ((D k).f ρ s).slot (g₀ k ρ) = some z).card ≤
        (univ.filter fun z => (D k).W i z ∧ ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z).card +
        (Fintype.card (D k).Req)*(hitF (D k) F G).card := by
      let X : Finset (Fin 4 × Fin H) := (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit).biUnion fun ρ =>
        univ.biUnion fun s => (((D k).f ρ s).slot (g₀ k ρ)).toFinset
      have hX : X.card ≤ (Fintype.card (D k).Req)*(hitF (D k) F G).card := by
        refine (card_biUnion_le_card_mul _ _ (Fintype.card (D k).Req) fun ρ _ => ?_).trans ?_
        · refine (card_biUnion_le_card_mul _ _ 1 fun s _ => ?_).trans (by rw [mul_one, card_univ])
          rcases ((D k).f ρ s).slot (g₀ k ρ) with _ | z <;> simp
        · rw [mul_comm]; exact Nat.mul_le_mul_left _ (lost k)
      refine (card_le_card fun z hz => ?_).trans ((card_union_le _ X).trans (Nat.add_le_add_left hX _))
      obtain ⟨-, h3, ρ, h4, s, h5⟩ := mem_filter.1 hz
      by_cases h6 : hit ⟨k, ρ⟩
      · exact mem_union_right _ (mem_biUnion.2 ⟨ρ, mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, h6⟩⟩,
          mem_biUnion.2 ⟨s, mem_univ _, by rw [h5]; simp⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, ρ, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, h6⟩, s, h5⟩)
    have h3 := (Nat.cast_le (α := ℝ)).2 h2
    rw [Nat.cast_add, Nat.cast_mul] at h3
    linarith

/-- State after rows for `PalCore` on `I₀`. -/
structure RowsUpC (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (base : (I₀ → A) → Completion.Draw H → Hue)
    (col : Fin 4 × Fin H → (I₀ → A) → Option Kc) (ι : K → Kc) (D : ∀ k, Fam P H n r c p₀ (B k))
    (pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V)
    (y : I₀ → A) (e : K → ℝ) (S₀ : Finset V) (q₀ : V → ℕ)
    (M : Finset ((k : K) × (D k).R)) (g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H) (q : V → ℕ) : Prop where
  part : Part H a b (S₀ ∪ rowS (famF D) pv M) q
  old : ∀ v ∈ S₀, q v = q₀ v
  val : ∀ ρ ∈ M, ∀ i σ, Act (famF D ρ) i σ → (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i)
  lab : ∀ v ∈ rowS (famF D) pv M, ∃ k z, z.1 ≠ 3 ∧ col z y = some (ι k) ∧ q v ∈ cell H z
  lenU : ∀ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l → ¬ Ins a b S₀ l → ∃ k x, (3, x) ∈ (D k).X₀ ∧ col (3, x) y = some (ι k) ∧ llen a b q l = x.1
  lenE : ∀ ρ ∈ M, ∀ s x, (famF D ρ s).slot (g ρ) = some (3, x) → ∃ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l ∧ llen a b q l = x.1
  hol : ∀ ρ ∈ M, ∀ s i, famF D ρ s = .lab 2 i → ∀ x : Fin H, q (pv ρ i none) = x.1 → (2, x) ∈ (D ρ.1).X₀ ∧ base y (false, x) = 0
  slt : ∀ ρ ∈ M, ∀ s z, (famF D ρ s).slot (g ρ) = some z → col z y = some (ι ρ.1)
  few : ∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ e k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card
  use : ∀ k i, ∑ z ∈ univ.filter ((D k).W i), (D k).load z - (e k + (Fintype.card (D k).Req)*(hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤
    (univ.filter fun z => (D k).W i z ∧ ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z).card

theorem rows_stateC (hH : 0 < H) (pal : PalCore cut base col) (D : ∀ k, Fam P H n r c p₀ (B k))
    {y : I₀ → A} {ι : K → Kc} (hι : Function.Injective ι) (hav : ∀ k x, (D k).av x y → col x y = some (ι k))
    {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V}
    {lk : ∀ ρ : (k : K) × (D k).R, (D ρ.1).Req → 𝓛}
    {S₀ : Finset V} {q₀ : V → ℕ} (pk : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (famF D) pv lk)
    {e : K → ℝ} (hD : ∀ k, (D k).Done y (e k))
    (h0 : Part H a b S₀ q₀) (dj : ∀ ρ i σ, Act (famF D ρ) i σ → pv ρ i σ ∉ S₀) :
    ∃ M g q, RowsUpC a b base col ι D pv y e S₀ q₀ M g q := by
  obtain ⟨M, g, q₁, p1, v1, s1, l1, d1, d2, f1, u1⟩ := rows_allC hH pal D hι hav pk (S₀.image q₀) (lenS H a b S₀ q₀) hD
  have mr {v : V} (hv : v ∈ rowS (famF D) pv M) : ∃ ρ i σ, Act (famF D ρ) i σ ∧ pv ρ i σ = v := by
    obtain ⟨ρ, -, i, σ, h1, h2⟩ := mem_rowS.1 hv; exact ⟨ρ, i, σ, h1, h2⟩
  have dS : Disjoint S₀ (rowS (famF D) pv M) := disjoint_right.2 fun v hv => by obtain ⟨ρ, i, σ, h1, rfl⟩ := mr hv; exact dj ρ i σ h1
  have lU : ∀ l, Ins (cutA a b S₀ q₀) (cutB a b S₀) (rowS (famF D) pv M) l →
      ∃ k x, (3, x) ∈ (D k).X₀ ∧ col (3, x) y = some (ι k) ∧ llen (cutA a b S₀ q₀) (cutB a b S₀) q₁ l = x.1 ∧ x.1 ∉ lenS H a b S₀ q₀ := fun l hl => by
    obtain ⟨ρ, hρ, s, x, h1, h2, h3⟩ := d1 l hl
    exact ⟨ρ.1, x, (s1 ρ hρ s _ h1).1, (s1 ρ hρ s _ h1).2, h2, h3⟩
  obtain ⟨q, p2, o1, o2⟩ := h0.joinCut p1 dS (fun v hv v' hv' h => (l1 v' hv').1 (h ▸ mem_image_of_mem _ hv))
    (fun l l' hl hl' h => by obtain ⟨k, x, -, -, h2, h3⟩ := lU l' hl'; exact h3 ((h.trans h2) ▸ mem_lenS h0 hl))
  have eL : ∀ l, Ins (cutA a b S₀ q₀) (cutB a b S₀) (rowS (famF D) pv M) l →
      llen a b q l = llen (cutA a b S₀ q₀) (cutB a b S₀) q₁ l := fun l hl => (cut_len o1 o2 dS hl).symm
  have mS {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (famF D ρ) i σ) : pv ρ i σ ∈ rowS (famF D) pv M := mem_rowS.2 ⟨ρ, hρ, i, σ, h, rfl⟩
  refine ⟨M, g, q, p2, o1, fun ρ hρ i σ h => ?_, fun v hv => ?_, fun l hl hl' => ?_, fun ρ hρ s x h => ?_,
    fun ρ hρ s i h x hx => ?_, fun ρ hρ s z h => (s1 ρ hρ s z h).2, f1, u1⟩
  · rw [o2 _ (mS hρ h)]; exact v1 ρ hρ i σ h
  · obtain ⟨-, ρ, hρ, s, z, h1, h2, h3⟩ := l1 v hv
    exact ⟨ρ.1, z, h2, (s1 ρ hρ s _ h1).2, by rw [o2 v hv]; exact h3⟩
  · have h1 := cut_in (q₀ := q₀) hl hl'
    obtain ⟨k, x, h2, h3, h4, -⟩ := lU l h1
    exact ⟨k, x, h2, h3, (eL l h1).trans h4⟩
  · obtain ⟨l, h1, h2⟩ := d2 ρ hρ s x h
    exact ⟨l, (cut_out dS h1).1, (eL l h1).trans h2⟩
  · have ac : Act (famF D ρ) i none := ⟨s, 2, h⟩
    have h1 := v1 ρ hρ i none ac
    rw [← o2 _ (mS hρ ac), hx] at h1
    have h2 : x = g ρ i := Fin.ext (Int.ofNat_inj.1 h1)
    have h3 := s1 ρ hρ s (2, g ρ i) (by rw [h]; rfl)
    rw [← h2] at h3
    exact ⟨h3.1, pal.c2 x _ y h3.2⟩

/-- `dld` for any trial index type `I₀`. -/
def dldC {b : ℝ} (D : Fam P H n r c p₀ b) (x : ℕ) : ℝ :=
  if h : 0 < x ∧ x ≤ H then D.load (3, ⟨H - x, by omega⟩) else 0

theorem dld_useC {b : ℝ} (D : Fam P H n r c p₀ b) {i : Fin n} {s : ℕ} {err : ℝ}
    (h0 : ∀ z, 0 ≤ D.load z) (Q : Fin 4 × Fin H → Prop)
    (hi : ∀ z, D.W i z ↔ z.1 = 3 ∧ i.1*s ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*s)
    (use : ∑ z ∈ univ.filter (D.W i), D.load z - err ≤ (univ.filter fun z => D.W i z ∧ Q z).card) :
    ∑ x ∈ Ico (i.1*s) ((i.1+1)*s), dldC D x - err ≤
      (((range (H+1)).filter fun x => ∃ h : 0 < x ∧ x ≤ H, Q (3, ⟨H - x, by omega⟩)).filter fun x => i.1*s ≤ x ∧ x < (i.1+1)*s).card := by
  have h1 : ∑ x ∈ Ico (i.1*s) ((i.1+1)*s), dldC D x ≤ ∑ z ∈ univ.filter (D.W i), D.load z := by
    rw [← sum_filter_add_sum_filter_not (Ico (i.1*s) ((i.1+1)*s)) (fun x => 0 < x ∧ x ≤ H),
      sum_eq_zero (s := (Ico (i.1*s) ((i.1+1)*s)).filter fun x => ¬ (0 < x ∧ x ≤ H)) fun x hx => dif_neg (mem_filter.1 hx).2, add_zero]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
      (s := ((Ico (i.1*s) ((i.1+1)*s)).filter fun x => 0 < x ∧ x ≤ H).attach.image fun x => ((3, ⟨H - x.1, by have := (mem_filter.1 x.2).2; omega⟩) : Fin 4 × Fin H))
      (fun z hz => ?_) fun z _ _ => h0 z)
    · rw [sum_image fun x _ x' _ e => ?_, ← sum_attach]
      · exact sum_congr rfl fun x _ => dif_pos (mem_filter.1 x.2).2
      · have h2 := congrArg Fin.val (Prod.mk.inj e).2; have := (mem_filter.1 x.2).2; have := (mem_filter.1 x'.2).2
        dsimp only at h2; exact Subtype.ext (by omega)
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      obtain ⟨h2, h3⟩ := mem_filter.1 x.2; rw [mem_Ico] at h2
      exact mem_filter.2 ⟨mem_univ _, (hi _).2 ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
  refine (sub_le_sub_right h1 _).trans (use.trans (Nat.cast_le.2 ?_))
  refine card_le_card_of_injOn (fun z => H - z.2.1) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · obtain ⟨-, h2, h3⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨h4, h5, h6⟩ := (hi z).1 h2; have := z.2.2
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by dsimp only; omega), by dsimp only; omega, ?_⟩, h5, h6⟩)
    have : z = (3, ⟨H - (H - z.2.1), by omega⟩) := Prod.ext h4 (Fin.ext (by dsimp only; omega))
    rw [← this]; exact h3
  · obtain ⟨-, h2, -⟩ := mem_filter.1 (mem_coe.1 hz); obtain ⟨-, h2', -⟩ := mem_filter.1 (mem_coe.1 hz')
    have := z.2.2; have := z'.2.2; dsimp only at e
    exact Prod.ext (((hi z).1 h2).1.trans ((hi z').1 h2').1.symm) (Fin.ext (by omega))

omit [Fintype 𝓛] in
theorem rows_usedC {mm : ℕ} {Bf : Option (Fin mm) → ℝ} {ι : Option (Fin mm) → Kc}
    {D : ∀ k, Fam P H n r c p₀ (Bf k)} {pv : ∀ ρ : (k : Option (Fin mm)) × (D k).R, (D ρ.1).J → Option Bool → V}
    {y : I₀ → A} {e : Option (Fin mm) → ℝ} {S₀ : Finset V} {q₀ q : V → ℕ}
    {M : Finset ((k : Option (Fin mm)) × (D k).R)} {g : ∀ ρ : (k : Option (Fin mm)) × (D k).R, (D ρ.1).J → Fin H}
    (st : RowsUpC a b base col ι D pv y e S₀ q₀ M g q) (hι : Function.Injective ι)
    (h0 : ∀ k z, 0 ≤ (D k).load z) (e0 : ∀ k, 0 ≤ e k) {sb Nb : ℕ} {s Nw : ℕ → ℕ}
    (hNw : ∀ j : Fin mm, Nw j ≤ n) (hNb : Nb ≤ n)
    (win : ∀ j : Fin mm, ∀ i, i.1 < Nw j → ∀ z, (D (some j)).W i z ↔ z.1 = 3 ∧ i.1*s j ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*s j)
    (winb : ∀ i, i.1 < Nb → ∀ z, (D none).W i z ↔ z.1 = 3 ∧ i.1*sb ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*sb) :
    ∃ Us : Option (Fin mm) → Finset ℕ, (∀ k k', k ≠ k' → Disjoint (Us k) (Us k')) ∧
      (∀ k, ∀ x ∈ Us k, (∃ d : Fin H, d.1 + x = H ∧ col (3, d) y = some (ι k)) ∧ ∃ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l ∧ llen a b q l + x = H) ∧
      (∀ j : Fin mm, ∀ i < Nw j, ∑ x ∈ Ico (i*s j) ((i+1)*s j), dldC (D (some j)) x -
        (e (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤
        ((Us (some j)).filter fun x => i*s j ≤ x ∧ x < (i+1)*s j).card) ∧
      ∀ i < Nb, ∑ x ∈ Ico (i*sb) ((i+1)*sb), dldC (D none) x -
        (e none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤
        ((Us none).filter fun x => i*sb ≤ x ∧ x < (i+1)*sb).card := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Option (Fin mm) → Fin 4 × Fin H → Prop, Q = fun k z => ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : Option (Fin mm)) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z := ⟨_, rfl⟩
  have use : ∀ k i, ∑ z ∈ univ.filter ((D k).W i), (D k).load z - (e k + (Fintype.card (D k).Req)*(hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ (univ.filter fun z => (D k).W i z ∧ Q k z).card := fun k i => by
    subst hQ; refine (st.use k i).trans (le_of_eq ?_); congr
  have Qc : ∀ {k z}, Q k z → col z y = some (ι k) := fun {k z} h => by rw [hQ] at h; obtain ⟨ρ, h1, s, h2⟩ := h; exact st.slt _ h1 s z h2
  have hit0 : ∀ k, (0:ℝ) ≤ e k + (Fintype.card (D k).Req)*(hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card := fun k => add_nonneg (e0 k) (by positivity)
  obtain ⟨Us, hUs⟩ : ∃ Us : Option (Fin mm) → Finset ℕ, Us = fun k => (range (H+1)).filter fun x => ∃ h : 0 < x ∧ x ≤ H, Q k (3, ⟨H - x, by omega⟩) := ⟨_, rfl⟩
  refine ⟨Us, fun k k' hne => disjoint_left.2 fun x hx hx' => hne ?_, fun k x hx => ?_, fun j i hi => ?_, fun i hi => ?_⟩
  · rw [hUs] at hx hx'
    obtain ⟨-, _, h1⟩ := mem_filter.1 hx; obtain ⟨-, _, h2⟩ := mem_filter.1 hx'
    exact hι (Option.some.inj ((Qc h1).symm.trans (Qc h2)))
  · rw [hUs] at hx
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    refine ⟨⟨_, by dsimp only; omega, Qc h2⟩, ?_⟩
    rw [hQ] at h2; obtain ⟨ρ, h3, s, h4⟩ := h2
    obtain ⟨l, h5, h6⟩ := st.lenE _ h3 s _ h4
    exact ⟨l, h5, by rw [h6]; dsimp only; omega⟩
  · rw [hUs]; exact dld_useC (D (some j)) (i := ⟨i, hi.trans_le (hNw j)⟩) (s := s j) (h0 _) (Q _) (win j _ hi) (use _ _)
  · rw [hUs]; exact dld_useC (D none) (i := ⟨i, hi.trans_le hNb⟩) (s := sb) (h0 _) (Q _) (winb _ hi) (use _ _)

theorem cons_allC {mm : ℕ} {Bc : Fin mm → ℝ} {ι : Fin mm → Kc}
    (hH : 0 < H) (pal : PalCore cut base col) (C : ∀ j, Fam P H n r c p₀ (Bc j))
    {y : I₀ → A} (hι : Function.Injective ι) (hav : ∀ j x, (C j).av x y → col x y = some (ι j))
    (one : ∀ j ρ s, (C j).f ρ s = .no ∨ ∃ i, (C j).f ρ s = .lab 0 i)
    (F : Finset ℕ) {e : Fin mm → ℝ} (hD : ∀ j, (C j).Done y (e j)) :
    ∃ Y : Finset (Fin H), (∀ x ∈ Y, x.1 ∉ F ∧ ∃ j, ((0 : Fin 4), x) ∈ (C j).X₀ ∧ col (0, x) y = some (ι j)) ∧
      ∀ j i, (∀ z, (C j).W i z → z.1 = 0) → ∑ z ∈ univ.filter ((C j).W i), (C j).load z -
        (e j + (Fintype.card (C j).Req)*(hitF (C j) F ∅).card) ≤
        (univ.filter fun x : Fin H => (C j).W i (0, x) ∧ x ∈ Y ∧ col (0, x) y = some (ι j)).card := by
  let V' := ((ρ : (j : Fin mm) × (C j).R) × (C ρ.1).J) ⊕ Unit
  let 𝓛' := (ρ : (j : Fin mm) × (C j).R) × (C ρ.1).Req
  let a' : 𝓛' → ℤ ⊕ V' := fun _ => .inr (.inr ())
  let b' : 𝓛' → V' := fun _ => .inr ()
  let pv : ∀ ρ : (j : Fin mm) × (C j).R, (C ρ.1).J → Option Bool → V' := fun ρ i _ => .inl ⟨ρ, i⟩
  let lk : ∀ ρ : (j : Fin mm) × (C j).R, (C ρ.1).Req → 𝓛' := fun ρ s => ⟨ρ, s⟩
  have a0 {ρ i σ} (h : Act (famF C ρ) i σ) : σ = none := by
    cases σ with
    | none => rfl
    | some σ =>
      obtain ⟨s, h⟩ := h
      rcases one ρ.1 ρ.2 s with h1 | ⟨i', h1⟩ <;> rw [show famF C ρ s = (C ρ.1).f ρ.2 s from rfl, h1] at h <;> simp at h
  have pk : RowPk a' b' (famF C) pv lk := by
    refine ⟨fun ρ ρ' i i' σ σ' h h' he => ?_, fun _ _ _ _ _ h => (by cases h), fun ρ s i σ c h => ?_, fun ρ s i j σ τ h => ?_, fun _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
    · have h1 := a0 h; have h2 := a0 h'; subst h1 h2; cases Sum.inl.inj he; rfl
    · rcases one ρ.1 ρ.2 s with h1 | ⟨i', h1⟩ <;> rw [show famF C ρ s = (C ρ.1).f ρ.2 s from rfl, h1] at h <;> cases h
    · rcases one ρ.1 ρ.2 s with h1 | ⟨i', h1⟩ <;> rw [show famF C ρ s = (C ρ.1).f ρ.2 s from rfl, h1] at h <;> cases h
  obtain ⟨M, g, q, -, h2, h3, h4, -, -, -, h8⟩ := rows_allC (V := V') (𝓛 := 𝓛') (a := a') (b := b') hH pal C hι hav (pv := pv) (lk := lk) pk F ∅ hD
  refine ⟨univ.filter fun x => ∃ ρ ∈ M, ∃ s, (famF C ρ s).slot (g ρ) = some (0, x), fun x hx => ?_, fun j i hW => (h8 j i).trans ?_⟩
  · obtain ⟨-, ρ, h5, s, h6⟩ := mem_filter.1 hx
    refine ⟨fun hF => ?_, ρ.1, h3 ρ h5 s _ h6⟩
    rcases one ρ.1 ρ.2 s with h1 | ⟨i, h1⟩
    · rw [show famF C ρ s = (C ρ.1).f ρ.2 s from rfl, h1] at h6; cases h6
    · have h7 : Act (famF C ρ) i none := ⟨s, 0, h1⟩
      rw [show famF C ρ s = (C ρ.1).f ρ.2 s from rfl, h1] at h6
      have h9 : g ρ i = x := (Prod.mk.inj (Option.some.inj h6)).2
      have h10 : (q (pv ρ i none) : ℤ) = ((g ρ i).1 : ℤ) := h2 ρ h5 i none h7
      have h11 : q (pv ρ i none) = x.1 := by rw [← h9]; exact_mod_cast h10
      exact (h4 _ (mem_rowS.2 ⟨ρ, h5, i, none, h7, rfl⟩)).1 (h11 ▸ hF)
  · refine Nat.cast_le.2 (le_trans (le_of_eq (by congr))
      (card_le_card_of_injOn (s := univ.filter fun z => (C j).W i z ∧ ∃ ρ : (C j).R, (⟨j, ρ⟩ : (j : Fin mm) × (C j).R) ∈ M ∧ ∃ s, ((C j).f ρ s).slot (g ⟨j, ρ⟩) = some z) Prod.snd
        (fun z hz => ?_) (fun z hz z' hz' h => ?_)))
    · obtain ⟨-, h5, ρ, h6, s, h7⟩ := mem_filter.1 (mem_coe.1 hz)
      have e0 : z = (0, z.2) := Prod.ext (hW z h5) rfl
      rw [e0] at h5 h7
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h5, mem_filter.2 ⟨mem_univ _, ⟨j, ρ⟩, h6, s, h7⟩, (h3 ⟨j, ρ⟩ h6 s _ h7).2⟩)
    · exact Prod.ext ((hW z (mem_filter.1 (mem_coe.1 hz)).2.1).trans (hW z' (mem_filter.1 (mem_coe.1 hz')).2.1).symm) h

omit [Fintype 𝓛] [Fintype K] in
theorem con_stateC {Γ : Type} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
    {ι : K → Kc} {D : ∀ k, Fam P H n r c p₀ (B k)} {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V}
    {y : I₀ → A} {er : K → ℝ} {S₀ : Finset V} {q₀ q : V → ℕ}
    {M : Finset ((k : K) × (D k).R)} {g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H}
    (hH : 0 < H) (pal : PalCore cut base col) (st : RowsUpC a b base col ι D pv y er S₀ q₀ M g q)
    {pt : V → Option (Prt ((k : K) × (D k).R))} (nS : ∀ w ∈ S₀ ∪ rowS (famF D) pv M, pt w ≠ none)
    {tg : Fin H → Option (Fin H)} (inj : ∀ d d' z, tg d = some z → tg d' = some z → d = d')
    {hd : Fin H → V} {lc : Fin H → 𝓛} {cn : Fin H → ℤ} (T : ConTree a b S₀ q₀ tg ctr sd hub pt hd lc cn)
    {Kn : Kc → Prop} {k₀ : Kc} (hk : ∀ k, ι k ≠ k₀) (hk' : ¬ Kn k₀) (sep : ∀ k, ¬ Kn (ι k))
    {Y : Finset (Fin H)} (hY : ∀ z ∈ Y, z.1 ∉ S₀.image q₀ ∧ (∃ d, tg d = some z) ∧ ∃ κ, Kn κ ∧ col (0, z) y = some κ)
    (tied : ∀ d z, tg d = some z → ∀ κ, Kn κ → (col (0, z) y = some κ ↔ col (3, d) y = some κ))
    (len₁ : ∀ l, Ins a b S₀ l → ∀ d, ∀ z ∈ Y, tg d = some z → llen a b q₀ l ≠ d.1) :
    ∃ q₁, Part H a b (S₀ ∪ Y.image hd ∪ rowS (famF D) pv M) q₁ ∧
      (∀ v ∈ S₀ ∪ rowS (famF D) pv M, q₁ v = q v) ∧
      (∀ z ∈ Y, ∀ d, tg d = some z → Ins a b (S₀ ∪ Y.image hd ∪ rowS (famF D) pv M) (lc z) ∧ llen a b q₁ (lc z) = d.1) ∧
      (∀ v ∈ S₀ ∪ Y.image hd ∪ rowS (famF D) pv M, v ∉ S₀ → ∃ (κ : {κ : Kc // κ ≠ k₀}) (z : _), z.1 ≠ 3 ∧ col z y = some κ.1 ∧ q₁ v ∈ cell H z) ∧
      (∀ l, Ins a b (S₀ ∪ Y.image hd ∪ rowS (famF D) pv M) l → ¬ Ins a b S₀ l → ∃ (κ : {κ : Kc // κ ≠ k₀}) (x : _), col (3, x) y = some κ.1 ∧ llen a b q₁ l = x.1) ∧
      ∀ z ∈ Y, q₁ (hd z) = z.1 := by
  let S := S₀ ∪ rowS (famF D) pv M
  have eS : S₀ ∪ Y.image hd ∪ rowS (famF D) pv M = S ∪ Y.image hd := union_right_comm _ _ _
  rw [eS]
  have dz : ∀ z : Fin H, ∃ u : ℕ, ∀ d, tg d = some z → u = d.1 := fun z => by
    by_cases h : ∃ d, tg d = some z
    · obtain ⟨d, h⟩ := h; exact ⟨d.1, fun d' h' => by rw [inj d d' z h h']⟩
    · exact ⟨0, fun _ h' => absurd ⟨_, h'⟩ h⟩
  choose dl hdl using dz
  let ex : ℕ → Fin H := fun x => if h : x < H then ⟨x, h⟩ else ⟨0, hH⟩
  have hex (z : Fin H) : ex z.1 = z := dif_pos z.2
  have im : (Y.image Fin.val).image (fun x => hd (ex x)) = Y.image hd := by
    rw [image_image]; exact image_congr fun z _ => by simp only [Function.comp, hex]
  have hl : ∀ l, Ins a b (S ∪ Y.image hd) l → Ins a b S l ∨ ∃ z ∈ Y, l = lc z := fun l h => by
    rcases mem_union.1 h.2 with h1 | h1
    · refine .inl ⟨fun w hw => ?_, h1⟩
      rcases mem_union.1 (h.1 w hw) with h2 | h2
      · exact h2
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 h2
        obtain ⟨-, ⟨d, hd'⟩, -⟩ := hY z hz
        exact absurd (T.kid z d hd' l hw) (nS _ h1)
    · obtain ⟨z, hz, h2⟩ := mem_image.1 h1
      obtain ⟨-, ⟨d, hd'⟩, -⟩ := hY z hz
      exact .inr ⟨z, hz, T.sole z d hd' l h2.symm⟩
  have new : ∀ z ∈ Y, ∀ v ∈ S, q v ≠ z.1 := fun z hz v hv h => by
    obtain ⟨h1, ⟨d, h2⟩, κ, h3, h4⟩ := hY z hz
    by_cases hv0 : v ∈ S₀
    · exact h1 (mem_image.2 ⟨v, hv0, by rw [← st.old v hv0]; exact h⟩)
    · obtain ⟨k, z', h5, h6, h7⟩ := st.lab v ((mem_union.1 hv).resolve_left hv0)
      by_cases h8 : z' = (0, z)
      · rw [h8, h4] at h6; exact sep k (Option.some.inj h6 ▸ h3)
      · exact Set.disjoint_left.1 (pal.dis z' (0, z) _ _ y h5 (show ¬ (0 : Fin 4) = 3 by decide) h8 h6 h4) h7 (.inl h)
  have dn : ∀ z ∈ Y, ∀ l, Ins a b S l → llen a b q l ≠ dl z := fun z hz l h h1 => by
    obtain ⟨-, ⟨d, h2⟩, κ, h3, h4⟩ := hY z hz
    rw [hdl z d h2] at h1
    by_cases h0 : Ins a b S₀ l
    · exact len₁ l h0 d z hz h2 (by rw [← llen_congr st.old h0]; exact h1)
    · obtain ⟨k, x, -, h5, h6⟩ := st.lenU l h h0
      have h7 : x = d := Fin.ext (h6.symm.trans h1)
      rw [h7, (tied d z h2 κ h3).1 h4] at h5
      exact sep k (Option.some.inj h5 ▸ h3)
  obtain ⟨q₁, p1, p2, p3, p4⟩ := contact_join st.part (Y.image Fin.val)
    (fun _ hy => by obtain ⟨z, -, rfl⟩ := mem_image.1 hy; exact z.2)
    (fun x => hd (ex x)) (fun x => lc (ex x)) (fun x => cn (ex x)) (fun x => dl (ex x))
    (fun x hx x' hx' h => by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hx); obtain ⟨z', hz', rfl⟩ := mem_image.1 (mem_coe.1 hx')
      obtain ⟨-, ⟨d, h1⟩, -⟩ := hY z hz; obtain ⟨-, ⟨d', h2⟩, -⟩ := hY z' hz'
      dsimp only at h; rw [hex, hex] at h; rw [T.inj z z' d d' h1 h2 h])
    (fun x hx h => by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; obtain ⟨-, ⟨d, h1⟩, -⟩ := hY z hz
      dsimp only at h; rw [hex] at h; exact nS _ h (T.non z d h1))
    (fun x hx v hv => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; exact new z hz v hv)
    (fun x hx => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; obtain ⟨-, ⟨d, h1⟩, -⟩ := hY z hz; dsimp only; rw [hex]; exact (T.lnk z d h1).1.imp_right fun ⟨w, h2, h3, h4⟩ => ⟨w, mem_union_left _ h2, h3, by rw [st.old w h2]; exact h4⟩)
    (fun x hx => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; obtain ⟨-, ⟨d, h1⟩, -⟩ := hY z hz; dsimp only; rw [hex]; exact (T.lnk z d h1).2)
    (fun l h => by
      rw [im] at h
      rcases hl l h with h1 | ⟨z, hz, h1⟩
      · exact .inl h1
      · exact .inr ⟨z.1, mem_image_of_mem _ hz, by dsimp only; rw [hex]; exact h1⟩)
    (fun x hx => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; obtain ⟨-, ⟨d, h1⟩, -⟩ := hY z hz; dsimp only; rw [hex, hdl z d h1]; exact ⟨(T.val z d h1).1, (T.val z d h1).2, d.2⟩)
    (fun x hx x' hx' h => by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hx); obtain ⟨z', hz', rfl⟩ := mem_image.1 (mem_coe.1 hx')
      obtain ⟨-, ⟨d, h1⟩, -⟩ := hY z hz; obtain ⟨-, ⟨d', h2⟩, -⟩ := hY z' hz'
      dsimp only at h; rw [hex, hex, hdl z d h1, hdl z' d' h2] at h
      have h3 := Fin.ext h; subst h3; rw [Option.some.inj (h1.symm.trans h2)])
    (fun x hx l h => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; dsimp only; rw [hex]; exact dn z hz l h)
  rw [im] at p1
  have p3' : ∀ z ∈ Y, q₁ (hd z) = z.1 := fun z hz => by have := p3 z.1 (mem_image_of_mem _ hz); rwa [hex] at this
  have p4' : ∀ z ∈ Y, ∀ d, tg d = some z → llen a b q₁ (lc z) = d.1 := fun z hz d h => by
    have := p4 z.1 (mem_image_of_mem _ hz); rw [hex] at this; rw [this, hdl z d h]
  refine ⟨q₁, p1, p2, fun z hz d h => ⟨⟨fun w hw => ?_, ?_⟩, p4' z hz d h⟩, fun v hv hv0 => ?_, fun l h h0 => ?_, p3'⟩
  · rcases (T.lnk z d h).1 with h3 | ⟨w', h2, h3, -⟩ <;> rw [h3] at hw <;> cases hw; exact mem_union_left _ (mem_union_left _ h2)
  · rw [(T.lnk z d h).2]; exact mem_union_right _ (mem_image_of_mem _ hz)
  · rcases mem_union.1 hv with h1 | h1
    · obtain ⟨k, z, h2, h3, h4⟩ := st.lab v ((mem_union.1 h1).resolve_left hv0)
      exact ⟨⟨ι k, hk k⟩, z, h2, h3, by rw [p2 v h1]; exact h4⟩
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
      obtain ⟨-, -, κ, h3, h4⟩ := hY z hz
      exact ⟨⟨κ, fun h => hk' (h ▸ h3)⟩, (0, z), (show ¬ (0 : Fin 4) = 3 by decide), h4, .inl (p3' z hz)⟩
  · rcases hl l h with h1 | ⟨z, hz, rfl⟩
    · obtain ⟨k, x, -, h3, h4⟩ := st.lenU l h1 h0
      exact ⟨⟨ι k, hk k⟩, x, h3, by rw [llen_congr p2 h1]; exact h4⟩
    · obtain ⟨-, ⟨d, h1⟩, κ, h3, h4⟩ := hY z hz
      exact ⟨⟨κ, fun h => hk' (h ▸ h3)⟩, d, (tied d z h1 κ h3).1 h4, p4' z hz d h1⟩

omit [Fintype I₀] [DecidableEq I₀] [Fintype V] [Fintype 𝓛] [Fintype K] [Fintype A] in
theorem rep_stateC {ι : K → Kc} {S₀ S : Finset V} {q₀ q : V → ℕ} {k₀ : Kc} {y : I₀ → A}
    (pal : PalCore cut base col) (hk : ∀ k, ι k ≠ k₀) (hc : H ≤ 2*cut)
    (hp : Part H a b S q) (hS : S₀ ⊆ S) (old : ∀ v ∈ S₀, q v = q₀ v)
    (lab : ∀ v ∈ S, v ∉ S₀ → ∃ k z, z.1 ≠ 3 ∧ col z y = some (ι k) ∧ q v ∈ cell H z)
    (lenU : ∀ l, Ins a b S l → ¬ Ins a b S₀ l → ∃ k x, col (3, x) y = some (ι k) ∧ llen a b q l = x.1)
    {XD : Finset ℕ} (len₀ : ∀ l, Ins a b S₀ l → cut < llen a b q₀ l ∨ llen a b q₀ l ∈ XD)
    {X : Finset ℕ} (hX : ∀ h, h ∈ X ↔ 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H)
    {ν : ℕ → ℝ} (lists : ∀ h ∈ X, ν h*h ≤ ((RS h).filter fun x => RepOk col k₀ h x y).card)
    {νc E₁ : ℕ → ℝ} (cnt : ∀ h ∈ X, ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ νc h*h + E₁ h)
    (num : ∀ h ∈ X, 2*(νc h*h + E₁ h) + ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card < ν h*h)
    (v : ℕ → Bool → V) (e : ℕ → 𝓛) {m : ℕ} (hm : X.card ≤ m)
    (vi : ∀ k < m, ∀ k' < m, ∀ σ σ', v k σ = v k' σ' → k = k' ∧ σ = σ')
    (vS : ∀ k < m, ∀ σ, v k σ ∉ S) (he : ∀ k < m, ∃ σ, a (e k) = .inr (v k σ) ∧ b (e k) = v k !σ)
    (hl : ∀ l, Ins a b (S ∪ resS v m) l → Ins a b S l ∨ ∃ k < m, l = e k) :
    ∃ q', Part H a b (S ∪ resS v X.card) q' ∧ (∀ u ∈ S, q' u = q u) ∧
      Used a b (S ∪ resS v X.card) q' (Pl (base y)) (Dl cut (base y)) (S₀.image q₀) XD ∧
      (∀ d, cut < d → d < H → ∃ l, Ins a b (S ∪ resS v X.card) l ∧ llen a b q' l = d) ∧
      ∀ u ∈ resS v X.card, ∃ z : Fin H, z.1 = q' u ∧ col (0, z) y = some k₀ := by
  let F := S₀.image q₀
  let Rv : Finset ℕ := (range H).filter fun x => x ∉ F ∧ ∃ z : Fin H, z.1 = x ∧ col (0, z) y = some k₀
  let Ls : ℕ → Finset ℕ := fun h => (RS h).filter fun x => RepOk col k₀ h x y ∧ x ∉ F ∧ H + x - h ∉ F
  have X1 : ∀ h ∈ X, 0 < h ∧ 2*h ≤ H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H :=
    fun h hh => by obtain ⟨h1, h2, h3⟩ := (hX h).1 hh; exact ⟨h1, by omega, h3⟩
  have cL : ∀ h ∈ X, ((RS h).filter fun x => RepOk col k₀ h x y).card ≤ (Ls h).card + ((RS h).filter fun x => x ∈ F ∨ H + x - h ∈ F).card := fun h _ => by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    obtain ⟨h2, h3⟩ := mem_filter.1 hx
    by_cases h4 : x ∈ F ∨ H + x - h ∈ F
    · exact mem_union_right _ (mem_filter.2 ⟨h2, h4⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨h2, h3, fun h => h4 (.inl h), fun h => h4 (.inr h)⟩)
  have ne : ∀ {z z' : Fin 4 × Fin H} {k}, z.1 ≠ 3 → z'.1 ≠ 3 → col z y = some (ι k) → col z' y = some k₀ → Disjoint (cell H z) (cell H z') :=
    fun h1 h2 h3 h4 => pal.dis _ _ _ _ y h1 h2 (fun h => hk _ (Option.some.inj (h3.symm.trans (h ▸ h4)))) h3 h4
  obtain ⟨q', p1, o1, o2, o3, o4⟩ := repair_fin hp X Rv Ls X1 (fun h hh x hx => by
      obtain ⟨h1, ⟨z, z', h2, h3, h4, h5⟩, h6, h7⟩ := mem_filter.1 hx
      have h8 := (mem_filter.1 h1).2.1; have h9 := (X1 h hh).2.1
      exact ⟨h8, mem_filter.2 ⟨mem_range.2 (h2 ▸ z.2), h6, z, h2, h4⟩, mem_filter.2 ⟨mem_range.2 (by have := z'.2; omega), h7, z', by omega, h5⟩⟩)
    (fun h hh => miss_small (cnt h hh) (c := (Ls h).card/h) (by
        have h0 : (0:ℝ) < h := by exact_mod_cast (X1 h hh).1
        have h1 := lists h hh
        have h2 : (((RS h).filter fun x => RepOk col k₀ h x y).card : ℝ) ≤ (Ls h).card + ((RS h).filter fun x => x ∈ F ∨ H + x - h ∈ F).card := by exact_mod_cast cL h hh
        have h3 := num h hh
        rw [div_mul_cancel₀ _ h0.ne']; linarith) (by
        have h0 : (0:ℝ) < h := by exact_mod_cast (X1 h hh).1
        rw [div_mul_cancel₀ _ h0.ne']))
    (fun x hx => by
      obtain ⟨h1, h2, z, rfl, h4⟩ := mem_filter.1 hx
      refine ⟨mem_range.1 h1, fun u hu e => ?_⟩
      by_cases h5 : u ∈ S₀
      · exact h2 (mem_image.2 ⟨u, h5, by rw [← old u h5, e]⟩)
      · obtain ⟨k, z', h6, h7, h8⟩ := lab u hu h5
        exact Set.disjoint_left.1 (ne h6 (show (0 : Fin 4) ≠ 3 by decide) h7 h4) h8 (.inl e))
    v e hm vi vS he hl
  have o1' : ∀ u ∈ S, q' u = q u := fun u hu => o1 u fun h => by obtain ⟨k, hk, σ, rfl⟩ := mem_resS.1 h; exact vS k (hk.trans_le hm) σ hu
  have eL : ∀ l, Ins a b S l → llen a b q' l = llen a b q l := fun l hl => llen_congr o1' hl
  refine ⟨q', p1, o1', ⟨fun u hu hP => ?_, fun l hl hD => ?_⟩, fun d hd hd' => ?_, fun u hu => (mem_filter.1 (o2 u hu)).2.2⟩
  · obtain ⟨-, w, hP⟩ := mem_filter.1 hP
    by_cases h5 : u ∈ S₀
    · exact mem_image.2 ⟨u, h5, by rw [o1' u (hS h5), old u h5]⟩
    exfalso
    rcases mem_union.1 hu with h6 | h6
    · obtain ⟨k, z, h7, h8, h9⟩ := lab u h6 h5
      rw [← o1' u h6] at h9
      obtain ⟨i, x⟩ := z
      have h10 : i = 0 ∨ i = 1 ∨ i = 2 := by revert h7; fin_cases i <;> simp
      rcases h10 with rfl | rfl | rfl
      · have h11 : (⟨q' u, w⟩ : Fin H) = x := Fin.ext (h9.resolve_right fun h => absurd (show (0 : Fin 4) = 1 from h.1) (by decide))
        have := pal.c0 x _ y h8; rw [← h11, hP] at this; exact absurd this (by decide)
      · have := (pal.c1 x _ y h8).2 ⟨q' u, w⟩ h9; rw [hP] at this; exact absurd this (by decide)
      · have h11 : (⟨q' u, w⟩ : Fin H) = x := Fin.ext (h9.resolve_right fun h => absurd (show (2 : Fin 4) = 1 from h.1) (by decide))
        have := pal.c2 x _ y h8; rw [← h11, hP] at this; exact absurd this (by decide)
    · have h7 := o2 u h6
      obtain ⟨-, -, z, h8, h9⟩ := mem_filter.1 h7
      have h11 : (⟨q' u, w⟩ : Fin H) = z := Fin.ext h8.symm
      have := pal.c0 z _ y h9; rw [← h11, hP] at this; exact absurd this (by decide)
  · obtain ⟨-, ⟨-, -, h1⟩, w, h2⟩ := mem_filter.1 hD
    by_cases h3 : Ins a b S l
    · by_cases h4 : Ins a b S₀ l
      · rw [eL l h3, llen_congr old h4] at h1 ⊢; exact (len₀ l h4).resolve_left (by omega)
      · exfalso; obtain ⟨k, x, h5, h6⟩ := lenU l h3 h4
        rw [← eL l h3] at h6
        exact pal.c3 x _ y h5 (by omega) ((Fin.ext h6 : (⟨llen a b q' l, w⟩ : Fin H) = x) ▸ h2)
    · exfalso; obtain ⟨h, hh, h4⟩ := o4 l hl h3
      have := ((hX h).1 hh).2.1; omega
  · by_cases h1 : H - d ∈ X
    · obtain ⟨l, h2, h3⟩ := o3 _ h1; exact ⟨l, h2, by omega⟩
    · rw [hX] at h1; push_neg at h1
      obtain ⟨l, h2, h3⟩ := h1 (by omega) (by omega)
      exact ⟨l, h2.mono subset_union_left, by rw [eL l h2]; omega⟩

end
end LargeTrees.LongChains
