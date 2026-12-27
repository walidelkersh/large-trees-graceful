import LargeTrees.LongChains.Colouring.RowFamilies
import LargeTrees.LongChains.Finish.MissingLengths

/-!
# Classes 3/4: all placed rows together

Families `D k` (main rows and all scales) with different colours `ι k`. `RowPk`: the packets and links of the rows in the packet graph. **`rows_all`**: after a draw for which every family is done, the placed rows that avoid a finite set `F` of labels
form a partial labelling; a family loses at most as many rows as there are elements of `F` in its cells (`hitF`), every window keeps its number of slots up to `r` times that number. **`Part.join`**: two partial labellings without common labels, lengths and links.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

variable {V 𝓛 : Type} {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}

/-- Packets and links of the rows. A link to a constant is asked for by `Rq.fix`. -/
structure RowPk (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) {𝓡 : Type} {J Req : 𝓡 → Type} (f : ∀ ρ, Req ρ → Rq (J ρ)) (pv : ∀ ρ, J ρ → Option Bool → V) (lk : ∀ ρ, Req ρ → 𝓛) : Prop where
  inj : ∀ ρ ρ' i i' σ σ', Act (f ρ) i σ → Act (f ρ') i' σ' → pv ρ i σ = pv ρ' i' σ' → (⟨ρ, i, σ⟩ : (ρ : 𝓡) × J ρ × Option Bool) = ⟨ρ', i', σ'⟩
  ct : ∀ l c ρ i σ, a l = .inl c → Act (f ρ) i σ → b l = pv ρ i σ → ∃ ρ₀ q i₀ σ₀, f ρ₀ q = .fix i₀ σ₀ c ∧ l = lk ρ₀ q
  fix : ∀ ρ q i σ c, f ρ q = .fix i σ c → Act (f ρ) i σ ∧ a (lk ρ q) = .inl c ∧ b (lk ρ q) = pv ρ i σ
  real : ∀ ρ q i j σ τ, f ρ q = .len i j σ τ → Act (f ρ) i σ ∧ Act (f ρ) j τ ∧ ((a (lk ρ q) = .inr (pv ρ i σ) ∧ b (lk ρ q) = pv ρ j τ) ∨ (a (lk ρ q) = .inr (pv ρ j τ) ∧ b (lk ρ q) = pv ρ i σ))
  all : ∀ l ρ i σ ρ' j τ, Act (f ρ) i σ → Act (f ρ') j τ → a l = .inr (pv ρ i σ) → b l = pv ρ' j τ → ∃ ρ₀ q i₀ j₀ σ₀ τ₀, f ρ₀ q = .len i₀ j₀ σ₀ τ₀ ∧ l = lk ρ₀ q

/-- Packets of the rows in `M`. -/
def rowS [Fintype V] {𝓡 : Type} {J Req : 𝓡 → Type} (f : ∀ ρ, Req ρ → Rq (J ρ)) (pv : ∀ ρ, J ρ → Option Bool → V) (M : Set 𝓡) : Finset V := univ.filter fun v => ∃ ρ ∈ M, ∃ i σ, Act (f ρ) i σ ∧ pv ρ i σ = v

theorem mem_rowS [Fintype V] {𝓡 : Type} {J Req : 𝓡 → Type} {f : ∀ ρ, Req ρ → Rq (J ρ)} {pv : ∀ ρ, J ρ → Option Bool → V} {M : Set 𝓡} {v : V} :
    v ∈ rowS f pv M ↔ ∃ ρ ∈ M, ∃ i σ, Act (f ρ) i σ ∧ pv ρ i σ = v := by unfold rowS; rw [mem_filter]; exact and_iff_right (mem_univ _)

variable [Fintype V] {K Kc A : Type} [Fintype K] [Fintype A] {cut : ℕ} {qp : ℝ} {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc} {al : Fin 4 × Fin H → Kc → ℝ}
  {n r : ℕ} {c p₀ : ℝ} {B : K → ℝ}

/-- Requests of the rows of all families. -/
abbrev famF {I A K : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ : ℝ} {B : K → ℝ} (D : ∀ k, Fam P H n r c p₀ (B k)) (ρ : (k : K) × (D k).R) : (D ρ.1).Req → Rq (D ρ.1).J := (D ρ.1).f ρ.2

/-- Forbidden labels `F` and lengths `G` that the family can hit. -/
def hitF {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ} (D : Fam P H n r c p₀ b) (F G : Finset ℕ) : Finset (ℕ ⊕ ℕ) :=
  (F.filter fun w => ∃ z ∈ D.X₀, z.1 ≠ 3 ∧ w ∈ cell H z).disjSum (G.filter fun w => ∃ z ∈ D.X₀, z.1 = 3 ∧ z.2.1 = w)

/-- **All placed rows.** -/
theorem rows_all (hH : 0 < H) (pal : Pal cut qp P base col al) (D : ∀ k, Fam P H n r c p₀ (B k)) {ι : K → Kc} (hι : Function.Injective ι) (hav : ∀ k x y, (D k).av x y → col x y = some (ι k))
    {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : K) × (D k).R, (D ρ.1).Req → 𝓛} (pk : RowPk a b (famF D) pv lk) (F G : Finset ℕ) {y : Tr2 H → A} {e : K → ℝ} (hD : ∀ k, (D k).Done y (e k)) :
    ∃ (M : Finset ((k : K) × (D k).R)) (g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H) (q : V → ℕ), Part H a b (rowS (famF D) pv M) q ∧
      (∀ ρ ∈ M, ∀ i σ, Act (famF D ρ) i σ → (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i)) ∧
      (∀ ρ ∈ M, ∀ s z, (famF D ρ s).slot (g ρ) = some z → z ∈ (D ρ.1).X₀ ∧ col z y = some (ι ρ.1)) ∧
      (∀ v ∈ rowS (famF D) pv M, q v ∉ F ∧ ∃ ρ ∈ M, ∃ s z, (famF D ρ s).slot (g ρ) = some z ∧ z.1 ≠ 3 ∧ q v ∈ cell H z) ∧
      (∀ l, Ins a b (rowS (famF D) pv M) l → ∃ ρ ∈ M, ∃ s x, (famF D ρ s).slot (g ρ) = some (3, x) ∧ llen a b q l = x.1 ∧ x.1 ∉ G) ∧
      (∀ ρ ∈ M, ∀ s x, (famF D ρ s).slot (g ρ) = some (3, x) → ∃ l, Ins a b (rowS (famF D) pv M) l ∧ llen a b q l = x.1) ∧
      (∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ e k + (hitF (D k) F G).card) ∧
      ∀ k i, ∑ z ∈ univ.filter ((D k).W i), (D k).load z - (e k + (Fintype.card (D k).Req)*(hitF (D k) F G).card) ≤ (univ.filter fun z => (D k).W i z ∧ ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z).card := by
  choose M₀ g₀ d1 d2 d3 d4 using hD
  let f : ∀ ρ : (k : K) × (D k).R, (D ρ.1).Req → Rq (D ρ.1).J := famF D
  let g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H := fun ρ => g₀ ρ.1 ρ.2
  let hit : (k : K) × (D k).R → Prop := fun ρ => ∃ s z, (f ρ s).slot (g ρ) = some z ∧ ((z.1 ≠ 3 ∧ ∃ w ∈ F, w ∈ cell H z) ∨ (z.1 = 3 ∧ z.2.1 ∈ G))
  let M₁ : Finset ((k : K) × (D k).R) := univ.filter fun ρ => ρ.2 ∈ M₀ ρ.1
  let M := M₁.filter fun ρ => ¬ hit ρ
  have m1 {ρ} (h : ρ ∈ M₁) : ρ.2 ∈ M₀ ρ.1 := (mem_filter.1 h).2
  have sub : M ⊆ M₁ := filter_subset _ _
  have cl {ρ} (h : ρ ∈ M₁) {s z} (hz : (f ρ s).slot (g ρ) = some z) : col z y = some (ι ρ.1) := hav _ _ _ (((d1 ρ.1 ρ.2 (m1 h)).2.1 s z hz).2)
  -- one slot belongs to one request
  have one : ∀ ρ ∈ M₁, ∀ ρ' ∈ M₁, ∀ s s' z, (f ρ s).slot (g ρ) = some z → (f ρ' s').slot (g ρ') = some z → (⟨ρ, s⟩ : (ρ : (k : K) × (D k).R) × (D ρ.1).Req) = ⟨ρ', s'⟩ := by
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
  have dis : ∀ x ∈ good, ∀ z ∈ good, x.1 ≠ 3 → z.1 ≠ 3 → x ≠ z → Disjoint (cell H x) (cell H z) := fun x ⟨k, hk⟩ z ⟨k', hk'⟩ h1 h2 h3 => pal.dis x z _ _ y h1 h2 h3 hk hk'
  -- few rows are hit
  have lost (k : K) : (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit).card ≤ (hitF (D k) F G).card := by
    have ex : ∀ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit → ∃ w, w ∈ hitF (D k) F G ∧ ∃ s z, (f ⟨k, ρ⟩ s).slot (g ⟨k, ρ⟩) = some z ∧ Sum.elim (fun u => z.1 ≠ 3 ∧ u ∈ cell H z) (fun u => z.1 = 3 ∧ z.2.1 = u) w := fun ρ h => by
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
  obtain ⟨q, p1, p2, p3, p4⟩ := rows_part (a := a) (b := b) hH f g (M : Set ((k : K) × (D k).R)) pv lk (S := rowS f pv M) good (fun v => mem_rowS) (fun ρ _ ρ' _ i i' σ σ' h1 h2 h3 => pk.inj ρ ρ' i i' σ σ' h1 h2 h3)
    (fun ρ hρ s x hx => ⟨_, cl (sub hρ) hx⟩) (fun ρ hρ s => (d1 ρ.1 ρ.2 (m1 (sub hρ))).1 s) (fun ρ hρ ρ' hρ' s s' x h1 h2 => one ρ (sub hρ) ρ' (sub hρ') s s' x h1 h2) dis
    (fun x ⟨k, hk⟩ h1 => by
      obtain ⟨x1, x2⟩ := x
      dsimp only at h1; subst h1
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
          · have e0 : ρ' = ρ₀ := congrArg Sigma.fst (pk.inj _ _ _ _ _ _ h3 h9 (h4.trans g2))
            exact e0 ▸ hρ'
          · have e0 : ρ' = ρ₀ := congrArg Sigma.fst (pk.inj _ _ _ _ _ _ h3 h8 (h4.trans g2))
            exact e0 ▸ hρ'
        exact ⟨ρ₀, hρ₀, s, rfl, .inl ⟨i₀, j₀, σ₀, τ₀, h7, h8, h9, ha ▸ h10⟩⟩)
  have inS {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (f ρ) i σ) : pv ρ i σ ∈ rowS f pv M := mem_rowS.2 ⟨ρ, hρ, i, σ, h, rfl⟩
  refine ⟨M, g, q, p1, p2, fun ρ hρ s z hz => ⟨((d1 ρ.1 ρ.2 (m1 (sub hρ))).2.1 s z hz).1, cl (sub hρ) hz⟩, fun v hv => ?_, fun l hl => ?_, fun ρ hρ s x hx => ?_, fun k i => ?_, fun k i => ?_⟩
  · obtain ⟨ρ, hρ, s, z, h1, h2, h3⟩ := p3 v hv
    exact ⟨fun hF => (mem_filter.1 (mem_coe.1 hρ)).2 ⟨s, z, h1, .inl ⟨h2, _, hF, h3⟩⟩, ρ, hρ, s, z, h1, h2, h3⟩
  · obtain ⟨ρ, hρ, s, x, h1, h2⟩ := p4 l hl
    exact ⟨ρ, hρ, s, x, h1, h2, fun h3 => (mem_filter.1 (mem_coe.1 hρ)).2 ⟨s, _, h1, .inr ⟨rfl, h3⟩⟩⟩
  · -- a length slot is the length of a link
    rcases h : f ρ s with _ | ⟨c, i⟩ | ⟨i, j, σ, τ⟩ | ⟨i, σ, c⟩
    · have hx : (f ρ s).slot (g ρ) = some (3, x) := hx
      rw [h] at hx; exact absurd hx (by simp [Rq.slot])
    · have hx : (f ρ s).slot (g ρ) = some (3, x) := hx
      rw [h] at hx
      have h1 := congrArg (fun z : Fin 4 × Fin H => z.1.val) (Option.some.inj hx)
      have h2 := c.2; have h1 : c.1 = 3 := h1; omega
    · obtain ⟨h1, h2, h3⟩ := pk.real ρ s i j σ τ h
      have hx : (f ρ s).slot (g ρ) = some (3, x) := hx
      rw [h] at hx
      have h4 : ln i j σ τ (g ρ) = x.1 := by
        unfold Rq.slot at hx; dsimp only at hx
        by_cases h' : ln i j σ τ (g ρ) < H
        · rw [dif_pos h'] at hx; exact congrArg (fun z : Fin 4 × Fin H => z.2.val) (Option.some.inj hx)
        · rw [dif_neg h'] at hx; exact absurd hx (by simp)
      refine ⟨lk ρ s, ?_, ?_⟩
      · rcases h3 with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · exact ⟨fun v hv => Sum.inr.inj (g1.symm.trans hv) ▸ inS hρ h1, by rw [g2]; exact inS hρ h2⟩
        · exact ⟨fun v hv => Sum.inr.inj (g1.symm.trans hv) ▸ inS hρ h2, by rw [g2]; exact inS hρ h1⟩
      · rw [← h4]
        unfold llen ln
        have q1 := p2 ρ hρ i σ h1; have q2 := p2 ρ hρ j τ h2
        rcases h3 with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · rw [g1, g2]; show ((q _ : ℤ) - (q _ : ℤ)).natAbs = _; rw [q1, q2]
        · rw [g1, g2]; show ((q _ : ℤ) - (q _ : ℤ)).natAbs = _; rw [q1, q2, ← Int.natAbs_neg, neg_sub]
    · obtain ⟨h1, g1, g2⟩ := pk.fix ρ s i σ c h
      have hx : (f ρ s).slot (g ρ) = some (3, x) := hx
      rw [h] at hx
      have h4 : fxl i σ c (g ρ) = x.1 := by
        unfold Rq.slot at hx; dsimp only at hx
        by_cases h' : fxl i σ c (g ρ) < H
        · rw [dif_pos h'] at hx; exact congrArg (fun z : Fin 4 × Fin H => z.2.val) (Option.some.inj hx)
        · rw [dif_neg h'] at hx; exact absurd hx (by simp)
      refine ⟨lk ρ s, ⟨fun v hv => (by rw [g1] at hv; cases hv), by rw [g2]; exact inS hρ h1⟩, ?_⟩
      rw [← h4]
      unfold llen fxl
      rw [g1, g2]; show ((c : ℤ) - (q _ : ℤ)).natAbs = _; rw [p2 ρ hρ i σ h1, ← Int.natAbs_neg, neg_sub]
  · -- lost rows of a class
    have h1 : (univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card ≤ (univ.filter fun ρ => (D k).cls ρ = i ∧ ρ ∉ M₀ k).card + (hitF (D k) F G).card := by
      refine (card_le_card (t := (univ.filter fun ρ => (D k).cls ρ = i ∧ ρ ∉ M₀ k) ∪ univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit) fun ρ hρ => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      · obtain ⟨-, h2, h3⟩ := mem_filter.1 hρ
        by_cases h4 : ρ ∈ M₀ k
        · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, ?_⟩⟩)
          exact Classical.byContradiction fun h5 => h3 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, h5⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h4⟩)
      · exact lost k
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_add] at h2
    exact h2.trans (add_le_add_right (d3 k i) _)
  · -- windows
    have h1 := (D k).used_ge (M := M₀ k) (g := g₀ k) (e := e k) (fun ρ hρ s s' x hs h2 => (d1 k ρ hρ).2.2 s s' x hs h2) (d2 k) (d4 k) i
    have h2 : (univ.filter fun z => (D k).W i z ∧ ∃ ρ ∈ M₀ k, ∃ s, ((D k).f ρ s).slot (g₀ k ρ) = some z).card ≤
        (univ.filter fun z => (D k).W i z ∧ ∃ ρ : (D k).R, (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M ∧ ∃ s, ((D k).f ρ s).slot (g ⟨k, ρ⟩) = some z).card + (Fintype.card (D k).Req)*(hitF (D k) F G).card := by
      let X : Finset (Fin 4 × Fin H) := (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∈ M₁.filter hit).biUnion fun ρ => univ.biUnion fun s => (((D k).f ρ s).slot (g₀ k ρ)).toFinset
      have hX : X.card ≤ (Fintype.card (D k).Req)*(hitF (D k) F G).card := by
        refine (card_biUnion_le_card_mul _ _ (Fintype.card (D k).Req) fun ρ _ => ?_).trans ?_
        · refine (card_biUnion_le_card_mul _ _ 1 fun s _ => ?_).trans (by rw [mul_one, card_univ])
          rcases ((D k).f ρ s).slot (g₀ k ρ) with _ | z <;> simp
        · rw [mul_comm]
          exact Nat.mul_le_mul_left _ (lost k)
      refine (card_le_card fun z hz => ?_).trans ((card_union_le _ X).trans (Nat.add_le_add_left hX _))
      obtain ⟨-, h3, ρ, h4, s, h5⟩ := mem_filter.1 hz
      by_cases h6 : hit ⟨k, ρ⟩
      · exact mem_union_right _ (mem_biUnion.2 ⟨ρ, mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, h6⟩⟩, mem_biUnion.2 ⟨s, mem_univ _, by rw [h5]; simp⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, ρ, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, h6⟩, s, h5⟩)
    have h3 := (Nat.cast_le (α := ℝ)).2 h2
    rw [Nat.cast_add, Nat.cast_mul] at h3
    linarith
end LargeTrees.LongChains
