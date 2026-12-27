import LargeTrees.LongChains.Boundary.BundlePackets
import LargeTrees.LongChains.Labelling.Joined
import LargeTrees.LongChains.Rows.FirstLabelledLinks
import LargeTrees.LongChains.Rows.SeveralFamilies

/-!
# Classes 3/4: packets of all rows

**`shp_pk`**: marks of the main rows (`Marks`) and bundles (`BunPk`) on all scales give `RowPk` for the shapes `shpS` of `lab_all`, after cutting at the forced part `S₀`; packets of main rows may be linked to `S₀` (`LongChains/Rows/FirstLabelledLinks`). `pvS`, `lkS`: packets and links of the requests, `shp_act`: the packets of a row.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

variable {V 𝓛 R J₀ St J E : Type} {q L : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {hL : 0 < L} {mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)} {B : Bun J E} {n : ℕ → ℕ} {mJ : ℕ} {fx : R → J₀ → Option ℤ} {S₀ : Finset V} {q₀ : V → ℕ}

abbrev EM (J₀ : Type) := (J₀ × Option Bool) × (J₀ × Option Bool)

/-- Packets of the requests. -/
def pvS [Nonempty V] (Z : Bulk R J₀ (EM J₀) St) (hL : 0 < L) (fx : R → J₀ → Option ℤ) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (B : Bun J E) (n : ℕ → ℕ) (mJ : ℕ) (bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → V) :
    ∀ k, (shpS Z hL fx q B n mJ k).R → (shpS Z hL fx q B n mJ k).J → Option Bool → V
  | none, ρ => pvM mk ρ
  | some j, r => bnV bv ⟨j, r⟩

/-- Links of the requests. -/
def lkS [Nonempty 𝓛] (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (Z : Bulk R J₀ (EM J₀) St) (hL : 0 < L) (fx : R → J₀ → Option ℤ) (S₀ : Finset V) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (B : Bun J E) (n : ℕ → ℕ) (mJ : ℕ) (bl : (j : Fin mJ) × Fin (n j) → E → 𝓛) :
    ∀ k, (shpS Z hL fx q B n mJ k).R → (shpS Z hL fx q B n mJ k).Req → 𝓛
  | none, ρ => Sum.elim (lkM a b hL mk ρ) (conL a b mk S₀ ρ)
  | some j, r => bnL bl ⟨j, r⟩

/-- Row of a packet: `rw' v = some ⟨k, r⟩`. -/
theorem shp_act [Nonempty V] {Z : Bulk R J₀ (EM J₀) St} {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} (hZ : ∀ ρ, Z.D ρ = rowM a b hL mk dir ρ) (hm : Marks a b hL mk) {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → V} (k : Option (Fin mJ)) (r : (shpS Z hL fx q B n mJ k).R) (w : V) :
    (∃ i σ, Act ((shpS Z hL fx q B n mJ k).f r) i σ ∧ pvS Z hL fx mk B n mJ bv k r i σ = w) ↔
      match k, r with
      | none, ρ => ∃ i σ, mk w = some (ρ, i, σ)
      | some j, r => ∃ i σ, (σ ≠ none → B.ce i) ∧ bv ⟨j, r⟩ i σ = w := by
  cases k with
  | none =>
    show (∃ i σ, Act (Sum.elim ((Z.D r).f hL) (conR fx _ r)) i σ ∧ pvM mk r i σ = w) ↔ ∃ i σ, mk w = some (r, i, σ)
    rw [hZ]; unfold conR; simp only [act_con]
    exact exists_congr fun i => exists_congr fun σ => ⟨fun ⟨h1, h2⟩ => by obtain ⟨v, hv⟩ := (hm.act dir r i σ).1 h1; rwa [← h2, pvM_eq hm hv], fun h => ⟨(hm.act dir r i σ).2 ⟨w, h⟩, pvM_eq hm h⟩⟩
  | some j =>
    show (∃ (i : J ⊕ (Empty × SV 0 1)) (σ : Option Bool), Act (B.toRow.f one_pos) i σ ∧ bnV bv ⟨j, r⟩ i σ = w) ↔ ∃ i σ, (σ ≠ none → B.ce i) ∧ bv ⟨j, r⟩ i σ = w
    constructor
    · rintro ⟨i | s, σ, h1, h2⟩
      · exact ⟨i, σ, Bun.act.1 h1, h2⟩
      · exact s.1.elim
    · rintro ⟨i, σ, h1, h2⟩
      exact ⟨.inl i, σ, Bun.act.2 h1, h2⟩

/-- **All rows.** `sep`: no link joins a main packet and a bundle packet; `bs`: none joins a bundle packet and the forced part; `one`, `pos`: links of the main rows to the forced part. -/
theorem shp_pk [Nonempty V] [Nonempty 𝓛] {Z : Bulk R J₀ (EM J₀) St} {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} (hZ : ∀ ρ, Z.D ρ = rowM a b hL mk dir ρ) (hm : Marks a b hL mk) (hd : ∀ ρ x y l, mlk a b mk ρ x y l → dir ρ x y ∨ dir ρ y x)
    {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → V} {bl : (j : Fin mJ) × Fin (n j) → E → 𝓛} (bp : BunPk a b B bv bl) (dj : ∀ ρ i σ, (σ ≠ none → B.ce i) → mk (bv ρ i σ) = none)
    (sep : ∀ l u v, Jn a b l u v → mk u ≠ none → ∀ ρ i σ, (σ ≠ none → B.ce i) → v ≠ bv ρ i σ)
    (mS : ∀ z ∈ S₀, mk z = none) (bs : ∀ ρ i σ, (σ ≠ none → B.ce i) → bv ρ i σ ∉ S₀ ∧ ∀ l, ∀ z ∈ S₀, ¬ Jn a b l z (bv ρ i σ))
    (one : ∀ u p p', mk u ≠ none → LkS a b S₀ u p → LkS a b S₀ u p' → p = p') (pos : ∀ l z u x, z ∈ S₀ → Jn a b l z u → mk u = some x → ∃ i, x.2 = (.inl i, none)) (hfx : fx = conF a b mk S₀ q₀) :
    RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fS (shpS Z hL fx q B n mJ)) (fun ρ => pvS Z hL fx mk B n mJ bv ρ.1 ρ.2) (fun ρ => lkS a b Z hL fx S₀ mk B n mJ bl ρ.1 ρ.2) := by
  have h1 : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fun ρ => Sum.elim ((Z.D ρ).f hL) (conR fx _ ρ)) (pvM mk) (fun ρ => Sum.elim (lkM a b hL mk ρ) (conL a b mk S₀ ρ)) := by
    have h2 := hm.pk_con (q₀ := q₀) hd mS one pos
    rw [show (fun ρ => Sum.elim ((Z.D ρ).f hL) (conR fx _ ρ)) = fun ρ => Sum.elim ((rowM a b hL mk dir ρ).f hL) (conR fx (St × SV q L) ρ) from funext fun ρ => by rw [hZ], hfx]
    exact h2
  have m1 : ∀ ρ i σ, Act (Sum.elim ((Z.D ρ).f hL) (conR fx _ ρ)) i σ → mk (pvM mk ρ i σ) ≠ none := fun ρ i σ h => by
    have h := act_con.1 h
    rw [hZ] at h
    obtain ⟨v, hv⟩ := (hm.act dir ρ i σ).1 h
    rw [pvM_eq hm hv, hv]; simp
  have b1 : ∀ ρ (i : J ⊕ (Empty × SV 0 1)) σ, Act (B.toRow.f one_pos) i σ → ∃ i', (σ ≠ none → B.ce i') ∧ bnV bv ρ i σ = bv ρ i' σ := fun ρ i σ h => by
    rcases i with i | s
    · exact ⟨i, Bun.act.1 h, rfl⟩
    · exact s.1.elim
  have h2 : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fun _ : (j : Fin mJ) × Fin (n j) => B.toRow.f (q := 0) one_pos) (bnV bv) (bnL bl) := bp.pk.cutS (fun ρ i σ h => by obtain ⟨i', h3, h4⟩ := b1 ρ i σ h; rw [h4]; exact (bs ρ i' σ h3).1)
    fun l ρ i σ h => by
      obtain ⟨i', h3, h4⟩ := b1 ρ i σ h
      rw [h4]
      exact ⟨fun h5 h6 => (bs ρ i' σ h3).2 l _ h6 (.inr ⟨h5, rfl⟩), fun h5 v hv h6 => (bs ρ i' σ h3).2 l v hv (.inl ⟨h6, h5⟩)⟩
  refine RowPk.sig (a := cutA a b S₀ q₀) (b := cutB a b S₀) (K := Option (Fin mJ)) (𝓡 := fun k => (shpS Z hL fx q B n mJ k).R) (J := fun k _ => (shpS Z hL fx q B n mJ k).J) (Req := fun k _ => (shpS Z hL fx q B n mJ k).Req) (f := fun k r => (shpS Z hL fx q B n mJ k).f r)
    (pv := pvS Z hL fx mk B n mJ bv) (lk := lkS a b Z hL fx S₀ mk B n mJ bl) (fun k => ?_) (fun k k' ρ ρ' i i' σ σ' g1 g2 g3 => ?_) fun l k k' ρ ρ' i i' σ σ' g1 g2 g3 g4 => ?_
  · cases k with
    | none => exact h1
    | some j =>
      exact {
        inj := fun ρ ρ' i i' σ σ' g1 g2 g3 => by
          have g4 := h2.inj ⟨j, ρ⟩ ⟨j, ρ'⟩ i i' σ σ' g1 g2 g3
          obtain ⟨g5, g6⟩ := Sigma.mk.inj_iff.1 g4
          obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 g5).2
          rw [eq_of_heq g6]
        ct := fun l c ρ i σ g1 g2 g3 => by
          obtain ⟨⟨j', ρ₀⟩, r, i₀, σ₀, g5, g6⟩ := h2.ct l c ⟨j, ρ⟩ i σ g1 g2 g3
          obtain ⟨g7, -, g9⟩ := h2.fix ⟨j', ρ₀⟩ r i₀ σ₀ c g5
          have g10 : (⟨j, ρ⟩ : (j : Fin mJ) × Fin (n j)) = ⟨j', ρ₀⟩ := congrArg Sigma.fst (h2.inj _ _ _ _ _ _ g2 g7 (g3.symm.trans (g6 ▸ g9)))
          obtain ⟨rfl, g11⟩ := Sigma.mk.inj_iff.1 g10
          obtain rfl := eq_of_heq g11
          exact ⟨ρ, r, i₀, σ₀, g5, g6⟩
        fix := fun ρ r i σ c => h2.fix ⟨j, ρ⟩ r i σ c
        real := fun ρ r i i' σ τ => h2.real ⟨j, ρ⟩ r i i' σ τ
        all := fun l ρ i σ ρ' i' τ g1 g2 g3 g4 => by
          obtain ⟨⟨j', ρ₀⟩, r, i₀, i₁, σ₀, τ₀, g5, g6⟩ := h2.all l ⟨j, ρ⟩ i σ ⟨j, ρ'⟩ i' τ g1 g2 g3 g4
          -- the link lies in the row of its ends
          obtain ⟨g7, g8, g9⟩ := h2.real ⟨j', ρ₀⟩ r i₀ i₁ σ₀ τ₀ g5
          have g10 : (⟨j, ρ⟩ : (j : Fin mJ) × Fin (n j)) = ⟨j', ρ₀⟩ := by
            rw [← g6] at g9
            rcases g9 with ⟨g9, -⟩ | ⟨g9, -⟩
            · exact congrArg Sigma.fst (h2.inj _ _ _ _ _ _ g1 g7 (Sum.inr.inj (g3.symm.trans g9)))
            · exact congrArg Sigma.fst (h2.inj _ _ _ _ _ _ g1 g8 (Sum.inr.inj (g3.symm.trans g9)))
          obtain ⟨rfl, g11⟩ := Sigma.mk.inj_iff.1 g10
          obtain rfl := eq_of_heq g11
          exact ⟨ρ, r, i₀, i₁, σ₀, τ₀, g5, g6⟩ }
  · cases k with
    | none =>
      cases k' with
      | none => rfl
      | some j' =>
        obtain ⟨i'', g4, g5⟩ := b1 ⟨j', ρ'⟩ i' σ' g2
        exact absurd (dj ⟨j', ρ'⟩ i'' σ' g4) (by have g6 := m1 ρ i σ g1; have g3 : pvM mk ρ i σ = bnV bv ⟨j', ρ'⟩ i' σ' := g3; rwa [g3, g5] at g6)
    | some j =>
      cases k' with
      | none =>
        obtain ⟨i'', g4, g5⟩ := b1 ⟨j, ρ⟩ i σ g1
        exact absurd (dj ⟨j, ρ⟩ i'' σ g4) (by have g6 := m1 ρ' i' σ' g2; have g3 : bnV bv ⟨j, ρ⟩ i σ = pvM mk ρ' i' σ' := g3; rwa [← g3, g5] at g6)
      | some j' => exact congrArg some (congrArg Sigma.fst (congrArg Sigma.fst (h2.inj ⟨j, ρ⟩ ⟨j', ρ'⟩ i i' σ σ' g1 g2 g3)))
  · cases k with
    | none =>
      cases k' with
      | none => rfl
      | some j' =>
        obtain ⟨i'', g5, g6⟩ := b1 ⟨j', ρ'⟩ i' σ' g2
        have g7 := cut_rr g3
        exact absurd (g7.2.symm.trans (g4.trans g6)) (sep l _ _ (.inl ⟨g7.1, rfl⟩) (m1 ρ i σ g1) _ i'' σ' g5)
    | some j =>
      cases k' with
      | none =>
        obtain ⟨i'', g5, g6⟩ := b1 ⟨j, ρ⟩ i σ g1
        have g7 := cut_rr g3
        exact absurd g6 (sep l _ _ (.inr ⟨g7.1, rfl⟩) (by rw [← g7.2, g4]; exact m1 ρ' i' σ' g2) _ i'' σ g5)
      | some j' =>
        obtain ⟨⟨j₀, ρ₀⟩, r, i₀, i₁, σ₀, τ₀, g5, g6⟩ := h2.all l ⟨j, ρ⟩ i σ ⟨j', ρ'⟩ i' σ' g1 g2 g3 g4
        obtain ⟨g7, g8, g9⟩ := h2.real ⟨j₀, ρ₀⟩ r i₀ i₁ σ₀ τ₀ g5
        rw [← g6] at g9
        rcases g9 with ⟨g9, g10⟩ | ⟨g9, g10⟩
        · have e1 := congrArg Sigma.fst (congrArg Sigma.fst (h2.inj _ _ _ _ _ _ g1 g7 (Sum.inr.inj (g3.symm.trans g9))))
          have e2 := congrArg Sigma.fst (congrArg Sigma.fst (h2.inj _ _ _ _ _ _ g2 g8 (g4.symm.trans g10)))
          exact congrArg some (e1.trans e2.symm)
        · have e1 := congrArg Sigma.fst (congrArg Sigma.fst (h2.inj _ _ _ _ _ _ g1 g8 (Sum.inr.inj (g3.symm.trans g9))))
          have e2 := congrArg Sigma.fst (congrArg Sigma.fst (h2.inj _ _ _ _ _ _ g2 g7 (g4.symm.trans g10)))
          exact congrArg some (e1.trans e2.symm)

end LargeTrees.LongChains
