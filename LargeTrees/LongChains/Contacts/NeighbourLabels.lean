import LargeTrees.LongChains.Class4.AllFamilies
import LargeTrees.LongChains.Class4.LabelRest
import LargeTrees.LongChains.Class4.LabellingFromSupply
import LargeTrees.LongChains.Hubs.ColouringDefs
import LargeTrees.LongChains.Hubs.FrozenDensity

/-!
# Class 4: the labels next to placed contacts

A contact head has one vertex, so the packets with the labels `H-z`, `H-1-z` next to it must be able to help it (`Lg`: long and allowed). `RsvT`: every tied label `z` has two reserved packets `rs z σ`.
**`rcv_fill`**: the free labels next to placed contacts get reserved packets. **`con_hits`**: contacts next to a label or with a length fixed in advance are few (`FstD.mir_bd`). **`rcv_lg`**: the occupied labels next to a placed contact belong to path rows.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {V 𝓛 Γ : Type} [Fintype V] [Fintype 𝓛] {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}

/-- Reserved packets of the tied labels. -/
structure RsvT {𝓡 : Type} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (ctr : Γ → V) (sd : Γ → Bool → V) (hub : V → Prop) (pt : V → Option (Prt 𝓡)) (tg : Fin H → Option (Fin H)) (hd : Fin H → V) (rs : Fin H → Bool → V) : Prop where
  inj : ∀ d d' z z' σ σ', tg d = some z → tg d' = some z' → rs z σ = rs z' σ' → z = z' ∧ σ = σ'
  nh : ∀ d d' z z' σ, tg d = some z → tg d' = some z' → rs z σ ≠ hd z'
  rsd : ∀ d z σ, tg d = some z → Rsd a b ctr sd hub pt (rs z σ)

/-- **Free labels next to placed contacts** get reserved packets. `OC`: occupied labels. -/
theorem rcv_fill {W : Type} (hH : 0 < H) {Y : Finset (Fin H)} {rs : Fin H → Bool → W} (inj : ∀ z ∈ Y, ∀ z' ∈ Y, ∀ σ σ', rs z σ = rs z' σ' → z = z' ∧ σ = σ') (OC : Finset ℕ) :
    ∃ (Sx : Finset W) (fx : W → ℕ), Set.InjOn fx Sx ∧ (∀ w ∈ Sx, ∃ z ∈ Y, ∃ σ, w = rs z σ ∧ (fx w = H - z.1 ∨ fx w = H - 1 - z.1) ∧ fx w ∉ OC) ∧
      ∀ z ∈ Y, ∀ x, x + z.1 = H ∨ x + z.1 + 1 = H → x ∈ OC ∨ ∃ w ∈ Sx, fx w = x := by
  haveI : Nonempty (Fin H × Bool) := ⟨(⟨0, hH⟩, true)⟩
  obtain ⟨lb, hlb⟩ : ∃ lb : Fin H × Bool → ℕ, lb = fun p => if p.2 then H - p.1.1 else H - 1 - p.1.1 := ⟨_, rfl⟩
  have lt (z : Fin H) : lb (z, true) = H - z.1 := by rw [hlb]; rfl
  have lf (z : Fin H) : lb (z, false) = H - 1 - z.1 := by rw [hlb]; rfl
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin H × Bool), J = univ.filter fun p => p.1 ∈ Y ∧ lb p ∉ OC ∧ (p.2 = false → ∀ z' ∈ Y, z'.1 ≠ p.1.1 + 1) := ⟨_, rfl⟩
  have mJ {p} : p ∈ J ↔ p.1 ∈ Y ∧ lb p ∉ OC ∧ (p.2 = false → ∀ z' ∈ Y, z'.1 ≠ p.1.1 + 1) := by rw [hJ, mem_filter]; exact and_iff_right (mem_univ _)
  have iJ : Set.InjOn (fun p : Fin H × Bool => rs p.1 p.2) (J : Set (Fin H × Bool)) := fun p hp p' hp' h => by
    obtain ⟨h1, h2⟩ := inj _ (mJ.1 (mem_coe.1 hp)).1 _ (mJ.1 (mem_coe.1 hp')).1 _ _ h
    exact Prod.ext h1 h2
  obtain ⟨fx, hfx⟩ : ∃ fx : W → ℕ, ∀ p ∈ J, fx (rs p.1 p.2) = lb p := ⟨fun w => lb (Function.invFunOn (fun p : Fin H × Bool => rs p.1 p.2) (J : Set (Fin H × Bool)) w), fun p hp => congrArg lb (iJ.leftInvOn_invFunOn (mem_coe.2 hp))⟩
  refine ⟨J.image fun p => rs p.1 p.2, fx, fun w hw w' hw' h => ?_, fun w hw => ?_, fun z hz x hx => ?_⟩
  · obtain ⟨⟨z, σ⟩, hp, rfl⟩ := mem_image.1 (mem_coe.1 hw); obtain ⟨⟨z', σ'⟩, hp', rfl⟩ := mem_image.1 (mem_coe.1 hw')
    have h1 : lb (z, σ) = lb (z', σ') := (hfx _ hp).symm.trans (h.trans (hfx _ hp'))
    have g1 := mJ.1 hp; have g2 := mJ.1 hp'
    have g3 := z.2; have g4 := z'.2
    have key : z = z' ∧ σ = σ' := by
      cases σ <;> cases σ' <;> simp only [lt, lf] at h1
      · exact ⟨Fin.ext (by omega), rfl⟩
      · exact absurd (by omega : z'.1 = z.1 + 1) (g1.2.2 rfl z' g2.1)
      · exact absurd (by omega : z.1 = z'.1 + 1) (g2.2.2 rfl z g1.1)
      · exact ⟨Fin.ext (by omega), rfl⟩
    rw [key.1, key.2]
  · obtain ⟨⟨z, σ⟩, hp, rfl⟩ := mem_image.1 hw
    refine ⟨z, (mJ.1 hp).1, σ, rfl, ?_, by rw [hfx _ hp]; exact (mJ.1 hp).2.1⟩
    rw [hfx _ hp]; cases σ
    exacts [.inr (lf z), .inl (lt z)]
  · by_cases ho : x ∈ OC
    · exact .inl ho
    refine .inr ?_
    have g3 := z.2
    have put : ∀ (z : Fin H) σ, z ∈ Y → lb (z, σ) = x → (σ = false → ∀ z' ∈ Y, z'.1 ≠ z.1 + 1) → ∃ w ∈ J.image fun p => rs p.1 p.2, fx w = x := fun z σ h1 h2 h3 =>
      have h4 : (z, σ) ∈ J := mJ.2 ⟨h1, by rw [h2]; exact ho, h3⟩
      ⟨_, mem_image_of_mem _ h4, (hfx _ h4).trans h2⟩
    rcases hx with hx | hx
    · exact put z true hz (by rw [lt]; omega) (fun h => by cases h)
    · by_cases h : ∃ z' ∈ Y, z'.1 = z.1 + 1
      · obtain ⟨z', h1, h2⟩ := h
        exact put z' true h1 (by rw [lt]; omega) (fun h => by cases h)
      · exact put z false hz (by rw [lf]; omega) (fun _ z' h1 h2 => h ⟨z', h1, h2⟩)

omit [Fintype V] [Fintype 𝓛] in
/-- **Labels fixed in advance at small depth**, low side. -/
theorem FstD.mir_bd {X X₂ X₃ o s : ℕ} {y₂ : ℕ → ℕ} {Y₀ Y Y₂ Z₂ : Finset ℕ} {S₀ : Finset V} {q₀ : V → ℕ} (f : FstD H s X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀) {σc σf : ℕ} (hs : s ≤ σc) (hf : σc ≤ σf) (oY : σc = s ∨ ∀ w ∈ Y, w < σc ∨ H < w + σc) (m : ℕ) :
    ((S₀.image q₀).filter fun w => σc ≤ w ∧ w ≤ σc + m ∧ w + σc ≤ H).card ≤ 5 + (if X ≤ m + s + 1 then Y.card else 0) + if X₂ ≤ 2*m + 2*σf + 2 then (dpY H Y₂ (2*m + 2*σf + 2)).card else 0 := by
  refine card_opt (A := ({s, H-s} : Finset ℕ) ∪ Y₀) (B := Y) ((card_union_le _ _).trans (Nat.add_le_add card_le_two f.y3)) le_rfl le_rfl fun w hw => ?_
  suffices h0 : (w = s ∨ w = H - s ∨ w ∈ Y₀) ∨ (X ≤ m + s + 1 ∧ w ∈ Y) ∨ (X₂ ≤ 2*m + 2*σf + 2 ∧ w ∈ dpY H Y₂ (2*m + 2*σf + 2)) from h0.imp_left fun h => by simpa [or_assoc] using h
  obtain ⟨g1, g2, g3, g4⟩ := mem_filter.1 hw
  rcases f.lab w g1 with ⟨h1, -⟩ | h1 | h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl (.inl (by omega))
  · exact .inl (.inr (.inl (by omega)))
  · exact .inl (.inr (.inr h1))
  · rcases oY with oY | oY
    · exact .inr (.inl ⟨by omega, h1⟩)
    · have := oY w h1; omega
  · exact .inr (.inr ⟨by omega, mem_filter.2 ⟨h1, by omega⟩⟩)

variable {I₀ Ω : Type} [Fintype I₀] [DecidableEq I₀] [Fintype Ω] {P : I₀ → Law Ω} {n r : ℕ} {c p₀ : ℝ}

omit [Fintype V] [Fintype 𝓛] in
set_option maxHeartbeats 800000 in
/-- **Few contacts touch the forced part**: by label, by length, or as neighbour in depth. -/
theorem con_hits {σ X X₂ X₃ o yc I U j Ic σc σf : ℕ} {y₂ : ℕ → ℕ} {Y₀ Y Y₂ Z₂ : Finset ℕ} {S₀ : Finset V} {q₀ : V → ℕ} (f0 : FstD H σ X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀) (hY : Y.card ≤ yc) (hI : I + 2*σ = H) (hIc : Ic + 2*σc = H) (hs : σ ≤ σc) (hf : σc ≤ σf) (oY : σc = σ ∨ ∀ w ∈ Y, w < σc ∨ H < w + σc) (hI0 : 0 < Ic) (hU : 0 < U) {Qf : ℕ → ℕ} (hQ : ∀ j, Qf j ≤ 2^j*U) {η' : ℕ → ℝ} (η1 : ∀ j, 0 ≤ η' j)
    {tg : Fin H → Option (Fin H)} (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) {b₁ : ℝ} {D : Fam P H n r c p₀ b₁} (x3 : D.X₀ = univ.filter fun z => 0 < ctB.load U Qf η' Ic σc j z) {Fc Fa : Finset ℕ}
    (hFc : Fc = (univ.filter fun z : Fin H => ∃ d, tg d = some z ∧ d.1 ∈ lenS H a b S₀ q₀).image Fin.val) (hFa : Fa = (S₀.image q₀ ∪ Fc) ∪ ((S₀.image q₀).image (fun w => H - w) ∪ (S₀.image q₀).image fun w => H - 1 - w)) :
    (hitF D Fa ∅).card ≤ 3*((5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0) + if X₂ ≤ 6*(2*(2^j*U)) + 2*σf + 2 then y₂ (6*(2*(2^j*U)) + 2*σf + 2) else 0) := by
  have tgZ : ∀ d z, tg d = some z → d.1 ∈ lenS H a b S₀ q₀ → d.1 ∈ Z₂ := fun d z h h1 => by
    obtain ⟨l, h2, h3⟩ := of_lenS h1
    obtain ⟨t', -, h4, -⟩ := htg d z h
    rcases f0.len l h2 with h5 | h5
    · omega
    · rwa [h3] at h5
  have hit3' : (hitF D (S₀.image q₀ ∪ Fc) ∅).card ≤ (5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0) + if X₂ ≤ 6*(2*(2^j*U)) + 2*σf + 2 then y₂ (6*(2*(2^j*U)) + 2*σf + 2) else 0 := by
    have h1 := f0.hit_bd ctB_ok.bun hU hQ hIc hs hf oY hI0 (sb_sub η1 (x3))
    have h2 : ((Fc.filter fun w => ∃ z ∈ D.X₀, z.1 ≠ 3 ∧ w ∈ cell H z).image Sum.inl : Finset (ℕ ⊕ ℕ)).card ≤ if X₂ ≤ 6*(2*(2^j*U)) + 2*σf + 2 then (dpZ H Z₂ (6*(2*(2^j*U)) + 2*σf + 2)).card else 0 := by
      refine card_image_le.trans ?_
      have ex : ∀ w ∈ Fc.filter fun w => ∃ z ∈ D.X₀, z.1 ≠ 3 ∧ w ∈ cell H z, ∃ d : ℕ, d ∈ dpZ H Z₂ (6*(2*(2^j*U)) + 2*σf + 2) ∧ ∃ d' z' : Fin H, d'.1 = d ∧ tg d' = some z' ∧ z'.1 = w := fun w hw0 => by
        obtain ⟨hw, z, g1, g2, g3⟩ := mem_filter.1 hw0
        rw [hFc] at hw
        obtain ⟨z', hz', rfl⟩ := mem_image.1 hw
        obtain ⟨-, d, g4, g5⟩ := mem_filter.1 hz'
        obtain ⟨t', g6, g7, g8⟩ := htg d z' g4
        have g9 := f0.lz _ (tgZ d z' g4 g5)
        rw [x3] at g1
        have g10 := SBun.load_near ctB_ok hQ (mem_filter.1 g1).2.ne'
        rw [if_neg g2] at g10
        obtain ⟨g11, g12, i, g13⟩ := g10
        rw [show ctB.sd i = true from rfl, if_pos rfl] at g13
        have g14 : z'.1 = z.2.1 ∨ z.1 = 1 ∧ (z'.1 = H - z.2.1 ∨ z'.1 = H - 1 - z.2.1) := g3
        rw [g11] at g14
        have g15 := g14.resolve_right fun h => absurd h.1 (by decide)
        exact ⟨d.1, mem_filter.2 ⟨tgZ d z' g4 g5, by omega⟩, d, z', rfl, g4, rfl⟩
      choose! k k1 k2 using ex
      have h5 : (Fc.filter fun w => ∃ z ∈ D.X₀, z.1 ≠ 3 ∧ w ∈ cell H z).card ≤ (dpZ H Z₂ (6*(2*(2^j*U)) + 2*σf + 2)).card := by
        refine card_le_card_of_injOn k (fun w hw => k1 w hw) fun w hw w' hw' h => ?_
        obtain ⟨d, z, h1, h2, h3⟩ := k2 w hw; obtain ⟨d', z', h1', h2', h3'⟩ := k2 w' hw'
        have : d = d' := Fin.ext (h1.trans (h.trans h1'.symm))
        subst this; rw [← h3, ← h3', Option.some.inj (h2.symm.trans h2')]
      split_ifs with g
      · exact h5
      · refine h5.trans (card_eq_zero.2 (filter_eq_empty_iff.2 fun z hz h6 => g ?_)).le
        have := f0.lz z hz; omega
    have h3 : hitF D (S₀.image q₀ ∪ Fc) ∅ ⊆ hitF D (S₀.image q₀) (lenS H a b S₀ q₀) ∪ (Fc.filter fun w => ∃ z ∈ D.X₀, z.1 ≠ 3 ∧ w ∈ cell H z).image Sum.inl := fun w hw => by
      rcases w with w | w
      · obtain ⟨h4, h5⟩ := mem_filter.1 (inl_mem_disjSum.1 hw)
        rcases mem_union.1 h4 with h4 | h4
        · exact mem_union_left _ (inl_mem_disjSum.2 (mem_filter.2 ⟨h4, h5⟩))
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨h4, h5⟩))
      · exact absurd (mem_filter.1 (inr_mem_disjSum.1 hw)).1 (not_mem_empty _)
    refine (card_le_card h3).trans ((card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans ?_))
    have := f0.dns (6*(2*(2^j*U)) + 2*σf + 2)
    split_ifs <;> omega
  have h1 := hit3'
  obtain ⟨L, hL⟩ : ∃ L, L = (S₀.image q₀).filter fun w => σc ≤ w ∧ w ≤ σc + 3*(2*(2^j*U)) ∧ w + σc ≤ H := ⟨_, rfl⟩
  have h2 : L.card ≤ (5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0) + if X₂ ≤ 6*(2*(2^j*U)) + 2*σf + 2 then y₂ (6*(2*(2^j*U)) + 2*σf + 2) else 0 := by
    have h3 := f0.mir_bd hs hf oY (3*(2*(2^j*U)))
    rw [← hL, show 2*(3*(2*(2^j*U))) = 6*(2*(2^j*U)) by ring] at h3
    have := f0.dns (6*(2*(2^j*U)) + 2*σf + 2)
    split_ifs at h3 ⊢ <;> omega
  have h3 : hitF D Fa ∅ ⊆ hitF D (S₀.image q₀ ∪ Fc) ∅ ∪ ((L.image fun w => H - w) ∪ L.image fun w => H - 1 - w).image Sum.inl := fun w hw => by
    rcases w with w | w
    · obtain ⟨h4, h5⟩ := mem_filter.1 (inl_mem_disjSum.1 hw)
      rw [hFa] at h4
      rcases mem_union.1 h4 with h4 | h4
      · exact mem_union_left _ (inl_mem_disjSum.2 (mem_filter.2 ⟨h4, h5⟩))
      · refine mem_union_right _ (mem_image_of_mem _ ?_)
        obtain ⟨z, g1, g2, g3⟩ := h5
        rw [x3] at g1
        have g10 := SBun.load_near ctB_ok hQ (mem_filter.1 g1).2.ne'
        rw [if_neg g2] at g10
        obtain ⟨g11, g12, i, g13⟩ := g10
        rw [show ctB.sd i = true from rfl, if_pos rfl] at g13
        have g14 : w = z.2.1 ∨ z.1 = 1 ∧ (w = H - z.2.1 ∨ w = H - 1 - z.2.1) := g3
        rw [g11] at g14
        have g15 := g14.resolve_right fun h => absurd h.1 (by decide)
        rcases mem_union.1 h4 with h4 | h4 <;> obtain ⟨w', g16, g17⟩ := mem_image.1 h4 <;> have g18 : w' < H := (by obtain ⟨v, -, h⟩ := mem_image.1 g16; exact h ▸ f0.part.lt v)
        · exact mem_union_left _ (mem_image.2 ⟨w', hL ▸ mem_filter.2 ⟨g16, by omega⟩, g17⟩)
        · exact mem_union_right _ (mem_image.2 ⟨w', hL ▸ mem_filter.2 ⟨g16, by omega⟩, g17⟩)
    · exact absurd (mem_filter.1 (inr_mem_disjSum.1 hw)).1 (not_mem_empty _)
  have h4 : (((L.image fun w => H - w) ∪ L.image fun w => H - 1 - w).image (Sum.inl : ℕ → ℕ ⊕ ℕ)).card ≤ L.card + L.card := card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have h5 := (card_le_card h3).trans (card_union_le _ _)
  omega

omit [Fintype 𝓛] in
/-- **Occupied labels next to a placed contact** belong to path rows. -/
theorem rcv_lg {mJ : ℕ} {Bk : Option (Fin mJ) → ℝ} {base : (I₀ → Ω) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (I₀ → Ω) → Option (Option (Option (Fin (mJ+mJ))))} {D : ∀ k, Fam P H n r c p₀ (Bk k)} {pv : ∀ ρ : (k : Option (Fin mJ)) × (D k).R, (D ρ.1).J → Option Bool → V}
    {y : I₀ → Ω} {er : Option (Fin mJ) → ℝ} {S₀ : Finset V} {q₀ q q₁ q' : V → ℕ} {M : Finset ((k : Option (Fin mJ)) × (D k).R)} {g : ∀ ρ : (k : Option (Fin mJ)) × (D k).R, (D ρ.1).J → Fin H} (st : RowsUpC a b base col (keyP mJ) D pv y er S₀ q₀ M g q)
    {hd : Fin H → V} {Yc : Finset (Fin H)} (p2 : ∀ w ∈ S₀ ∪ rowS (famF D) pv M, q₁ w = q w) (p6 : ∀ z ∈ Yc, q₁ (hd z) = z.1) (fl : Full H a b q') (k1 : ∀ w ∈ S₀ ∪ Yc.image hd ∪ rowS (famF D) pv M, q' w = q₁ w)
    {Lg : V → Prop} (lg2 : ∀ (ρ : (k : Option (Fin mJ)) × (D k).R), ρ.1 ≠ none → ∀ i σ, Act (famF D ρ) i σ → Lg (pv ρ i σ)) {z : Fin H} (nS : ∀ w ∈ S₀, q₀ w + z.1 ≠ H ∧ q₀ w + z.1 + 1 ≠ H) (hz : ∀ z' ∈ Yc, H < z'.1 + z.1)
    (rcl : ∀ x : Fin H, (x.1 = H - z.1 ∨ x.1 = H - 1 - z.1) → base y (false, x) = 2 ∧ col (0, x) y ≠ some none ∧ ∀ x', x ∈ cl3 x' → col (1, x') y = none) {w : V} (hw : q' w + z.1 = H ∨ q' w + z.1 + 1 = H)
    (ho : ∃ w' ∈ S₀ ∪ Yc.image hd ∪ rowS (famF D) pv M, q₁ w' = q' w) : Lg w := by
  obtain ⟨w', h2, h3⟩ := ho
  obtain rfl : w' = w := fl.inj ((k1 w' h2).trans h3)
  have hx : q' w' < H := fl.lt w'
  obtain ⟨x, hxx⟩ : ∃ x : Fin H, x.1 = q' w' := ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨r1, r3, r4⟩ := rcl x (by omega)
  rcases mem_union.1 h2 with h2 | h2
  · exfalso
    rcases mem_union.1 h2 with h2 | h2
    · have h4 : q' w' = q₀ w' := h3.symm.trans ((p2 w' (mem_union_left _ h2)).trans (st.old w' h2))
      have h5 := nS w' h2; omega
    · obtain ⟨z', hz', rfl⟩ := mem_image.1 h2
      have h5 := hz z' hz'; have h6 := p6 z' hz'; omega
  · obtain ⟨ρ, hρ, i, σ', h4, h5⟩ := mem_rowS.1 h2
    have h6 : (q' w' : ℤ) = vl H σ' (g ρ i) := by rw [← h3, p2 _ (mem_union_right _ h2), ← h5]; exact st.val _ hρ i σ' h4
    by_cases hk : ρ.1 = none
    swap
    · rw [← h5]; exact lg2 ρ hk i σ' h4
    exfalso
    have ek : keyP mJ ρ.1 = none := by rw [hk]; rfl
    have h10 := (g ρ i).2
    cases σ' with
    | none =>
      have h9 : g ρ i = x := Fin.ext (Nat.cast_injective (R := ℤ) (h6.symm.trans (by rw [hxx])))
      have h11 : q (pv ρ i none) = x.1 := by rw [← h9]; exact Nat.cast_injective (R := ℤ) (st.val _ hρ i none h4)
      obtain ⟨s, c', h7⟩ := h4
      have h8 := st.slt _ hρ s _ (show _ = some (c'.castSucc, g ρ i) by rw [h7]; rfl)
      rw [h9, ek] at h8
      fin_cases c'
      · exact r3 h8
      · exact absurd ((r4 _ (cl3_self _)).symm.trans h8) (by simp)
      · have h12 := (st.hol _ hρ s i h7 _ h11).2
        rw [r1] at h12; exact absurd h12 (by decide)
    | some τ =>
      obtain ⟨s, h7⟩ := h4
      have h8 := st.slt _ hρ s _ (show _ = some (((1 : Fin 3).castSucc : Fin 4), g ρ i) by rw [h7]; rfl)
      rw [ek] at h8
      have h9 : x ∈ cl3 (g ρ i) := mem_cl3.2 (by
        cases τ
        · have h11 : (q' w' : ℤ) = H - 1 - (g ρ i).1 := h6
          omega
        · have h11 : (q' w' : ℤ) = H - (g ρ i).1 := h6
          omega)
      exact absurd ((r4 _ h9).symm.trans h8) (by simp)

end LargeTrees.LongChains
