import LargeTrees.ManyLeaves.ParityLeaves
import LargeTrees.ManyLeaves.ScheduledRows

/-!
# Class 2, large sites: from a state to a graceful labelling

**`State.finish`**: rows, parity leaves and `State.graceful` together. What is asked of the core: its labels are exceptional (`Xc`),
ordinary (classes `D1 x D2`) or lie in the zone `Zn` of the sections, and that zone is used up to `e₀` positions.
`g`: gap of the rows (batch sites only); `Bd`: bound for all site labels (converters are much larger than batch sites).
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {u v : Fin n} {C : Finset (Fin n)} {P : ℕ} {φ : Fin n → ℕ} {Δ : Finset ℕ} {lab lg : ℕ → ℕ} {H : Multiset ℕ}

set_option maxHeartbeats 4000000 in
theorem State.finish {G : SimpleGraph (Fin n)} (T₀ : Prune.Rooted G v) (h : State T₀.p u v C P φ Δ lab lg H) (huv : u ≠ v)
    {L₁ q g K : ℕ} {D : RowData L₁ q} {A E : ℤ} {κ : ℕ → ℕ} {own : ℤ → ℕ × Option (Option (ZMod q))} {Zn : ℤ → Prop} {Ed : Finset ℤ}
    (S : D.Sched P g A E κ K own Zn Ed) {Bd : ℕ} (hLg : L₁ ≤ Bd) (hgP : Bd < P) (hPn : P < n)
    -- the core
    (Xc : Finset ℕ) (hXc : ∀ m ∈ Xc, (m : ZMod L₁) ∈ D.D1)
    (hC : ∀ z ∈ C, z ≠ u → z ≠ v → φ z ∈ Xc ∨ ((φ z : ZMod L₁) ∈ D.D1 ∧ (φ z : ZMod q) ∈ D.D2) ∨
      ((φ z : ZMod L₁) ∈ D.Z1 ∧ (φ z : ZMod q) ≠ 0 ∧ Zn (φ z)))
    (hΔ : ∀ d ∈ Δ, (d ∈ Xc ∧ P - d ∈ Xc) ∨ ((d : ZMod L₁) ∈ D.D1 ∧ (d : ZMod q) ∈ D.D2))
    (hlg : ∀ d ∈ Δ, lg d = P + d → d ≤ g ∧ P + d < n) (hφn : ∀ y ∈ C, φ y < n) {e₀ : ℕ}
    (hZc : ∀ Z : Finset ℕ, (∀ y ∈ Z, 0 < y ∧ y < P ∧ (y : ZMod L₁) ∈ D.Z1 ∧ (y : ZMod q) ≠ 0 ∧ Zn y) →
      Z.card ≤ (C.filter fun z => (φ z : ZMod L₁) ∈ D.Z1).card + e₀)
    -- the sites
    (hsi : ∀ x l, D.SiteOf x l → ∃ z ∈ C, z ≠ u ∧ z ≠ v ∧ (φ z : ℤ) = l ∧ 2 * κ (own l).1 + 2 ≤ demand T₀.p C z)
    (hh : ∀ x ∈ C, x ≠ u → x ≠ v → demand T₀.p C x ≠ 0 → 2 ≤ demand T₀.p C x ∧ 2 * L₁ ∣ φ x ∧ 0 < φ x ∧ φ x < P ∧ (φ x ≤ Bd ∨ P ≤ φ x + Bd) ∧ φ x / 2 ∈ Xc ∧
      (∀ y ∈ C, 2 * φ y ≠ φ x ∧ 2 * len s(φ y, φ (T₀.p y)) ≠ φ x) ∧ ∀ d ∈ Δ, 2 * d ≠ φ x ∧ 2 * (P - d) ≠ φ x)
    -- the two anchors and the balance
    {Er dm : ℕ} (hEr : Er = (4 * g + 1) * (K + Ed.card + 2) + (2 * g + 1) * Xc.card) (hdm : dm = Xc.card + Er)
    (hdv : 2 * dm + 1 ≤ demand T₀.p C v) (hdu : n + e₀ + 2 * Er + 2 + 540 * (Bd + (2 * dm + 1) + L₁) ≤ P + demand T₀.p C u)
    (hav : ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ Bd), demand T₀.p C x + 2 * (2 * dm + 1) ≤
      ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ Bd), demand T₀.p C x) : Graceful G := by
  classical
  have hD := S.ok
  have hP := S.P_eq
  have hG := S.G_eq
  have P0 : 0 < P := by omega
  haveI : NeZero L₁ := ⟨hD.hL.ne'⟩
  have dPL : L₁ ∣ P := by
    have := (Dvd.intro_left _ rfl : (L₁ : ℤ) ∣ 4 * L₁).trans hD.dP
    rw [hP] at this; exact_mod_cast this
  have dP2 : 2 ∣ P := by
    have := ((Dvd.intro (2 * L₁) (by ring) : (2 : ℤ) ∣ 4 * L₁)).trans hD.dP
    rw [hP] at this; exact_mod_cast this
  have hSc : ∀ x x', D.Far x → |x' - x| ≤ D.G → 4 ∣ x' - x → (D.Su x' ↔ D.Su x) := hD.Sc
  have PL0 : (P : ZMod L₁) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 dPL
  have Pq0 : (P : ZMod q) = 0 := by have := hD.P0; rw [hP] at this; exact_mod_cast this
  -- the rows
  obtain ⟨Sk, hSk⟩ : ∃ Sk, Sk = (Ioo (0:ℤ) P).filter fun x => D.Far x ∧ ∃ m ∈ Xc, D.Cell x m := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (Ioo (0:ℤ) P).filter fun x => D.Far x ∧ ∀ m ∈ Xc, ¬ D.Cell x m := ⟨_, rfl⟩
  have mX : ∀ x, x ∈ X ↔ (0 < x ∧ x < P) ∧ D.Far x ∧ ∀ m ∈ Xc, ¬ D.Cell x m := fun x => by rw [hX, mem_filter, mem_Ioo]
  have cSk : Sk.card ≤ Xc.card := by
    have h1 : Sk ⊆ Xc.biUnion fun m => Sk.filter fun x => D.Cell x m := fun x hx => by
      obtain ⟨-, -, m, hm, h1⟩ := mem_filter.1 (hSk ▸ hx)
      exact mem_biUnion.2 ⟨m, hm, mem_filter.2 ⟨hx, h1⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 1 fun m _ => card_le_one.2 fun x hx y hy => ?_).trans (by rw [mul_one]))
    obtain ⟨h2, h3⟩ := mem_filter.1 hx
    obtain ⟨h4, h5⟩ := mem_filter.1 hy
    exact hD.cell_inj (mem_filter.1 (hSk ▸ h2)).2.1 (mem_filter.1 (hSk ▸ h4)).2.1 h3 h5
  have Ffar : ∀ x, D.Far x → (g : ℤ) < x ∧ 2 * x + 2 * g < P := fun x hx => by have := hD.far x hx; rwa [hG, hP] at this
  have cellP : ∀ x, D.Far x → ∀ y : ℤ, D.Cell x y → 0 < y ∧ y < P := fun x hx y hy => by
    have := hD.cell_pos hx hy; rw [hP] at this; exact ⟨this.1, this.2.1⟩
  have hH : ∀ z ∈ C.erase u, ∀ x ∈ X, D.Cell x (φ z) → D.Ref x ∧ ((φ z : ℤ) = x ∨ (φ z : ℤ) = P - x) := fun z hz x hx hc => by
    obtain ⟨-, hf, hn⟩ := (mX x).1 hx
    have hzv : z ≠ v := fun e => by have := (cellP x hf _ hc).2; rw [e, h.φv] at this; exact lt_irrefl _ this
    rcases hC z (mem_of_mem_erase hz) (ne_of_mem_erase hz) hzv with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact absurd hc (hn _ h1)
    · have := hD.ord hf hc (by exact_mod_cast h1) (by exact_mod_cast h2)
      rwa [hP] at this
    · exact (hD.sec S.noOp hSc S.su hf hc (by exact_mod_cast h1) (by exact_mod_cast h2) h3).elim
  have cPd : ∀ d ∈ Δ, ((P - d : ℕ) : ℤ) = P - d := fun d hd => Nat.cast_sub (by have := h.pos d hd; omega)
  have hΔ' : ∀ d ∈ Δ, ∀ x ∈ X, D.Cell x d ∨ D.Cell x (P - d) → D.Ref x ∧ ((d : ℤ) = x ∨ (P - d : ℤ) = x) ∧ lg d ≠ P + d := fun d hd x hx hc => by
    obtain ⟨-, hf, hn⟩ := (mX x).1 hx
    obtain ⟨p1, p2⟩ := h.pos d hd
    have h9 : D.Ref x ∧ ((d : ℤ) = x ∨ (P - d : ℤ) = x) := by
      rcases hΔ d hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hc with hc | hc
        · exact absurd hc (hn _ h1)
        · exact absurd (by rw [cPd d hd]; exact hc) (hn _ h2)
      · rcases hc with hc | hc
        · have := hD.ord hf hc (by exact_mod_cast h1) (by exact_mod_cast h2)
          rw [hP] at this
          exact ⟨this.1, this.2.imp id fun e => by rw [e]; ring⟩
        · have := hD.ord hf hc (by push_cast; rw [PL0, zero_sub]; exact hD.D1n _ h1) (by push_cast; rw [Pq0, zero_sub]; exact hD.D2n _ h2)
          rw [hP] at this
          exact ⟨this.1, this.2.symm.imp (fun e => by linarith) id⟩
    refine ⟨h9.1, h9.2, fun e => ?_⟩
    have h3 : (d : ℤ) ≤ g := by exact_mod_cast (hlg d hd e).1
    have h4 := Ffar x hf
    have h5 : (2 * d : ℤ) < P := by exact_mod_cast p2
    rcases h9.2 with e | e <;> linarith
  have costX : ∀ x ∈ X, 0 ≤ x ∧ cost A E x < A * ∑ i ∈ range K, (κ i : ℤ) := fun x hx => by
    obtain ⟨⟨h1, h2⟩, -⟩ := (mX x).1 hx
    exact ⟨h1.le, (cost_mono S.A1 h2.le).trans_lt S.sum⟩
  have hSuE : ∀ x ∈ X, D.Su x → x ≤ E := fun x _ h1 => by
    by_contra h2
    exact (S.su x).1 h1 (S.zE _ (by linarith))
  have cap := uses_cap hD S.cop S.A1 S.E0 S.k_eq S.noOp S.q2 S.m1 S.m2 S.m3 S.κ1 own S.o1 S.o2 S.o3 X costX hSuE
  have use0 : ∀ l : ℤ, D.uses X l ≠ 0 → ∃ x, D.SiteOf x l := fun l h1 => by
    by_contra h2
    push_neg at h2
    refine h1 ?_
    unfold RowData.uses
    rw [filter_eq_empty_iff.2 fun x _ h3 => h2 x h3.2, filter_eq_empty_iff.2 fun x _ h3 => h2 x h3.2, filter_eq_empty_iff.2 fun x _ h3 => h2 x h3.2]
    simp
  have useC : ∀ z ∈ C, D.uses X (φ z) = 0 ∨ (z ≠ u ∧ z ≠ v ∧ 2 * D.uses X (φ z) + 2 ≤ demand T₀.p C z) := fun z hz => by
    by_cases h1 : D.uses X (φ z) = 0
    · exact Or.inl h1
    obtain ⟨x, hx⟩ := use0 _ h1
    obtain ⟨z', hz', a1, a2, a3, a4⟩ := hsi x _ hx
    have : z' = z := h.inj hz' hz (by exact_mod_cast a3)
    rw [this] at a1 a2 a4
    have := cap (φ z)
    exact Or.inr ⟨a1, a2, by omega⟩
  obtain ⟨W, F, φ', w1, hCF, w2, w3, w4, hS', w5, w6⟩ := h.rows hD hP X (fun x hx => ((mX x).1 hx).2.1) hH hΔ'
    (fun x _ l hl => by obtain ⟨z, a1, -, -, a4, -⟩ := hsi x l hl; exact ⟨z, a1, a4⟩)
    (fun z hz => by rcases useC z hz with h1 | h1 <;> omega)
  have WP : ∀ m ∈ W, 0 < m ∧ m < P := fun m hm => by
    obtain ⟨x, hx, hc⟩ := (w1 m).1 hm
    have := cellP x ((mX x).1 hx).2.1 m hc; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  -- low copies of the uncovered positions
  obtain ⟨B, hB⟩ : ∃ B : Finset ℤ, B = (Ioo (0:ℤ) P).filter fun b : ℤ => 2 * b < P ∧ ∃ x, |x - b| ≤ D.G ∧ (¬ D.Far x ∨ x ∈ Sk) := ⟨_, rfl⟩
  have cB : B.card ≤ Er := by
    have := bad_card S.A1 S.K0 S.k_eq hG S.far Ed S.ed Sk B fun b hb => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 (hB ▸ hb)
      exact ⟨(mem_Ioo.1 h1).1, by rw [hP]; exact h2, h3⟩
    rw [hEr]; exact this.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cSk) _)
  have notB : ∀ b : ℤ, 0 < b → 2 * b < P → b ∉ B → ∀ x, |x - b| ≤ D.G → D.Far x ∧ x ∈ X := fun b h1 h2 h3 x h4 => by
    have h5 : ¬(¬ D.Far x ∨ x ∈ Sk) := fun h5 => h3 (hB ▸ mem_filter.2 ⟨mem_Ioo.2 ⟨h1, by linarith⟩, h2, x, h4, h5⟩)
    rw [not_or, not_not] at h5
    have h6 := Ffar x h5.1
    have h7 : 0 < x ∧ x < (P:ℤ) := ⟨by linarith [Int.natCast_nonneg g], by linarith [Int.natCast_nonneg g]⟩
    refine ⟨h5.1, (mX x).2 ⟨h7, h5.1, fun m hm hc => h5.2 (hSk ▸ mem_filter.2 ⟨mem_Ioo.2 h7, h5.1, m, hm, hc⟩)⟩⟩
  -- few classes stay open
  obtain ⟨Δ', eΔ'⟩ : ∃ Δ', Δ' = Δ.filter fun d => lab d ∉ W := ⟨_, rfl⟩
  rw [← eΔ'] at hS'
  have cΔ' : Δ'.card ≤ dm := by
    have h1 : Δ' ⊆ Xc ∪ Δ'.filter fun d : ℕ => (d : ℤ) ∈ B := fun d hd => by
      by_contra h2
      rw [mem_union, mem_filter, not_or, not_and] at h2
      have h3 := h2.2 hd
      obtain ⟨h4, h5⟩ := mem_filter.1 (eΔ' ▸ hd)
      obtain ⟨h6, h7⟩ := (hΔ d h4).resolve_left fun h8 => h2.1 h8.1
      obtain ⟨p1, p2⟩ := h.pos d h4
      obtain ⟨-, h8⟩ := notB d (by exact_mod_cast p1) (by exact_mod_cast p2) h3 d (by simp [hG])
      have hr : D.Ref d := ⟨by exact_mod_cast h6, by exact_mod_cast h7⟩
      refine h5 ((w1 _).2 ⟨d, h8, Or.inl ⟨hr, ?_⟩⟩)
      rcases h.hlab d h4 with e | e <;> rw [e]
      · exact ⟨0, by rw [RowData.cl_zero]⟩
      · exact ⟨1, by rw [RowData.cl_one, hP, cPd d h4]⟩
    have h2 : (Δ'.filter fun d : ℕ => (d : ℤ) ∈ B).card ≤ B.card :=
      card_le_card_of_injOn (fun d : ℕ => (d : ℤ)) (fun d hd => (mem_filter.1 hd).2) fun a _ b _ e => Nat.cast_injective (R := ℤ) e
    have := (card_le_card h1).trans (card_union_le _ _)
    omega
  -- occupied positions
  have cov : (D.D1 ∪ D.Z1).card * (P / L₁) ≤ (C ∪ F).card + e₀ + 2 * Er + 2 := by
    obtain ⟨m, hm⟩ := id dPL
    have h0 := card_class_range hD.hL (m := m) (D.D1 ∪ D.Z1)
    rw [← hm] at h0
    rw [Nat.div_eq_of_eq_mul_right hD.hL hm, ← h0]
    obtain ⟨ZF, hZF⟩ : ∃ ZF, ZF = (range P).filter fun y : ℕ => 0 < y ∧ (y : ZMod L₁) ∈ D.Z1 ∧ (y : ZMod q) ≠ 0 ∧ Zn y := ⟨_, rfl⟩
    have cZF := hZc ZF fun y hy => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 (hZF ▸ hy)
      exact ⟨h2, mem_range.1 h1, h3⟩
    have cW : W.card + (C.filter fun z => (φ z : ZMod L₁) ∈ D.Z1).card ≤ (C ∪ F).card := by
      rw [← card_sdiff_add_card_eq_card ((filter_subset _ _).trans subset_union_left : (C.filter fun z => (φ z : ZMod L₁) ∈ D.Z1) ⊆ C ∪ F)]
      refine Nat.add_le_add_right ((card_le_card fun y hy => ?_).trans (card_image_le (f := φ'))) _
      obtain ⟨x, hx, e⟩ := w4 y hy
      refine mem_image.2 ⟨x, mem_sdiff.2 ⟨hx, fun h1 => ?_⟩, e⟩
      obtain ⟨h2, h3⟩ := mem_filter.1 h1
      rw [w2 x h2] at e
      obtain ⟨x₀, hx₀, hc⟩ := (w1 y).1 hy
      have hxu : x ≠ u := fun e1 => by have := (WP y hy).1; rw [← e, e1, h.φu] at this; exact lt_irrefl _ this
      rw [← e] at hc
      obtain ⟨h4, h5⟩ := hH x (mem_erase.2 ⟨hxu, h2⟩) x₀ hx₀ hc
      have h6 : ((φ x : ℤ) : ZMod L₁) ∈ D.D1 := by
        rcases h5 with e1 | e1 <;> rw [e1]
        · exact h4.1
        · push_cast; rw [PL0, zero_sub]; exact hD.D1n _ h4.1
      exact disjoint_left.1 hD.disj (by exact_mod_cast h6) h3
    have cB1 : ((range P).filter fun y : ℕ => (y : ℤ) ∈ B).card ≤ B.card :=
      card_le_card_of_injOn (fun d : ℕ => (d : ℤ)) (fun d hd => (mem_filter.1 hd).2) fun a _ b _ e => Nat.cast_injective (R := ℤ) e
    have cB2 : ((range P).filter fun y : ℕ => (P - y : ℤ) ∈ B).card ≤ B.card :=
      card_le_card_of_injOn (fun d : ℕ => (P - d : ℤ)) (fun d hd => (mem_filter.1 hd).2) fun a _ b _ e => by
        have : (P - a : ℤ) = P - b := e
        omega
    have sub : ((range P).filter fun y : ℕ => (y : ZMod L₁) ∈ D.D1 ∪ D.Z1) ⊆ (({0, P / 2} : Finset ℕ) ∪ W ∪ ZF) ∪
        (((range P).filter fun y : ℕ => (y : ℤ) ∈ B) ∪ (range P).filter fun y : ℕ => (P - y : ℤ) ∈ B) := fun y hy => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      have h1' := mem_range.1 h1
      refine Classical.byContradiction fun hn => ?_
      simp only [mem_union, mem_insert, mem_singleton, mem_filter, not_or, not_and] at hn
      obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5, n6⟩ := hn
      have n5 := n5 h1
      have n6 := n6 h1
      have key : ∀ b : ℤ, 0 < b → 2 * b < P → b ∉ B → ((b = y ∧ 2 * (y : ℤ) < D.P) ∨ (b = D.P - y ∧ D.P < 2 * (y : ℤ))) → False := fun b b1 b2 b3 b4 => by
        have h3 := notB b b1 b2 b3
        rcases hD.cover b4 (fun x hx => (h3 x hx).1) (by exact_mod_cast h2) with ⟨x, x1, x2⟩ | ⟨h4, h5, -, h6⟩
        · exact n3 ((w1 y).2 ⟨x, (h3 x x1).2, x2⟩)
        · refine n4 (hZF ▸ mem_filter.2 ⟨h1, Nat.pos_of_ne_zero n1, by exact_mod_cast h4, by exact_mod_cast h5, ?_⟩)
          rcases b4 with ⟨-, b5⟩ | ⟨rfl, b5⟩
          · exact S.zlow y (by exact_mod_cast Nat.pos_of_ne_zero n1) b5
          · have h7 := h6.resolve_left (not_lt.2 b5.le)
            rw [S.su, not_not, sub_sub_cancel] at h7; exact h7
      have h2P : 2 * y ≠ P := fun e => n2 (by omega)
      rcases lt_or_gt_of_ne h2P with h3 | h3
      · exact key y (by exact_mod_cast Nat.pos_of_ne_zero n1) (by exact_mod_cast h3) n5 (Or.inl ⟨rfl, by rw [hP]; exact_mod_cast h3⟩)
      · exact key (P - y) (by omega) (by omega) n6 (Or.inr ⟨by rw [hP], by rw [hP]; exact_mod_cast h3⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le (({0, P / 2} : Finset ℕ) ∪ W ∪ ZF) (((range P).filter fun y : ℕ => (y : ℤ) ∈ B) ∪ (range P).filter fun y : ℕ => (P - y : ℤ) ∈ B)
    have c3 := card_union_le ((range P).filter fun y : ℕ => (y : ℤ) ∈ B) ((range P).filter fun y : ℕ => (P - y : ℤ) ∈ B)
    have c4 := card_union_le (({0, P / 2} : Finset ℕ) ∪ W) ZF
    have c5 := card_union_le ({0, P / 2} : Finset ℕ) W
    have c6 : ({0, P / 2} : Finset ℕ).card ≤ 2 := card_le_two
    omega
  -- parity leaves
  have half : ∀ x ∈ C, 2 * L₁ ∣ φ x → φ x / 2 ∈ Xc → ∀ m ∈ W, 2 * m ≠ φ x := fun x _ _ h1 m hm e => by
    obtain ⟨x₀, hx₀, hc⟩ := (w1 m).1 hm
    exact ((mX x₀).1 hx₀).2.2 _ h1 (by rw [← e, Nat.mul_div_cancel_left _ two_pos]; exact hc)
  have lens : ∀ y ∈ C ∪ F, (∃ y' ∈ C, len s(φ' y, φ' (T₀.p y)) = len s(φ y', φ (T₀.p y'))) ∨ len s(φ' y, φ' (T₀.p y)) ∈ W := fun y hy => by
    rcases mem_union.1 hy with h1 | h1
    · exact Or.inl ⟨y, h1, by rw [w2 y h1, w2 _ (h.cl y)]⟩
    have hyv : y ≠ v := fun e => disjoint_left.1 hCF h.hv (e ▸ h1)
    have back : len s(φ' y, φ' (T₀.p y)) ∈ (C.erase v).val.map (fun y => len s(φ y, φ (T₀.p y))) →
        ∃ y' ∈ C, len s(φ' y, φ' (T₀.p y)) = len s(φ y', φ (T₀.p y')) := fun h2 => by
      obtain ⟨y', h3, h4⟩ := Multiset.mem_map.1 h2
      exact ⟨y', mem_of_mem_erase h3, h4.symm⟩
    rcases (hS'.mem_len _).1 (Multiset.mem_map.2 ⟨y, mem_erase.2 ⟨hyv, hy⟩, rfl⟩) with h2 | ⟨d, h2, h3⟩
    · rcases Multiset.mem_add.1 h2 with h2 | h2
      · exact Or.inl (back ((h.mem_len _).2 (Or.inl (Multiset.mem_filter.1 h2).1)))
      · exact Or.inr h2
    · exact Or.inl (back ((h.mem_len _).2 (Or.inr ⟨d, (mem_filter.1 (eΔ' ▸ h2)).1, h3⟩)))
  have hh' : ∀ x ∈ C ∪ F, x ≠ u → x ≠ v → Odd (demand T₀.p (C ∪ F) x) → x ∈ C ∧ 2 * L₁ ∣ φ x ∧ (φ x ≤ Bd ∨ P ≤ φ x + Bd) ∧
      2 ∣ φ' x ∧ 0 < φ' x ∧ φ' x < 2 * P ∧ φ' x ≠ P ∧
      (∀ y ∈ C ∪ F, 2 * φ' y ≠ φ' x ∧ 2 * len s(φ' y, φ' (T₀.p y)) ≠ φ' x) ∧ ∀ d ∈ Δ', 2 * d ≠ φ' x ∧ 2 * (P - d) ≠ φ' x := fun x hx hxu hxv ho => by
    have hxC : x ∈ C := (mem_union.1 hx).resolve_right fun h1 => by rw [w6 x h1] at ho; exact absurd ho (by decide)
    have h1 := (w5 x hxC).1
    obtain ⟨-, a2, a3, a4, a5, a8, a6, a7⟩ := hh x hxC hxu hxv (fun h2 => by rw [h2] at h1; rw [Nat.le_zero.1 h1] at ho; exact absurd ho (by decide))
    have h2 := half x hxC a2 a8
    rw [w2 x hxC]
    refine ⟨hxC, a2, a5, (Dvd.intro _ rfl).trans a2, a3, by omega, a4.ne, fun y hy => ⟨?_, ?_⟩, fun d hd => a7 d (mem_filter.1 (eΔ' ▸ hd)).1⟩
    · rcases mem_union.1 hy with h3 | h3
      · rw [w2 y h3]; exact (a6 y h3).1
      · exact h2 _ (w3 y h3)
    · rcases lens y hy with ⟨y', h3, e⟩ | h3
      · rw [e]; exact (a6 y' h3).2
      · exact h2 _ h3
  obtain ⟨F', φ'', H'', hd2, k1, k2, S2, k3, k4, k5, k6, k7⟩ := hS'.halves fun x hx hxu hxv ho => (hh' x hx hxu hxv ho).2.2.2
  have useu : D.uses X (φ u) = 0 := (useC u h.hu).resolve_right fun h1 => h1.1 rfl
  have usev : D.uses X (φ v) = 0 := (useC v h.hv).resolve_right fun h1 => h1.2.1 rfl
  have eu : demand T₀.p (C ∪ F ∪ F') u = demand T₀.p C u := by have := w5 u h.hu; rw [useu] at this; omega
  have ev : demand T₀.p (C ∪ F ∪ F') v = demand T₀.p C v := by have := w5 v h.hv; rw [usev] at this; omega
  have dd : ∀ x ∈ C, demand T₀.p C x ≤ 2 * demand T₀.p (C ∪ F ∪ F') x ∧ demand T₀.p (C ∪ F ∪ F') x ≤ demand T₀.p C x := fun x hx => by
    by_cases hxu : x = u
    · rw [hxu, eu]; omega
    by_cases hxv : x = v
    · rw [hxv, ev]; omega
    have h1 := w5 x hx
    have h2 := k4 x (mem_union_left _ hx)
    have h3 := useC x hx
    by_cases h0 : demand T₀.p C x = 0
    · omega
    · have := (hh x hx hxu hxv h0).1
      omega
  have φC : ∀ x ∈ C, φ'' x = φ x := fun x hx => by rw [k1 x (mem_union_left _ hx), w2 x hx]
  have zero : ∀ x ∈ C ∪ F ∪ F', x ∉ C → demand T₀.p (C ∪ F ∪ F') x = 0 := fun x hx hxC => by
    rcases mem_union.1 hx with h1 | h1
    · have h2 := (mem_union.1 h1).resolve_left hxC
      have := (k4 x h1).1; rw [w6 x h2] at this; exact Nat.le_zero.1 this
    · exact k7 x h1
  have sumQ : ∀ (Q : ℕ → Prop) [DecidablePred Q], ∑ x ∈ ((C ∪ F ∪ F').erase u).filter (fun x => Q (φ'' x)), demand T₀.p (C ∪ F ∪ F') x =
      ∑ x ∈ (C.erase u).filter (fun x => Q (φ x)), demand T₀.p (C ∪ F ∪ F') x := fun Q _ => by
    refine (sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_erase.1 h1
      exact mem_filter.2 ⟨mem_erase.2 ⟨h3, mem_union_left _ (mem_union_left _ h4)⟩, by rw [φC x h4]; exact h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_erase.1 h1
      exact zero x h4 fun h5 => hx' (mem_filter.2 ⟨mem_erase.2 ⟨h3, h5⟩, by rw [← φC x h5]; exact h2⟩)
  have cls : ∀ y ∈ C ∪ F ∪ F', (φ'' y : ZMod L₁) ∈ D.D1 ∪ D.Z1 := fun y hy => by
    rcases mem_union.1 hy with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · rw [φC y h2]
        by_cases hyu : y = u
        · rw [hyu, h.φu, Nat.cast_zero]; exact mem_union_left _ S.zD1
        by_cases hyv : y = v
        · rw [hyv, h.φv, PL0]; exact mem_union_left _ S.zD1
        rcases hC y h2 hyu hyv with h3 | h3 | h3
        · exact mem_union_left _ (hXc _ h3)
        · exact mem_union_left _ h3.1
        · exact mem_union_right _ h3.1
      · rw [k1 y h1]
        obtain ⟨x, hx, hc⟩ := (w1 _).1 (w3 y h2)
        have := hD.cell_DZ ((mX x).1 hx).2.1 hc
        exact_mod_cast this
    · obtain ⟨x, hx, a1, a2, a3, a4⟩ := k2 y h1
      obtain ⟨b1, ⟨c, hc⟩, -⟩ := hh' x hx a1 a2 a3
      rw [w2 x b1, hc] at a4
      have : φ'' y = L₁ * c := by rw [mul_assoc] at a4; exact Nat.eq_of_mul_eq_mul_left two_pos a4
      rw [this]; push_cast; rw [ZMod.natCast_self, zero_mul]; exact mem_union_left _ S.zD1
  have negDZ : ∀ x : ZMod L₁, -x ∈ D.D1 ∪ D.Z1 → x ∈ D.D1 ∪ D.Z1 := fun x hx => by
    rw [← neg_neg x]
    exact (mem_union.1 hx).elim (fun h1 => mem_union_left _ (hD.D1n _ h1)) fun h1 => mem_union_right _ (hD.Z1n _ h1)
  obtain ⟨Fs, hFs⟩ : ∃ Fs, Fs = (range L₁).filter fun r : ℕ => (r : ZMod L₁) ∉ D.D1 ∪ D.Z1 := ⟨_, rfl⟩
  have cFs : Fs.card * (P / L₁) + (D.D1 ∪ D.Z1).card * (P / L₁) = P := by
    have h1 := card_class_range hD.hL (m := 1) (D.D1 ∪ D.Z1)
    have h2 := filter_card_add_filter_neg_card_eq_card (s := range L₁) (fun r : ℕ => (r : ZMod L₁) ∈ D.D1 ∪ D.Z1)
    rw [mul_one, mul_one] at h1
    rw [h1, ← hFs, card_range] at h2
    rw [← Nat.add_mul, Nat.add_comm, h2, Nat.mul_div_cancel' dPL]
  have hdem : ∀ x ∈ C ∪ F ∪ F', x ≠ u → demand T₀.p (C ∪ F ∪ F') x ≠ 0 → x ∈ C ∧ (x = v ∨ (2 * L₁ ∣ φ x ∧ φ x < P ∧ (φ x ≤ Bd ∨ P ≤ φ x + Bd))) :=
    fun x hx hxu h0 => by
      have hxC : x ∈ C := by_contra fun h1 => h0 (zero x hx h1)
      by_cases hxv : x = v
      · exact ⟨hxC, Or.inl hxv⟩
      obtain ⟨-, a2, -, a4, a5, -⟩ := hh x hxC hxu hxv fun h1 => h0 (Nat.le_zero.1 (h1 ▸ (dd x hxC).2))
      exact ⟨hxC, Or.inr ⟨a2, a4, a5⟩⟩
  refine S2.graceful T₀ huv (even_iff_two_dvd.2 dP2) P0 hPn (fun y hy => ?_) (fun d hd e => (hlg d (mem_filter.1 (eΔ' ▸ hd)).1 e).2)
    (fun x hx hxu hxv => (mem_union.1 hx).elim (fun h1 => k3 x h1 hxu hxv) fun h1 => by rw [k7 x h1]; exact Even.zero) (L := L₁) (B := Bd) (S := 2 * Δ'.card + 1) (J := 2) Fs hD.hL dPL hLg (by norm_num) (fun r hr => mem_range.1 (mem_filter.1 (hFs ▸ hr)).1)
    (fun r hr => ?_) ?_ (fun x hx hxu h0 => ?_) hgP ?_ ?_ ?_
  · rcases mem_union.1 hy with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · rw [φC y h2]; exact hφn y h2
      · rw [k1 y h1]; exact (WP _ (w3 y h2)).2.trans hPn
    · obtain ⟨x, hx, a1, a2, a3, a4⟩ := k2 y h1
      obtain ⟨b1, -⟩ := hh' x hx a1 a2 a3
      have := hφn x b1
      rw [w2 x b1] at a4; omega
  · obtain ⟨h1, h2⟩ := mem_filter.1 (hFs ▸ hr)
    rw [hFs]
    refine mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hD.hL), fun h3 => h2 (negDZ _ ?_)⟩
    rwa [ZMod.natCast_mod, Nat.cast_sub (mem_range.1 h1).le, ZMod.natCast_self, zero_sub] at h3
  · rw [filter_eq_empty_iff.2 fun y hy h1 => ?_, card_empty, zero_add]
    rw [hFs] at h1
    have := (mem_filter.1 h1).2
    rw [ZMod.natCast_mod] at this
    exact this (cls y hy)
  · obtain ⟨hxC, h1⟩ := hdem x hx hxu h0
    rw [φC x hxC]
    rcases h1 with rfl | ⟨a1, a2, a3⟩
    · rw [h.φv]; exact ⟨dPL, Or.inr ⟨by omega, by omega⟩⟩
    · exact ⟨(Dvd.intro_left _ rfl).trans a1, a3.imp id fun h1 => ⟨h1, by omega⟩⟩
  · rw [ev]; omega
  · have s1 : ∑ x ∈ ((C ∪ F ∪ F').erase u).filter (fun x => φ'' x ≤ Bd), demand T₀.p (C ∪ F ∪ F') x =
      ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ Bd), demand T₀.p (C ∪ F ∪ F') x := sumQ (fun m => m ≤ Bd)
    have s2 : ∑ x ∈ ((C ∪ F ∪ F').erase u).filter (fun x => ¬ φ'' x ≤ Bd), demand T₀.p (C ∪ F ∪ F') x =
      ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ Bd), demand T₀.p (C ∪ F ∪ F') x := sumQ (fun m => ¬ m ≤ Bd)
    rw [s1, s2]
    have h1 : ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ Bd), demand T₀.p (C ∪ F ∪ F') x ≤ ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ Bd), demand T₀.p C x :=
      sum_le_sum fun x hx => (dd x (mem_of_mem_erase (mem_filter.1 hx).1)).2
    have h2 : ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ Bd), demand T₀.p C x ≤ 2 * ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ Bd), demand T₀.p (C ∪ F ∪ F') x := by
      rw [mul_sum]; exact sum_le_sum fun x hx => (dd x (mem_of_mem_erase (mem_filter.1 hx).1)).1
    omega
  · have h1 := sum_demand (p := T₀.p) (C := C ∪ F ∪ F') fun x => mem_union_left _ (mem_union_left _ (h.cl x))
    rw [← add_sum_erase _ _ (mem_union_left _ (mem_union_left _ h.hu) : u ∈ C ∪ F ∪ F'), eu] at h1
    have h2 : (C ∪ F).card ≤ (C ∪ F ∪ F').card := card_le_card subset_union_left
    rw [show 20 * (2 + 1) ^ 3 = 540 from rfl]
    omega

end LargeTrees.ManyLeaves
