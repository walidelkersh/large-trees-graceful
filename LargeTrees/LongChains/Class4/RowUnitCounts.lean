import LargeTrees.LongChains.Layout.FromRows

/-!
# Class 4: row units and row units under greedy units

`UnitRows.row_card`: at most twice as many units in the rows as long units there. `UnitLay.gk_kids`: row units attached to a greedy unit are few.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph
open scoped Classical

/-- Sets compared fibre by fibre. -/
theorem card_le_fib {α β : Type} {f : α → β} {S T : Finset α} (t : Finset β) (hS : ∀ x ∈ S, f x ∈ t) (hT : ∀ x ∈ T, f x ∈ t) (h : ∀ b ∈ t, (S.filter fun x => f x = b).card ≤ (T.filter fun x => f x = b).card) : S.card ≤ T.card := by
  rw [card_eq_sum_card_fiberwise hS, card_eq_sum_card_fiberwise hT]; exact sum_le_sum h

section counts
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C E : Type} [Fintype C] {K : Fk C E} {kq : ℕ → ℝ} {U₁ T_u u v₀ Δ : ℕ}
    {ε₃ β ρ₂ X₀ X₁ η : ℝ} {B_lay N₁ W : ℕ} {e b : ℤ}

omit [Fintype C] in
theorem UnitRows.base_of (rp : UnitRows G K kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b) (x : rp.X) (c : Fin rp.K_rows) :
    rp.base x = some c ↔ rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ := by
  rw [rp.hbase_def]
  rcases h : rp.base_all x with _ | c'
  · simp
  · dsimp only
    split_ifs with hlt
    · constructor
      · intro e; cases e; congr 1
      · intro e; have h1 := Fin.mk.inj_iff.1 (Option.some.inj e); congr 1; exact Fin.ext h1
    · constructor
      · intro e; cases e
      · intro e; exact absurd (by rw [Option.some.inj e]; exact c.2) hlt

omit [Fintype C] in
/-- Units of the rows: at most twice the long ones. -/
theorem UnitRows.row_card (rp : UnitRows G K kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b) :
    (univ.filter fun x => rp.base x ≠ none).card ≤ 2*(univ.filter fun x => T_u*(2*W+1) ≤ (rp.U.C x).length ∧ rp.base x ≠ none).card := by
  have h1 := filter_card_add_filter_neg_card_eq_card (s := univ.filter fun x => rp.base x ≠ none) fun x => T_u*(2*W+1) ≤ (rp.U.C x).length
  have h2 : ((univ.filter fun x => rp.base x ≠ none).filter fun x => T_u*(2*W+1) ≤ (rp.U.C x).length) = univ.filter fun x => T_u*(2*W+1) ≤ (rp.U.C x).length ∧ rp.base x ≠ none := by
    rw [filter_filter]; exact filter_congr fun x _ => and_comm
  have h3 : ((univ.filter fun x => rp.base x ≠ none).filter fun x => ¬ T_u*(2*W+1) ≤ (rp.U.C x).length).card ≤ ((univ.filter fun x => rp.base x ≠ none).filter fun x => T_u*(2*W+1) ≤ (rp.U.C x).length).card := by
    have hm : ∀ p : rp.X → Prop, ∀ x ∈ (univ.filter fun x => rp.base x ≠ none).filter p, (rp.base x, rp.hf x) ∈ (univ : Finset (Option (Fin rp.K_rows) × Bool)).filter fun q => q.1 ≠ none := fun p x hx =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hx).1).2⟩
    refine card_le_fib (f := fun x => (rp.base x, rp.hf x)) _ (fun x hx => hm _ x (by convert hx)) (fun x hx => hm _ x (by convert hx)) fun q hq => ?_
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hq).2
    obtain ⟨q1, β'⟩ := q
    obtain rfl : q1 = some c := hc
    have s0 := rp.hV_sum 0 ⟨c.1, by have := rp.hK_split; omega⟩ β'
    have s1 := rp.hV_sum 1 ⟨c.1, by have := rp.hK_split; omega⟩ β'
    have s2 := rp.hV_sum 2 ⟨c.1, by have := rp.hK_split; omega⟩ β'
    dsimp only at s0 s1 s2
    rw [← card_filter] at s0 s1 s2
    have hf := rp.h_row_sh_fit
    have e1 : (((univ.filter fun x => rp.base x ≠ none).filter fun x => ¬ T_u*(2*W+1) ≤ (rp.U.C x).length).filter fun x => (rp.base x, rp.hf x) = (some c, β')).card ≤ rp.V 1 + rp.V 2 := by
      rw [← s1, ← s2]
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      obtain ⟨h4, h5⟩ := mem_filter.1 hx; obtain ⟨h6, h7⟩ := mem_filter.1 h4
      obtain ⟨h8, h9⟩ := Prod.mk.inj h5
      have h10 : x ∈ univ.filter fun x => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β' := mem_filter.2 ⟨mem_univ x, (rp.base_of x c).1 h8, h9⟩
      by_cases h11 : (rp.U.C x).length = 1
      · exact mem_union_left _ (mem_filter.2 ⟨h10, h11⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h10, h7, h11⟩)
    have e2 : rp.V 0 ≤ (((univ.filter fun x => rp.base x ≠ none).filter fun x => T_u*(2*W+1) ≤ (rp.U.C x).length).filter fun x => (rp.base x, rp.hf x) = (some c, β')).card := by
      rw [← s0]
      refine card_le_card fun x hx => ?_
      obtain ⟨h4, h5⟩ := mem_filter.1 hx; obtain ⟨-, h6, h7⟩ := mem_filter.1 h4
      have h8 := (rp.base_of x c).2 h6
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by rw [h8]; exact Option.some_ne_none _⟩, h5⟩, Prod.ext h8 h7⟩
    have e3 := e1.trans ((show rp.V 1 + rp.V 2 ≤ rp.V 0 by omega).trans e2)
    convert e3
  rw [h2] at h1 h3; omega

/-- Row units under greedy units are few. -/
theorem UnitLay.gk_kids {rp : UnitRows G K kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b} {L n₁ Zb kB W_row kt κ : ℕ} {s ρ : ℝ} (P : UnitLay rp L n₁ Zb kB W_row kt κ s ρ) (hT : 1 < T_u*(2*W+1)) :
    (univ.filter fun x => P.D.base x ≠ none ∧ ∃ y, (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up x = some (.inr y) ∧ P.D.gk U₁ rp.c₀ y).card ≤ (univ.filter fun x => rp.base x = none).card * (Δ+1) := by
  refine (card_le_card (t := (univ.filter fun y => rp.base y = none).biUnion fun y => univ.filter fun x => rp.base x ≠ none ∧ rp.U.up x = .inr y ∧ P.D.gk U₁ rp.c₀ y) fun x hx => ?_).trans (card_biUnion_le_card_mul _ _ _ fun y hy => ?_)
  · obtain ⟨h1, y, h2, h3⟩ := (mem_filter.1 hx).2
    have h4 := h3.1; rw [P.hDbase] at h1 h4
    exact mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, h4⟩, mem_filter.2 ⟨mem_univ _, h1, (rp.U.uf_inr.1 h2).2, h3⟩⟩
  · have hyb := (mem_filter.1 hy).2
    by_cases h1 : (rp.U.C y).length = 1
    · rcases (univ.filter fun x => rp.base x ≠ none ∧ rp.U.up x = .inr y ∧ P.D.gk U₁ rp.c₀ y).eq_empty_or_nonempty with h2 | ⟨x, hx⟩
      · rw [h2]; exact Nat.zero_le _
      · obtain ⟨h3, h4, -, h5⟩ := (mem_filter.1 hx).2
        have hE : ∀ x, rp.base x ≠ none → x ∉ rp.X_excl := fun x hbx h => hbx (by rw [rp.hbase_def, rp.hbase_all_excl x h])
        have hyE : y ∈ rp.X_excl := Classical.byContradiction fun hnot => by
          have hba := (rp.hbase_all_eq x (hE x h3) y hnot h4).1
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h3
          have hcy := (rp.base_of y c).2 (hba.symm.trans ((rp.base_of x c).1 hc))
          rw [hcy] at hyb; cases hyb
        have hl : ¬ P.D.lg y := fun h => by have := (P.hDlg y).1 h; omega
        obtain ⟨h6, h7, h8⟩ := h5.resolve_left hl
        rw [P.hDcu] at h8
        have hyN : y ∈ rp.N_all := by
          rw [rp.hXexcl_def] at hyE
          rcases mem_union.1 hyE with h | h
          · exact absurd ((P.hDfz y).2 ⟨hl, h, h8, h7⟩) h6
          · rcases mem_union.1 h with h | h
            · obtain ⟨r, c, h⟩ := (rp.hF_def y).1 h; exact absurd h (h8 r c)
            · exact h
        refine (card_le_card fun z hz => ?_).trans ((rp.hN_deg y hyN h1).trans (Nat.le_succ _))
        obtain ⟨k1, k2, -⟩ := (mem_filter.1 hz).2
        exact mem_filter.2 ⟨mem_univ _, k2, fun h => hE z k1 (by rw [rp.hXexcl_def]; exact mem_union_right _ (mem_union_right _ h))⟩
    · obtain ⟨z, -, hz⟩ := rp.h_one_kid y h1
      exact (card_le_one.2 fun a ha b hb => (hz a (mem_filter.1 ha).2.2.1).trans (hz b (mem_filter.1 hb).2.2.1).symm).trans (Nat.succ_le_succ (Nat.zero_le _))
end counts
end LargeTrees.LongChains
