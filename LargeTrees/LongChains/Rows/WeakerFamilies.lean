import LargeTrees.LongChains.Colouring.RowFamilies

/-!
# Classes 3/4: families with weaker constants

`Fam.weak`: the early and the late scales are combined with common constants. The classes and windows beyond the old number are empty.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r n' r' : ℕ} {c p₀ b c' p₀' : ℝ}

/-- **Weaker constants.** -/
def Fam.weak (D : Fam P H n r c p₀ b) (hb : 0 ≤ b) (hn : n ≤ n') (hr : r ≤ r') (hc : c ≤ c') (hp : p₀' ≤ p₀) : Fam P H n' r' c' p₀' b where
  R := D.R
  J := D.J
  Req := D.Req
  fR := D.fR
  fJ := D.fJ
  dJ := D.dJ
  fQ := D.fQ
  f := D.f
  p := D.p
  cls ρ := Fin.castLE hn (D.cls ρ)
  W i z := ∃ h : i.1 < n, D.W ⟨i.1, h⟩ z
  X₀ := D.X₀
  av := D.av
  tx := D.tx
  px := D.px
  cR := D.cR.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) hb)
  cX := D.cX.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) hb)
  cQ := D.cQ.trans hr
  p0 x hx := hp.trans (D.p0 x hx)
  p1 := D.p1
  dep := D.dep
  mn := D.mn
  txc x hx := (D.txc x hx).trans hr
  few t := (D.few t).trans hr
  ind := D.ind
  spr ρ := (D.spr ρ).mono hc (div_le_div_of_nonneg_right hc hb)
  sup ρ q := (D.sup ρ q).trans (div_le_div_of_nonneg_right hc hb)
  cap := D.cap

theorem Fam.Done.weak {D : Fam P H n r c p₀ b} {y : I → A} {e : ℝ} (h : D.Done y e) (he : 0 ≤ e) (hb : 0 ≤ b) (hn : n ≤ n') (hr : r ≤ r') (hc : c ≤ c') (hp : p₀' ≤ p₀) : (D.weak hb hn hr hc hp).Done y e := by
  obtain ⟨M, g, h1, h2, h3, h4⟩ := h
  refine ⟨M, g, h1, h2, fun j => ?_, fun i => ?_⟩
  · by_cases hj : j.1 < n
    · refine le_trans (Nat.cast_le.2 (card_le_card fun ρ hρ => ?_)) (h3 ⟨j.1, hj⟩)
      obtain ⟨-, h5, h6⟩ := mem_filter.1 hρ
      have h7 : (D.cls ρ).1 = j.1 := congrArg Fin.val h5
      exact mem_filter.2 ⟨mem_univ _, Fin.ext h7, h6⟩
    · refine le_trans (le_of_eq ?_) he
      refine Nat.cast_eq_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun {ρ} _ h5 => hj ?_))
      have h7 : (D.cls ρ).1 = j.1 := congrArg Fin.val h5.1
      rw [← h7]; exact (D.cls ρ).2
  · by_cases hi : i.1 < n
    · have e1 : (D.weak hb hn hr hc hp).W i = D.W ⟨i.1, hi⟩ := funext fun z => propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
      rw [e1]; exact h4 ⟨i.1, hi⟩
    · have e1 : ∀ z, ¬ (D.weak hb hn hr hc hp).W i z := fun z h => hi h.1
      have e2 : ∑ ρ, ∑ q, pr (D.p ρ) (fun ω => ∃ x, (D.f ρ q).slot ω = some x ∧ (D.weak hb hn hr hc hp).W i x) = 0 := sum_eq_zero fun ρ _ => sum_eq_zero fun q _ => by
        unfold pr
        rw [show (fun ω : D.J → Fin H => ch (∃ x, (D.f ρ q).slot ω = some x ∧ (D.weak hb hn hr hc hp).W i x)) = fun _ => (0:ℝ) from funext fun ω => ch_not fun ⟨x, _, h⟩ => e1 x h]
        exact RandomTree.Colour.constant _ _
      refine (sub_le_sub_right e2.le e).trans ((by linarith : (0:ℝ) - e ≤ 0).trans ?_)
      exact sum_nonneg fun ρ _ => sum_nonneg fun q _ => ch_nn _

end LargeTrees.LongChains
