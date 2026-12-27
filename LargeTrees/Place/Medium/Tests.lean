import LargeTrees.Place.Medium.Colouring
import LargeTrees.Place.Medium.Disagreement
import LargeTrees.Place.StartZone

/-!
# Shortfall of the tests

`test_unc`, `flat_unc`: the fractional pieces leave little uncovered at regular depth, for the tests on placed sites and for the count of objects.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function Real LargeTrees.Rows LargeTrees.Place.Med RandomTree.Colour
open scoped Classical

variable {m T J J₀ J₁ n L w H Y : ℕ} {P : Fin T → Fin (m+1)} {wt : Fin T → ℝ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {lo : Lf → Bool} {e : Lf → ℕ} {q τ c D ε δ : ℝ}
  {Us : Finset (Nm m)} {S : Nm m → Prop}

theorem flat_wn (Y : ℕ) : Wn (fun v : Nm m => ind (S v)) Y (3*Y : ℕ) := by
  intro i a
  have h1 : ∑ v : Nm m, ind (S v) * ind (v.1 = i ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y) ≤ ∑ v : Nm m, ind (v ∈ (Ico a (a+3*Y)).image fun y => (ob i y : Nm m)) :=
    sum_le_sum fun v _ => (mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)).trans (ind_mono fun ⟨h1, h2, h3⟩ =>
      mem_image.2 ⟨v.2.val, mem_Ico.2 ⟨h2, h3⟩, by rw [← h1]; exact ob_fin _ _⟩)
  refine h1.trans ?_
  rw [← card_ind]
  exact_mod_cast card_image_le.trans (by rw [Nat.card_Ico]; omega)

theorem flat_clr (Us : Finset (Nm m)) : Clr Us (fun v : Nm m => ind (S v)) Us.card 0 fun _ => 0 where
  self := by
    rw [card_ind]
    exact sum_le_sum fun v _ => mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)
  rel i i' α β t _ hβ := by
    have hβ0 : β ≠ 0 := by rcases hβ with h | h | h | h <;> rw [h] <;> norm_num
    rw [add_zero]
    calc _ ≤ ∑ v : Nm m, ∑ o ∈ Us, ind (v.1 = i ∧ α * (o.2.val : ℤ) + β * (v.2.val : ℤ) = t) := sum_le_sum fun v _ =>
          (mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)).trans ((ind_mono fun ⟨h1, o, h2, _, h3⟩ => ⟨o, h2, h1, h3⟩).trans (ind_ex _ _))
      _ = ∑ o ∈ Us, ∑ v : Nm m, ind (v.1 = i ∧ α * (o.2.val : ℤ) + β * (v.2.val : ℤ) = t) := sum_comm
      _ ≤ ∑ _o ∈ Us, (1:ℝ) := sum_le_sum fun o _ => by
          have h1 : (univ.filter fun v : Nm m => v.1 = i ∧ α * (o.2.val : ℤ) + β * (v.2.val : ℤ) = t).card ≤ 1 := card_le_one.2 fun v hv u hu => by
            obtain ⟨_, h1, h2⟩ := mem_filter.1 hv
            obtain ⟨_, h3, h4⟩ := mem_filter.1 hu
            have h5 : β * (v.2.val : ℤ) = β * (u.2.val : ℤ) := by linarith only [h2, h4]
            exact Prod.ext (h1.trans h3.symm) (Fin.ext (by exact_mod_cast mul_left_cancel₀ hβ0 h5))
          have h2 : ∑ v : Nm m, ind (v.1 = i ∧ α * (o.2.val : ℤ) + β * (v.2.val : ℤ) = t) =
              ((univ.filter fun v : Nm m => v.1 = i ∧ α * (o.2.val : ℤ) + β * (v.2.val : ℤ) = t).card : ℝ) := by
            rw [card_ind]; exact sum_congr rfl fun v _ => by simp only [mem_filter, mem_univ, true_and]
          rw [h2]; exact_mod_cast h1
      _ = Us.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  exc0 _ := le_rfl
  tot F := by rw [sum_const_zero]

/-- Shortfall of a test of total `M`, window `R` and largest weight `B`. -/
def bnd (m H L n w : ℕ) (ε D δ M R B : ℝ) : ℝ :=
  (ε + D + 2*H/m + 1/L) * M + ((4*n + 18) * R + (8*R + 4*δ*(80*M) + 4*B) + (8*L*R + 8*L*(80*M/w) + 16*L^2*(M/w + B)))

section
variable {q τ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/5) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m)

theorem Zo_zero : Zo m 0 0 = ∅ := by
  refine filter_false_of_mem fun v _ h => ?_
  have := v.2.2
  rcases h with ⟨_, h | h⟩ | ⟨_, h⟩ <;> omega

theorem any_unc (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (hYw : 2*w + 4 ≤ Y) (hYH : H < Y) (hYm : 4*Y ≤ m) (hJ : J₁ ≤ J₀) {ω : Nm m → ℝ} {M R B E : ℝ} {exc : ℤ → ℝ}
    (hS : ∀ v, ω v ≠ 0 → Reg J J₀ Y v) (hω : ∀ v, 0 ≤ ω v) (hB : ∀ v, ω v ≤ B) (hB0 : 0 ≤ B) (hM : ∑ v, ω v ≤ M) (hW : Wn ω Y R) (hC : Clr Us ω R E exc) (hE : E ≤ 80*M) (hδ : 0 ≤ δ) :
    ∑ v, ω v * (1 - pr (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) v - ∑ e' : Edg m L w Lf Bk, gW (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) h.hw e' *
      ind (v ∈ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e')) ≤ bnd m H L n w ε D δ M R B := by
  have h0 (v) (hv : ω v ≠ 0) : v.1 ≠ 0 ∧ ¬ Deep J Y v ∧ ¬ Nr J₀ v := hS v hv
  have h1 := bulk_unc (P:=(mcol m J q τ hq hq1 hτ hτ1 hm).P) (sel:=Colours.sel 0) h hYw hYH (mcol_lab hq hq1 hτ hτ1 hm) (mcol_len hq hq1 hτ hτ1 hm) (fun v => prob_nn _ _) hω
    (fun x => Classical.byContradiction fun h1 => (h0 _ h1).1 rfl) hB hB0 hM hW hC hYm
  have e1 : ∑ v, ω v * ind (Deep J Y v) = 0 := sum_eq_zero fun v _ => by
    by_cases h2 : ω v = 0
    · rw [h2, zero_mul]
    · rw [ind_neg (h0 v h2).2.1, mul_zero]
  have e2 : ∑ v, ω v * ind (Nr J₀ v) = 0 := sum_eq_zero fun v _ => by
    by_cases h2 : ω v = 0
    · rw [h2, zero_mul]
    · rw [ind_neg (h0 v h2).2.2, mul_zero]
  rw [e1, e2, add_zero, add_zero] at h1
  simp only [zone_eq h hJ]
  refine h1.trans ?_
  unfold bnd
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 4*δ)
  have a2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE hw0) (by positivity : (0:ℝ) ≤ 8*L)
  linarith only [a1, a2]

/-- Tests on placed sites. -/
theorem test_unc (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (hYw : 2*w + 4 ≤ Y) (hYH : H < Y) (hYm : 4*Y ≤ m) (hJ : J₁ ≤ J₀) (hδ : 0 ≤ δ) {cn : Fin T → Finset (Fin 4 × ℤ × ℤ)}
    {a b Rl M R B : ℝ} (hs : Spr P wt Us cn a b Rl M) (hRl : 0 ≤ Rl) (h1 : 2*(a + b*(3*Y : ℕ)) ≤ R) (h2 : 2*(Rl + 2*a) ≤ R) (h3 : 2*(a+b) ≤ B)
    {x : Fin 4 × Fin (m+1)} (hx : ∀ j, ∀ n ∈ cn j, ∀ l ∈ lns x, ¬ (n.1 = tg (knd x) 1 ∧ n.2.1 = l.1 ∧ n.2.2 = l.2)) :
    ∑ v, tw P wt x v * ind (Reg J J₀ Y v) * (1 - pr (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) v - ∑ e' : Edg m L w Lf Bk, gW (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) h.hw e' *
      ind (v ∈ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e')) ≤ bnd m H L n w ε D δ M R B := by
  have t0 := tw_nonneg (P:=P) (x:=x) hs.w0
  have le (v) : tw P wt x v * ind (Reg J J₀ Y v) ≤ tw P wt x v := mul_le_of_le_one_right (t0 v) (ind_le_one _)
  have nn (v) : 0 ≤ tw P wt x v * ind (Reg J J₀ Y v) := mul_nonneg (t0 v) (ind_nonneg _)
  have hC := hs.clr (J₁:=0) (J₀:=0) le_rfl hRl hx
  rw [Zo_zero, union_empty] at hC
  have hC' : Clr Us (tw P wt x) R (80*M) (excs wt cn x) := by
    refine ⟨hC.self.trans ?_, fun i i' α β t hα hβ => (hC.rel i i' α β t hα hβ).trans (add_le_add_right ?_ _), hC.exc0, hC.tot⟩ <;>
    · refine le_trans (le_of_eq ?_) h2
      push_cast; ring
  have hW : Wn (tw P wt x) Y R := fun i A => (hs.wn Y i A).trans h1
  exact any_unc hq hq1 hτ hτ1 hm h hYw hYH hYm hJ (fun v hv => Classical.byContradiction fun h4 => hv (by rw [ind_neg h4, mul_zero])) nn
    (fun v => (le v).trans ((hs.point v).trans h3)) ((mul_nonneg two_pos.le (add_nonneg hs.a0 hs.b0)).trans h3) ((sum_le_sum fun v _ => le v).trans hs.total) (hW.mono le) (hC'.mono le) le_rfl hδ

/-- Long lengths at regular depth. -/
def Dl (J J₀ Y : ℕ) (v : Nm m) : Prop := Reg J J₀ Y v ∧ v.1 = 2 ∧ m < v.2.val + J

theorem Dl_card : ∑ v : Nm m, ind (Dl J J₀ Y v) ≤ J := by
  have h1 : ∑ v : Nm m, ind (Dl J J₀ Y v) ≤ ∑ v : Nm m, ind (v ∈ (Ico (m+1-J) (m+1)).image fun d => (ob 2 d : Nm m)) := sum_le_sum fun v _ => ind_mono fun ⟨_, h2, h3⟩ =>
    mem_image.2 ⟨v.2.val, mem_Ico.2 ⟨by omega, v.2.2⟩, by rw [← h2]; exact ob_fin _ _⟩
  refine h1.trans ?_
  rw [← card_ind]
  exact_mod_cast card_image_le.trans (by rw [Nat.card_Ico]; omega)

/-- The number of objects. -/
theorem flat_unc (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (hYw : 2*w + 4 ≤ Y) (hYH : H < Y) (hYm : 4*Y ≤ m) (hJ : J₁ ≤ J₀) (hδ : 0 ≤ δ) {R Mf : ℝ} (hS : ∀ v, S v → Reg J J₀ Y v)
    (hMf : ∑ v, ind (S v) ≤ Mf) (h1 : ((3*Y : ℕ) : ℝ) ≤ R) (h2 : (Us.card : ℝ) ≤ R) :
    ∑ v, ind (S v) * (1 - pr (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) v - ∑ e' : Edg m L w Lf Bk, gW (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) h.hw e' *
      ind (v ∈ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e')) ≤ bnd m H L n w ε D δ Mf R 1 := by
  have hC := flat_clr (S:=S) Us
  refine any_unc hq hq1 hτ hτ1 hm h hYw hYH hYm hJ (fun v hv => hS v (Classical.byContradiction fun h4 => hv (ind_neg h4))) (fun v => ind_nonneg _) (fun v => ind_le_one _) zero_le_one hMf
    (fun i a => (flat_wn Y i a).trans h1) (E:=0) (exc:=fun _ => 0) ⟨hC.self.trans h2, fun i i' α β t hα hβ => (hC.rel i i' α β t hα hβ).trans (add_le_add_right h2 _), hC.exc0, hC.tot⟩
    (mul_nonneg (by norm_num) ((sum_nonneg fun v _ => ind_nonneg _).trans hMf)) hδ

theorem Reg_card : ∑ v : Nm m, ind (Reg J J₀ Y v) ≤ 3*(m+1 : ℕ) := by
  refine (sum_le_sum fun v _ => ind_le_one _).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast; exact le_rfl

end
end LargeTrees.Place
