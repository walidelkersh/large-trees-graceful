import LargeTrees.Place.Tokens
import LargeTrees.Round.Availability
import LargeTrees.Rows.Main

/-!
# Rounding with colours

`colour_round`: a fractional choice of placements whose token loads are at most the token
probabilities rounds to a matching of available placements, for a colouring for which Lemma `rows`
and all prescribed counts hold.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function RandomTree.Colour RandomTree.Rounding LargeTrees.Rows LargeTrees.Round
open scoped Classical

variable {m H : ℕ} {C : Colours m H} {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]
  {s : E → Finset (Tok m H ι)} {w : E → ℝ} {r : ℕ}

/-- Fractional choice of placements `e`, using the tokens `s e` with weight `w e`. -/
structure Plan (C : Colours m H) (s : E → Finset (Tok m H ι)) (w : E → ℝ) (r : ℕ) : Prop where
  good : ∀ e, ∀ v ∈ s e, C.good v
  apart : ∀ e, ∀ u ∈ s e, ∀ v ∈ s e, u ≠ v → Disjoint (C.blk u) (C.blk v)
  nonempty : ∀ e, (s e).Nonempty
  rank : ∀ e, (s e).card ≤ r
  wnn : ∀ e, 0 ≤ w e
  load : ∀ v, C.good v → load s w v ≤ C.rate v

/-- Normalised availability. -/
def Xav (C : Colours m H) (v : Tok m H ι) (y : Fin (m+1) → Col H) : ℝ :=
  if C.good v then (if C.av y v then (C.rate v)⁻¹ else 0) else 1

theorem Plan.avail (h : Plan C s w r) :
    Avail s w C.P C.blk (Xav C) (((3+H)*C.B : ℕ):ℝ) (C.θ⁻¹) r where
  dep v y y' hy := by
    unfold Xav
    simp only [Colours.av_iff hy]
  nn v y := by
    unfold Xav
    split
    next hv => split; exacts [inv_nonneg.2 (C.th0.le.trans (Colours.rate_pos hv)), le_rfl]
    next => exact zero_le_one
  le v y := by
    have h1 : 1 ≤ C.θ⁻¹ := (one_le_inv₀ C.th0).2 (C.thq.trans (C.q1.trans (by norm_num)))
    unfold Xav
    split
    next hv =>
      split
      exacts [inv_anti₀ C.th0 (Colours.rate_pos hv), zero_le_one.trans h1]
    next => exact h1
  mean_one v := by
    by_cases hv : C.good v
    · have e (y : Fin (m+1) → Col H) : Xav C v y =
          (C.rate v)⁻¹ * if C.av y v then (1:ℝ) else 0 := by
        unfold Xav; rw [if_pos hv]; split <;> simp
      rw [show Xav C v = _ from funext e, RandomTree.Colour.mul, Colours.mean_av hv,
        inv_mul_cancel₀ (C.th0.trans_le (Colours.rate_pos hv)).ne']
    · have e (y : Fin (m+1) → Col H) : Xav C v y = 1 := if_neg hv
      rw [show Xav C v = _ from funext e]
      exact constant _ _
  small v := by
    refine Nat.cast_le.2 ((Colours.blk_card v).trans ?_)
    exact Nat.le_mul_of_pos_left _ (by omega)
  few i := by
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (Colours.blk_few (C:=C) (ι:=ι) i))
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
  disj := h.apart
  nonempty := h.nonempty
  rank := h.rank
  wnn := h.wnn
  cap v y := by
    by_cases hv : C.good v
    · have h1 := C.th0.trans_le (Colours.rate_pos hv)
      unfold Xav
      rw [if_pos hv]
      split
      · rw [inv_mul_le_iff₀ h1, mul_one]; exact h.load v hv
      · rw [zero_mul]; exact zero_le_one
    · have h1 : RandomTree.Rounding.load s w v = 0 := sum_eq_zero fun e _ => by
        rw [inc, if_neg fun h2 => hv (h.good e v h2), mul_zero]
      rw [h1, mul_zero]; exact zero_le_one

/-- The colours have the rates required by Lemma `rows`. -/
theorem Colours.pr_eq (C : Colours m H) : (∀ i : Fin 3, i ≠ 2 → ∀ x, 1 ≤ x → x ≤ m →
    pr C.P (sel H) (ob i x) = C.q) ∧ ∀ d, 1 ≤ d → d ≤ m → pr C.P (sel H) (ob 2 d) = C.pd d := by
  have key (i : Fin 3) (x : ℕ) : pr C.P (sel H) (ob i x) =
      mean (C.P (ob i x : Nm m).2) (fun z => if sel H z i then (1:ℝ) else 0) := rfl
  have hq (i : Fin 3) (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ m) : C.qq (ob i x : Nm m).2 = C.q :=
    if_neg (by rw [ob_val h2]; omega)
  constructor
  · intro i hi x h1 h2
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert hi; revert i; decide
    · rw [key]
      have e (z : Col H) : (if sel H z 0 then (1:ℝ) else 0) = if z.1.1 = 0 then (1:ℝ) else 0 :=
        if_congr (by simp [sel]) rfl rfl
      simp only [e]
      rw [C.mean_hue _ fun z : Hue => if z.1 = 0 then (1:ℝ) else 0, hue_mean, hq 0 x h1 h2]
      simp
    · rw [key]
      have e (z : Col H) : (if sel H z 1 then (1:ℝ) else 0) = if z.1.1 = 1 then (1:ℝ) else 0 :=
        if_congr (by simp [sel]) rfl rfl
      simp only [e]
      rw [C.mean_hue _ fun z : Hue => if z.1 = 1 then (1:ℝ) else 0, hue_mean, hq 1 x h1 h2]
      simp
  · intro d h1 h2
    rw [key]
    have e (z : Col H) : (if sel H z 2 then (1:ℝ) else 0) =
        if z.1.2 = true ∧ z.1.1 ≠ 0 then (1:ℝ) else 0 := if_congr (by simp [sel]) rfl rfl
    have hp : C.pp (ob 2 d : Nm m).2 = C.pd d := by
      unfold pp
      rw [if_neg (by rw [ob_val h2]; omega), ob_val h2]
    have hq1 : (1:ℝ) - C.q ≠ 0 := by linarith only [C.q1]
    simp only [e]
    rw [C.mean_hue _ fun z : Hue => if z.2 = true ∧ z.1 ≠ 0 then (1:ℝ) else 0, hue_mean,
      hq 2 d h1 h2, hp]
    simp
    field_simp
    ring

/-- **Rounding with colours.** -/
theorem colour_round {q K : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/4) (hK : 0 ≤ K) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
    ∀ (H B r : ℕ) (θ ε T L : ℝ), 1 ≤ r → 0 < B → 0 < θ → 0 < ε → 0 < T → 0 < L →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ J : ℕ, ξ*m ≤ J → 2*J ≤ m →
    ∀ C : Colours m H, C.B = B → C.q = q → C.θ = θ →
    (∀ d : ℕ, 1 ≤ d → d + J ≤ m → |C.pd d - q*(1 + τ*(1 - 2*d/m))| ≤ q*(K*τ^2)) →
    ∀ (E ι O : Type) [Fintype E] [Fintype ι] [DecidableEq ι] [Fintype O]
      (s : E → Finset (Tok m H ι)) (w : E → ℝ) (c : O → E → ℝ), Plan C s w r →
    (∀ u v, u ≠ v → link s w u v ≤ q₀) → Fintype.card O ≤ 8*m → (∀ j e, c j e ∈ Set.Icc 0 L) →
    (∀ j, ∑ e, w e*c j e ≤ T*m) →
    ∀ U : (Fin (m+1) → Col H) → Prop, prob (product C.P) (fun y => ¬ U y) ≤ 1/4 →

    ∃ (y : Fin (m+1) → Col H) (M : Finset E), (∀ x, (C.P x).mass (y x) ≠ 0) ∧ Matching s M ∧ (∀ e ∈ M, ∀ v ∈ s e, C.av y v) ∧
      (∀ j, |(∑ e ∈ M, c j e) - ∑ e, w e*c j e| ≤ ε*m) ∧
      (∀ X, Edits m J ρ X (drawn (Colours.sel H) y) → (objs m X).val ∈ (num m).T) ∧ U y := by
  obtain ⟨τ₀, h0, h1⟩ := rows hq (hq1.trans (by norm_num)) hK
  refine ⟨τ₀, h0, fun τ ht hτ => ?_⟩
  obtain ⟨ρ, hρ, h2⟩ := h1 τ ht hτ
  refine ⟨ρ, hρ, fun ξ hξ hξ1 H B r θ ε T L hr hB hθ hε hT hL => ?_⟩
  obtain ⟨m₁, h3⟩ := h2 ξ hξ hξ1 (1/4) (by norm_num)
  have hR : (0:ℝ) < (((3+H)*B : ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hB
  obtain ⟨q₀, γ, c₀, hq₀, hγ, hc₀, h5⟩ := round_avail (R:=(((3+H)*B : ℕ):ℝ)) (p:=max 1 θ⁻¹) hr hT hε hR
    (le_max_left _ _)
  obtain ⟨a, had⟩ : ∃ a, a = γ/(32*L) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [had]; positivity
  obtain ⟨m₃, h6⟩ := exists_nat_ge (2*L*(a - Real.log a)/γ)
  obtain ⟨m₄, h7⟩ := exists_nat_ge (256*L^2/c₀^2)
  refine ⟨q₀, hq₀, max 1 (max m₁ (max m₃ m₄)), le_max_left _ _, ?_⟩
  intro m hm J hJ hJ2 C hCB hCq hCθ hpd E ι O _ _ _ _ s w c hP hlink hN hc htot U hU
  have g0 : 1 ≤ m := (le_max_left _ _).trans hm
  have g1 : m₁ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have g3 : m₃ ≤ m := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm
  have g4 : m₄ ≤ m := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast g0
  subst hCB hCq hCθ
  have hθ1 : max 1 C.θ⁻¹ = C.θ⁻¹ :=
    max_eq_right ((one_le_inv₀ C.th0).2 (C.thq.trans (C.q1.trans (by norm_num))))
  rw [hθ1] at h5
  have hN' : (Fintype.card O : ℝ) ≤ 8*m := by exact_mod_cast hN
  have e1 := h3 m g1 J hJ C.pd (Col H) C.P (Colours.sel H) ⟨hJ2, hpd, C.pr_eq.1, fun d h8 h9 =>
    C.pr_eq.2 d h8 (by omega)⟩
  have e3 := h5 (Tok m H ι) E O (Fin (m+1)) (Col H) s w c C.P C.blk (Xav C) m L hP.avail hm0 hL hlink
    hc htot (by
      have h8 : 2*L*(a - Real.log a) ≤ γ*m := by
        rw [mul_comm γ]; exact (div_le_iff₀ hγ).1 (h6.trans (by exact_mod_cast g3))
      have h9 : (0:ℝ) < 2*(Fintype.card O) + 1 := by positivity
      have h10 := Real.log_le_sub_one_of_pos (mul_pos ha h9)
      rw [Real.log_mul ha.ne' h9.ne'] at h10
      have h11 : a*(2*(Fintype.card O) + 1) ≤ a*(16*m+1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hN']) ha.le
      have h12 : L*(a*(16*m)) = γ*m/2 := by rw [had]; field_simp; ring
      have h13 := mul_le_mul_of_nonneg_left (h10.trans (sub_le_sub_right h11 1)) hL.le
      linarith only [h8, h12, h13])
  have e4 : 4*(Fintype.card O : ℝ)*Real.exp (-(c₀*m/L)) ≤ 1/4 := by
    have h8 : 256*L^2/c₀^2 ≤ (m:ℝ) := h7.trans (by exact_mod_cast g4)
    have h9 : (c₀*m/L)^2/2 ≤ Real.exp (c₀*m/L) := by
      have := Real.pow_div_factorial_le_exp (c₀*m/L) (by positivity) 2
      norm_num [Nat.factorial] at this
      exact this
    have h10 : 128*(m:ℝ) ≤ (c₀*m/L)^2/2 := by
      rw [div_le_iff₀ (by positivity)] at h8
      rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h8 hm0.le]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [h9, h10, hN']
  have e0 : prob (product C.P) (fun y => ¬ ∀ x, (C.P x).mass (y x) ≠ 0) ≤ 0 := by
    refine sum_nonpos fun y _ => ?_
    dsimp only
    split
    next h8 =>
      push_neg at h8
      obtain ⟨x, hx⟩ := h8
      have h9 : (product C.P).mass y = 0 := prod_eq_zero (mem_univ x) hx
      rw [h9, zero_mul]
    next => rw [mul_zero]
  have e5 := prob_and _ e0 (prob_and _ (prob_and _ e1 hU) (e3.trans e4))
  by_contra hno
  have e6 : prob (product C.P) (fun _ => ¬ False) ≤ 0 + (1/4 + 1/4 + 1/4) := by
    refine (prob_sub _ fun y hy => ?_).trans e5
    obtain ⟨h7, ⟨h8, h9⟩, M, h10, h11, h12⟩ := hy
    refine hno ⟨y, M, h7, h10, fun e he v hv => ?_, h12, h8, h9⟩
    have h13 := h11 e he v hv
    unfold Xav at h13
    rw [if_pos (hP.good e v hv)] at h13
    exact Classical.byContradiction fun h14 => h13 (if_neg h14)
  have e7 : prob (product C.P) (fun _ => ¬ False) = 1 := by
    unfold prob
    simp only [not_false_eq_true, if_true]
    exact constant _ _
  rw [e7] at e6
  norm_num at e6

end LargeTrees.Place
