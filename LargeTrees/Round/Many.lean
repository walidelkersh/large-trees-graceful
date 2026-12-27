import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LargeTrees.Round.ExponentialPotentials
import LargeTrees.Round.Objective

/-!
# Rounding with polynomially many large objectives

Lemma `roundboth` (`dense.tex`) for deterministic availability. A fractional matching of bounded rank
and small constant pair weight rounds to a matching that keeps every objective total within `εN`,
for any family of nonnegative objectives `≤ B` of total `≤ KN` with `B (log #J + 1) ≤ γN`.
-/

noncomputable section

namespace LargeTrees.Round
open Finset Real RandomTree.Rounding
open scoped Classical

variable {V E J : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J]
  {s : E → Finset V} {w c : E → ℝ} {g : V → ℝ} {k q B Y T t δ σ θ l : ℝ} {M : Finset E}

/-- Time weight of the vertex energy. -/
def phi (k T δ t : ℝ) : ℝ := exp (k*T)/δ * exp ((exp (k*T)*(3*k+1)+1)*(T-t))

theorem phi_deriv (k T δ t : ℝ) :
    HasDerivAt (phi k T δ) (-(exp (k*T)*(3*k+1)+1) * phi k T δ t) t := by
  unfold phi
  convert ((((hasDerivAt_id' t).const_sub T).const_mul
    (exp (k*T)*(3*k+1)+1)).exp.const_mul (exp (k*T)/δ)) using 1
  ring

theorem phi_ge (hk : 0 ≤ k) (hδ : 0 < δ) (ht : t ≤ T) : exp (k*T)/δ ≤ phi k T δ t :=
  le_mul_of_one_le_right (div_nonneg (exp_pos _).le hδ.le)
    (one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 ht)))

theorem phi_nn (k T t : ℝ) (hδ : 0 < δ) : 0 ≤ phi k T δ t := by unfold phi; positivity

theorem phi_le (hk : 0 ≤ k) (hδ : 0 < δ) (ht : 0 ≤ t) : phi k T δ t ≤ phi k T δ 0 := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (div_nonneg (exp_pos _).le hδ.le)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Jump constant. -/
def jmp (k T δ : ℝ) : ℝ := 1 + exp (k*T) + phi k T δ 0 * (2*exp (k*T)*(1+2*k*exp (k*T)))

theorem jmp_pos (hk : 0 ≤ k) (hδ : 0 < δ) : 0 < jmp k T δ := by
  have := phi_nn k T 0 hδ
  unfold jmp
  positivity

/-- Growth rate of the potentials. -/
def rate (k q T δ θ : ℝ) : ℝ :=
  exp (k*T)*δ*(2*k) + q*(exp (k*T)*(k*(k*exp (k*T))) + phi k T δ 0*(3*exp (k*T)^3*k^2*(2*k))) +
    θ*(jmp k T δ^2*(1+2*k)^2*exp (k*T))

/-- The potential of one signed objective. -/
def pot (s : E → Finset V) (w c : E → ℝ) (g : V → ℝ) (k T δ σ : ℝ) : Value E :=
  fun M t => σ * goal s w T c M t + phi k T δ t * energy s w g M t

variable [DecidableEq E]

theorem Inst.pot_drift (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (hM : Matching s M)
    (hδ : 0 < δ) (hσ : |σ| = 1) :
    Drift (weight s w M t) M t (pot s w c g k T δ σ)
      ((exp (k*T)*δ*(2*k) + q*(exp (k*T)*(k*(k*exp (k*T))) +
        phi k T δ 0*(3*exp (k*T)^3*k^2*(2*k))))*Y) := by
  refine ((h.goal_drift ht hδ hσ).add
    (drift_mul (h.energy_drift ht hM) (phi_deriv k T δ t) (phi_nn k T t hδ))).mono ?_
  have hG := h.energy_nn M t
  have h1 := mul_le_mul_of_nonneg_right (phi_ge h.knn hδ ht.2) hG
  have hk := h.knn
  have hq := h.q_nn
  have h2 : phi k T δ t * (3*exp (k*T)^3*k^2*q*∑ v, g v) ≤
      phi k T δ 0 * (3*exp (k*T)^3*k^2*q*(2*k*Y)) :=
    mul_le_mul (phi_le hk hδ ht.1) (mul_le_mul_of_nonneg_left h.gtot (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun v _ => h.gnn v)) (phi_nn k T 0 hδ)
  linarith only [h1, h2]

theorem Inst.pot_jump (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (hM : Matching s M)
    (hδ : 0 < δ) (hσ : |σ| = 1) {f : E} (hf : weight s w M t f ≠ 0) :
    |pot s w c g k T δ σ (insert f M) t - pot s w c g k T δ σ M t| ≤
      jmp k T δ * (c f + ∑ u ∈ s f, g u) := by
  have h1 := h.goal_jump (T:=T) ht hf
  have h2 := h.energy_jump ht hM hf
  have hS : 0 ≤ ∑ u ∈ s f, g u := sum_nonneg fun u _ => h.gnn u
  have hk := h.knn
  have h3 := mul_le_mul (phi_le (T:=T) hk hδ ht.1) h2 (abs_nonneg _) (phi_nn k T 0 hδ)
  have h4 : pot s w c g k T δ σ (insert f M) t - pot s w c g k T δ σ M t =
      σ * (goal s w T c (insert f M) t - goal s w T c M t) +
        phi k T δ t * (energy s w g (insert f M) t - energy s w g M t) := by unfold pot; ring
  rw [h4]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg (phi_nn k T t hδ)]
  have h5 : 0 ≤ phi k T δ 0 * (2*exp (k*T)*(1+2*k*exp (k*T))) :=
    mul_nonneg (phi_nn k T 0 hδ) (by positivity)
  have h6 := mul_nonneg (add_nonneg (exp_pos (k*T)).le h5) (h.cnn f)
  unfold jmp
  linarith only [h1, h3, h6, hS]

omit [DecidableEq E] in
theorem Inst.size_le (h : Inst s w c g k q B Y) (f : E) :
    c f + ∑ u ∈ s f, g u ≤ (1+2*k)*B := by
  have h1 := sum_le_card_nsmul (s f) g (2*B) fun u _ => h.gB u
  rw [nsmul_eq_mul] at h1
  have hB := (h.cnn f).trans (h.cB f)
  linarith only [h1, h.cB f, mul_le_mul_of_nonneg_right (h.rank f) (mul_nonneg zero_le_two hB)]

theorem Inst.pot_sq (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (hM : Matching s M)
    (hδ : 0 < δ) (hσ : |σ| = 1) (hB : 0 ≤ B) :
    ∑ f, weight s w M t f *
        (pot s w c g k T δ σ (insert f M) t - pot s w c g k T δ σ M t)^2 ≤
      jmp k T δ^2*((1+2*k)*B)*(exp (k*T)*((1+2*k)*Y)) := by
  have hb := h.bounds ht M
  have hD := (jmp_pos (T:=T) h.knn hδ).le
  have hk := h.knn
  have hz (f : E) : 0 ≤ c f + ∑ u ∈ s f, g u :=
    add_nonneg (h.cnn f) (sum_nonneg fun u _ => h.gnn u)
  have key (f : E) (_ : f ∈ univ) : weight s w M t f *
      (pot s w c g k T δ σ (insert f M) t - pot s w c g k T δ σ M t)^2 ≤
      jmp k T δ^2*((1+2*k)*B)*exp (k*T)*(w f*(c f + ∑ u ∈ s f, g u)) := by
    by_cases hf : weight s w M t f = 0
    · rw [hf, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (h.nn f) (hz f))
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h.pot_jump ht hM hδ hσ hf) 2
    rw [sq_abs, mul_pow] at h1
    have h2 : (c f + ∑ u ∈ s f, g u)^2 ≤ (1+2*k)*B*(c f + ∑ u ∈ s f, g u) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (h.size_le f) (hz f)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have h4 := mul_le_mul (weight_le (h.rank f) hk (h.nn f) ht M) h3 (sq_nonneg _)
      (mul_nonneg (exp_pos _).le (h.nn f))
    linarith only [h4]
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  have h5 : ∑ f, w f*(c f + ∑ u ∈ s f, g u) = (∑ f, w f*c f) + ∑ u, g u := by
    simp only [mul_add, sum_add_distrib]
    congr 1
    simp only [← sum_inc s, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    calc ∑ f, w f*(g u*inc s u f) = g u*load s w u := by
          rw [load, mul_sum]; exact sum_congr rfl fun f _ => by ring
      _ = g u := by rw [h.sat, mul_one]
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h.tot h.gtot)
    (by positivity : 0 ≤ jmp k T δ^2*((1+2*k)*B)*exp (k*T))
  linarith only [h6]

omit [DecidableEq E] in
theorem Inst.pot_start (h : Inst s w c g k q B Y) : pot s w c g k T δ σ ∅ 0 = 0 := by
  have hv (v : V) : dev s w v ∅ 0 = 0 := by
    simp only [dev, discrepancy, sum_empty, zero_add, start_weight, one_mul]
    exact sub_eq_zero.mpr (h.sat v)
  have ho : goal s w T c ∅ 0 = 0 := by
    simp only [goal, discrepancy, sum_empty, zero_add, start_weight, mul_sum, mul_assoc, sub_self]
  simp [pot, energy, hv, ho]

set_option maxHeartbeats 1000000 in
/-- Simultaneous rounding of a saturated fractional matching. -/
theorem saturated_many {C : J → E → ℝ} {g : J → V → ℝ}
    (h : ∀ j, Inst s w (C j) (g j) k q B Y) (hk : 1 ≤ k) (hq : 0 ≤ q) (hnn : ∀ e, 0 ≤ w e)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hθ : 0 < θ) (hB : 0 < B) (hY : 0 < Y)
    (hs : θ*(jmp k T δ*(1+2*k)) ≤ 1) :
    ∃ M : Finset E, Matching s M ∧ ∀ j,
      |(∑ e ∈ M, C j e) - target T 0 * ∑ e, w e*C j e| ≤
        rate k q T δ θ*Y*T + B/θ*(T + log (2*Fintype.card J + 1)) := by
  have hk0 : 0 < k := one_pos.trans_le hk
  have hD := jmp_pos (T:=T) hk0.le hδ
  have hφ := phi_nn k T 0 hδ
  have hrate : 0 < rate k q T δ θ := by unfold rate; positivity
  let S := univ.filter (Matching s)
  have hS (R : Finset E) : R ∈ S ↔ Matching s R := by simp [S]
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have hsg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]
  let F : Value E := fun M t => ∑ i : J × Bool,
    exp (θ/B * pot s w (C i.1) (g i.1) k T δ (sg i.2) M t)
  have hl : 0 < θ/B := div_pos hθ hB
  obtain ⟨M, hM, hu⟩ := minimum_principle' (F:=F) S ((hS _).2 (by simp [Matching]))
    (weight s w) hT (L:=θ/B*(rate k q T δ θ*Y)) (C:=1) (by positivity) one_pos
    (fun M _ t _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun R hR u _ e => by
      by_cases he : weight s w R u e = 0
      · exact Or.inl he
      · exact Or.inr ⟨lt_of_le_of_ne (weight_nonneg s hnn R u e) (Ne.symm he),
          (hS _).2 (active_insert ((hS _).1 hR) (active_of_ne he))⟩)
    (fun R hR u hu => by
      have hR' := (hS _).1 hR
      refine (drift_sum fun i : J × Bool => drift_exp
        (c:=θ*(jmp k T δ^2*(1+2*k)^2*exp (k*T))*Y) (weight_nonneg s hnn R u)
        ((h i.1).pot_drift hu hR' hδ (hsg i.2)) hl.le (fun e he => ?_) ?_).mono ?_
      · have h1 := ((h i.1).pot_jump hu hR' hδ (hsg i.2) he).trans
          (mul_le_mul_of_nonneg_left ((h i.1).size_le e) hD.le)
        rw [abs_mul, abs_of_pos hl]
        refine (mul_le_mul_of_nonneg_left h1 hl.le).trans (le_trans (le_of_eq ?_) hs)
        field_simp
        ring
      · refine (mul_le_mul_of_nonneg_left
          ((h i.1).pot_sq hu hR' hδ (hsg i.2) hB.le) hl.le).trans (le_of_eq ?_)
        field_simp
        ring
      · rw [← mul_sum]
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right zero_le_one)
        show _ = θ/B*(rate k q T δ θ*Y) * F R u
        unfold rate
        ring)
  refine ⟨M, (hS _).1 hM, fun j => ?_⟩
  have h0 : F ∅ 0 = 2*Fintype.card J := by
    simp only [F, (h _).pot_start, mul_zero, exp_zero, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [h0] at hu
  have hlog : (0:ℝ) < 2*Fintype.card J + 1 := by positivity
  have h1 (b : Bool) : sg b * ((∑ e ∈ M, C j e) - target T 0 * ∑ e, w e*C j e) ≤
      rate k q T δ θ*Y*T + B/θ*(T + log (2*Fintype.card J + 1)) := by
    have h2 : exp (θ/B * pot s w (C j) (g j) k T δ (sg b) M T) ≤ F M T := by
      have hG (G : J × Bool → ℝ) (hG : ∀ i, 0 ≤ G i) (i : J × Bool) : G i ≤ ∑ i, G i :=
        single_le_sum (fun i _ => hG i) (mem_univ i)
      exact hG (fun i => exp (θ/B * pot s w (C i.1) (g i.1) k T δ (sg i.2) M T))
        (fun i => (exp_pos _).le) (j, b)
    have h3 := h2.trans hu
    rw [← exp_log hlog, ← exp_add, exp_le_exp] at h3
    have h4 : sg b * ((∑ e ∈ M, C j e) - target T 0 * ∑ e, w e*C j e) ≤
        pot s w (C j) (g j) k T δ (sg b) M T := by
      have h5 : goal s w T (C j) M T = (∑ e ∈ M, C j e) - target T 0 * ∑ e, w e*C j e := by
        simp [goal, discrepancy, show target T T = 0 by simp [target]]
      rw [pot, h5]
      exact le_add_of_nonneg_right (mul_nonneg (phi_nn k T T hδ) ((h j).energy_nn M T))
    have h6 := mul_le_mul_of_nonneg_left (h3.trans' (mul_le_mul_of_nonneg_left h4 hl.le))
      (div_pos hB hθ).le
    have h7 : B/θ*(θ/B) = 1 := by field_simp
    calc _ = B/θ*(θ/B)*(sg b * ((∑ e ∈ M, C j e) - target T 0 * ∑ e, w e*C j e)) := by
          rw [h7, one_mul]
      _ ≤ B/θ*((θ/B*(rate k q T δ θ*Y)+1)*T + log (2*Fintype.card J + 1)) := by
          rw [mul_assoc]; exact h6
      _ = B/θ*(θ/B)*(rate k q T δ θ*Y*T) + B/θ*(T + log (2*Fintype.card J + 1)) := by ring
      _ = _ := by rw [h7, one_mul]
  have ht := h1 true
  have hf := h1 false
  simp only [sg, if_true, Bool.false_eq_true, if_false] at ht hf
  rw [abs_le]
  constructor <;> linarith only [ht, hf]

omit [DecidableEq E] in
theorem link_row (hw : ∀ e, 0 ≤ w e) (hr : ∀ e, ((s e).card : ℝ) ≤ k) (u : V) :
    ∑ v, link s w u v ≤ k * load s w u := by
  unfold link load
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h1 : ∑ v, w e*inc s u e*inc s v e = w e*inc s u e*(s e).card := by
    rw [sum_inc s e (fun _ => w e*inc s u e), sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, mul_comm k]
  exact mul_le_mul_of_nonneg_left (hr e) (mul_nonneg (hw e) (inc_nn _ _ _))

/-- **Lemma `roundboth`, deterministic availability.** -/
theorem round_many {k K ε : ℝ} (hk : 1 ≤ k) (hK : 0 < K) (hε : 0 < ε) :
    ∃ q γ : ℝ, 0 < q ∧ 0 < γ ∧ ∀ (V E J : Type) [DecidableEq V] [Fintype V] [Fintype E]
      [Fintype J] (s : E → Finset V) (w : E → ℝ) (C : J → E → ℝ) (N B : ℝ),
      0 < N → 0 < B → (∀ e, (s e).Nonempty) → (∀ e, ((s e).card : ℝ) ≤ k) → (∀ e, 0 ≤ w e) →
      (∀ v, load s w v ≤ 1) → (∀ u v, u ≠ v → link s w u v ≤ q) →
      (∀ j e, C j e ∈ Set.Icc 0 B) → (∀ j, ∑ e, w e*C j e ≤ K*N) →
      B*(log (2*Fintype.card J + 1) + 1) ≤ γ*N →
      ∃ M : Finset E, Matching s M ∧ ∀ j, |(∑ e ∈ M, C j e) - ∑ e, w e*C j e| ≤ ε*N := by
  have hk0 : 0 < k := one_pos.trans_le hk
  obtain ⟨T, hTd⟩ : ∃ T, T = 4*K/ε := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTd]; positivity
  have hTe : exp (-T)*K ≤ ε/4 := by
    have h1 : exp (-T)*T ≤ 1 := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
      linarith only [add_one_le_exp T]
    have h2 : K = T*(ε/4) := by rw [hTd]; field_simp
    calc exp (-T)*K = exp (-T)*T*(ε/4) := by rw [mul_assoc, ← h2]
      _ ≤ 1*(ε/4) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _
  obtain ⟨δ, hδ, h1⟩ := exists_pos_mul_lt (show 0 < ε/16 by positivity) (exp (k*T)*(2*k)*(K*T))
  have hφ := phi_nn k T 0 hδ
  have hD := jmp_pos (T:=T) hk0.le hδ
  obtain ⟨q, hq, h2⟩ := exists_pos_mul_lt (show 0 < ε/16 by positivity)
    ((exp (k*T)*(k*(k*exp (k*T))) + phi k T δ 0*(3*exp (k*T)^3*k^2*(2*k)))*(K*T))
  obtain ⟨θ₁, hθ₁, h3⟩ := exists_pos_mul_lt (show 0 < ε/16 by positivity)
    (jmp k T δ^2*(1+2*k)^2*exp (k*T)*(K*T))
  obtain ⟨θ₂, hθ₂, h4⟩ := exists_pos_mul_lt one_pos (jmp k T δ*(1+2*k))
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ, 0 < θ ∧ θ ≤ θ₁ ∧ θ ≤ θ₂ :=
    ⟨min θ₁ θ₂, lt_min hθ₁ hθ₂, min_le_left _ _, min_le_right _ _⟩
  have h5 : rate k q T δ θ*K*T ≤ ε/4 := by
    have h6 := mul_le_mul_of_nonneg_left hθ1
      (by positivity : 0 ≤ jmp k T δ^2*(1+2*k)^2*exp (k*T)*(K*T))
    unfold rate
    linarith only [h1, h2, h3, h6, hε]
  have h7 : θ*(jmp k T δ*(1+2*k)) ≤ 1 := by
    have h8 := mul_le_mul_of_nonneg_left hθ2 (by positivity : 0 ≤ jmp k T δ*(1+2*k))
    linarith only [h4, h8]
  refine ⟨q, θ*(ε/4)/(T+1), hq, by positivity, ?_⟩
  intro V E J _ _ _ _ s w C N B hN hB hne hr hw hload hpair hC htot hsmall
  let c : J → E ⊕ V → ℝ := fun j => Sum.elim (C j) fun _ => 0
  have hcn (j : J) (e : E ⊕ V) : c j e ∈ Set.Icc 0 B := by
    cases e with
    | inl e => exact hC j e
    | inr v => exact ⟨le_rfl, hB.le⟩
  have hx (e : E ⊕ V) : 0 ≤ padded s w e := by
    cases e with
    | inl e => exact hw e
    | inr v => exact sub_nonneg.2 (hload v)
  have hrk (e : E ⊕ V) : ((augmented s e).card : ℝ) ≤ k := by
    cases e with
    | inl e => exact hr e
    | inr v => simpa [augmented] using hk
  have hsat := augmented_load s w
  have hct (j : J) : ∑ e, padded s w e*c j e = ∑ e, w e*C j e := by
    rw [Fintype.sum_sum_type]
    simp [padded, c]
  have hwc (j : J) (e : E ⊕ V) : 0 ≤ padded s w e*c j e := mul_nonneg (hx e) (hcn j e).1
  have hg (j : J) := exists_super (W:=link (augmented s) (padded s w))
    (link_nn _ hx) (link_symm _ _) hk0
    (fun u => (link_row hx hrk u).trans_eq (by rw [hsat, mul_one]))
    (h:=load (augmented s) fun e => padded s w e*c j e) (load_nn _ (hwc j)) (H:=B)
    (fun v => (load_dom (augmented s) (w:=padded s w) (a:=B) (fun e => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hcn j e).2 (hx e)) v).trans_eq
        (by rw [hsat, mul_one]))
  choose g hg1 hg2 hg3 hg4 using hg
  have hinst (j : J) : Inst (augmented s) (padded s w) (c j) (g j) k q B (K*N) := by
    refine ⟨hk, hq.le, fun e => ?_, hrk, hx, hsat, fun u v huv => ?_, fun e => (hcn j e).1,
      fun e => (hcn j e).2, hg2 j, hg1 j, hg3 j, (hct j).trans_le (htot j), ?_⟩
    · cases e with
      | inl e => exact hne e
      | inr v => exact singleton_nonempty v
    · rw [augmented_pair s w huv]; exact hpair u v huv
    · have h8 : ∑ v, load (augmented s) (fun e => padded s w e*c j e) v ≤ k*(K*N) := by
        unfold load
        rw [sum_comm]
        refine le_trans (sum_le_sum (g:=fun e => k*(padded s w e*c j e)) fun e _ => ?_) ?_
        · rw [sum_inc (augmented s) e (fun _ => padded s w e*c j e), sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hrk e) (hwc j e)
        · rw [← mul_sum, hct]
          exact mul_le_mul_of_nonneg_left (htot j) hk0.le
      linarith only [hg4 j, h8]
  obtain ⟨M, hM, hu⟩ := saturated_many hinst hk hq.le hx hT.le hδ hθ hB (mul_pos hK hN) h7
  refine ⟨realEdges M, real_matching hM, fun j => ?_⟩
  have h9 := hu j
  rw [hct, show (∑ e ∈ M, c j e) = ∑ e ∈ realEdges M, C j e from real_score M (C j)] at h9
  have hlog : 0 ≤ log (2*Fintype.card J + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg (Fintype.card J) : (0:ℝ) ≤ _)])
  have h10 : B/θ*(T + log (2*Fintype.card J + 1)) ≤ ε/4*N := by
    have h11 : B*(T + log (2*Fintype.card J + 1)) ≤ (T+1)*(θ*(ε/4)/(T+1)*N) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsmall (by positivity))
      nlinarith only [mul_nonneg hB.le (mul_nonneg hT.le hlog), hB]
    have h12 : (T+1)*(θ*(ε/4)/(T+1)*N) = θ*(ε/4*N) := by field_simp; ring
    rw [h12] at h11
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ]
    linarith only [h11]
  have h13 : rate k q T δ θ*(K*N)*T ≤ ε/4*N := by
    linarith only [mul_le_mul_of_nonneg_right h5 hN.le]
  have h14 : |target T 0*(∑ e, w e*C j e) - ∑ e, w e*C j e| ≤ ε/4*N := by
    have h15 : 0 ≤ ∑ e, w e*C j e := sum_nonneg fun e _ => mul_nonneg (hw e) (hC j e).1
    have h16 : target T 0*(∑ e, w e*C j e) - ∑ e, w e*C j e = -(exp (-T)*∑ e, w e*C j e) := by
      unfold target; rw [zero_sub]; ring
    rw [h16, abs_neg, abs_of_nonneg (mul_nonneg (exp_pos _).le h15)]
    have h17 := mul_le_mul_of_nonneg_left (htot j) (exp_pos (-T)).le
    linarith only [h17, mul_le_mul_of_nonneg_right hTe hN.le]
  refine (abs_sub_le _ _ _).trans ((add_le_add h9 h14).trans ?_)
  have := mul_pos hε hN
  linarith only [h10, h13, this]

end LargeTrees.Round
