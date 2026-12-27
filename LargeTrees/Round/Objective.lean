import Graceful.Objectives

/-!
# One objective: drifts and jumps

For a saturated fractional matching `w` and one objective `c`, with weights `g` dominating the score
load at each vertex, `energy = ∑ g v · dev v ²` controls the drift of the discrepancy of `c`.
-/

noncomputable section

namespace LargeTrees.Round
open Finset Real RandomTree.Rounding
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {s : E → Finset V} {w c : E → ℝ} {g : V → ℝ} {k q B Y T t δ σ : ℝ} {M : Finset E}

/-- A saturated fractional matching with one nonnegative objective `c ≤ B` of total `≤ Y`, and
vertex weights `g` dominating the score loads. -/
structure Inst (s : E → Finset V) (w c : E → ℝ) (g : V → ℝ) (k q B Y : ℝ) : Prop where
  one_le : 1 ≤ k
  q_nn : 0 ≤ q
  nonempty : ∀ e, (s e).Nonempty
  rank : ∀ e, ((s e).card : ℝ) ≤ k
  nn : ∀ e, 0 ≤ w e
  sat : ∀ v, load s w v = 1
  pair : ∀ u v, u ≠ v → link s w u v ≤ q
  cnn : ∀ e, 0 ≤ c e
  cB : ∀ e, c e ≤ B
  super : ∀ u, ∑ v, link s w u v * g v ≤ 2 * k * g u
  hg : ∀ u, load s (fun e => w e * c e) u ≤ g u
  gB : ∀ u, g u ≤ 2 * B
  tot : ∑ e, w e * c e ≤ Y
  gtot : ∑ u, g u ≤ 2 * k * Y

theorem Inst.knn (h : Inst s w c g k q B Y) : 0 ≤ k := zero_le_one.trans h.one_le

theorem Inst.gnn (h : Inst s w c g k q B Y) (v : V) : 0 ≤ g v :=
  (load_nn s (fun e => mul_nonneg (h.nn e) (h.cnn e)) v).trans (h.hg v)

omit [Fintype V] in
theorem link_symm (s : E → Finset V) (w : E → ℝ) (u v : V) : link s w u v = link s w v u := by
  unfold link load
  exact sum_congr rfl fun e _ => by ring

omit [Fintype V] in
theorem link_nn (s : E → Finset V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (u v : V) : 0 ≤ link s w u v :=
  load_nn s (fun e => mul_nonneg (hw e) (inc_nn s u e)) v

theorem Inst.bounds (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (M : Finset E) :
    Bounds s (weight s w M t) (Fintype.card V + 1) k (exp (k*T)) (exp (k*T)*q) := by
  have hN : (0:ℝ) < Fintype.card V + 1 := by positivity
  have hq : q * (Fintype.card V + 1) / (Fintype.card V + 1) = q := mul_div_cancel_right₀ _ hN.ne'
  have h0 : Bounds s w (Fintype.card V + 1) k 1 (q * (Fintype.card V + 1) / (Fintype.card V + 1)) :=
    ⟨by linarith [(Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)], h.knn, zero_le_one,
      by rw [hq]; exact h.q_nn, h.rank, h.nonempty, h.nn, fun v => (h.sat v).le,
      by rw [hq]; exact h.pair,
      mass_le (by linarith) h.nonempty h.nn (fun v => (h.sat v).le) zero_le_one⟩
  have h1 := h0.at_time (mul_nonneg h.q_nn hN.le) ht M
  rwa [mul_div_assoc, hq] at h1

theorem Inst.link_weight (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (M : Finset E)
    (u v : V) : link s (weight s w M t) u v ≤ exp (k*T) * link s w u v := by
  refine load_dom s (fun e => ?_) v
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_le (h.rank e) h.knn (h.nn e) ht M) (inc_nn _ _ _)

/-- The supersolution inequality at time `t`. -/
theorem Inst.super_at (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (M : Finset E) (u : V) :
    ∑ v, g v * link s (weight s w M t) v u ≤ 2 * k * exp (k*T) * g u := by
  calc _ ≤ ∑ v, exp (k*T) * (link s w u v * g v) := sum_le_sum fun v _ => by
        rw [link_symm s w u v]
        nlinarith only [mul_le_mul_of_nonneg_left (h.link_weight ht M v u) (h.gnn v)]
    _ = exp (k*T) * ∑ v, link s w u v * g v := (mul_sum _ _ _).symm
    _ ≤ exp (k*T) * (2 * k * g u) := mul_le_mul_of_nonneg_left (h.super u) (exp_pos _).le
    _ = _ := by ring

theorem Inst.abs_dev (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (hM : Matching s M)
    (v : V) : |dev s w v M t| ≤ exp (k*T) := by
  have hb := h.bounds ht M
  have h1 : 1 ≤ exp (k*T) := one_le_exp (mul_nonneg h.knn (ht.1.trans ht.2))
  have hl := hb.cap v
  have hl0 := load_nn s hb.nn v
  have hd : dev s w v M t = (∑ e ∈ M, inc s v e) + load s (weight s w M t) v - 1 := by
    simp only [dev, discrepancy, one_mul, load]
  by_cases hv : ∃ f ∈ M, v ∈ s f
  · obtain ⟨f, hf, hvf⟩ := hv
    have h0 : ∀ e ∈ M, e ≠ f → inc s v e = 0 := fun e he hne =>
      if_neg fun hve => disjoint_left.1 (hM e he f hf hne) hve hvf
    have h2 : ∑ e ∈ M, inc s v e = 1 :=
      (sum_eq_single f h0 fun hn => absurd hf hn).trans (if_pos hvf)
    have h3 : load s (weight s w M t) v = 0 := sum_eq_zero fun e _ => by
      by_cases hve : v ∈ s e
      · have : weight s w M t e = 0 := Classical.byContradiction fun hne =>
          disjoint_left.1 (active_of_ne hne f hf) hve hvf
        rw [this, zero_mul]
      · rw [inc, if_neg hve, mul_zero]
    rw [hd, h2, h3]
    simpa using (exp_pos (k*T)).le
  · have h2 : ∑ e ∈ M, inc s v e = 0 :=
      sum_eq_zero fun e he => if_neg fun hve => hv ⟨e, he, hve⟩
    rw [hd, h2, abs_le]
    constructor <;> linarith

theorem Inst.abs_residual (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (e : E)
    (he : weight s w M t e ≠ 0) :
    |residual s (weight s w M t) e| ≤
      ∑ u ∈ s e, |dev s w u M t| + k*(k*(exp (k*T)*q)) := by
  have h1 : 0 ≤ (∑ v ∈ s e, dev s w v M t) - residual s (weight s w M t) e ∧
      (∑ v ∈ s e, dev s w v M t) - residual s (weight s w M t) e ≤ k*(k*(exp (k*T)*q)) :=
    (h.bounds ht M).skew (tracks_dev s w M t) e he
  have h4 := abs_le.1 (abs_sum_le_sum_abs (fun u => dev s w u M t) (s e))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

/-- Weighted vertex energy. -/
def energy (s : E → Finset V) (w : E → ℝ) (g : V → ℝ) : Value E :=
  fun M t => ∑ v, g v * (dev s w v M t)^2

theorem Inst.energy_nn (h : Inst s w c g k q B Y) (M : Finset E) (t : ℝ) : 0 ≤ energy s w g M t :=
  sum_nonneg fun v _ => mul_nonneg (h.gnn v) (sq_nonneg _)

theorem Inst.linear (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T) (hM : Matching s M)
    (v : V) : linearPart s (weight s w M t) (inc s v) 1 (dev s w v M t) ≤
      exp (k*T)*k*(dev s w v M t)^2 +
        ∑ u, link s (weight s w M t) v u * (dev s w u M t)^2 +
        2*exp (k*T)^2*(k*(k*(exp (k*T)*q))) := by
  have hb := h.bounds ht M
  have hres := fun e he => h.abs_residual (M:=M) ht e he
  have hdv := h.abs_dev ht hM v
  generalize hx : weight s w M t = x at *
  generalize hLd : exp (k*T) = L at *
  generalize hRd : k*(k*(L*q)) = R at *
  have hL : 0 ≤ L := hb.cap_nn
  have hR : 0 ≤ R := by
    rw [← hRd]; exact mul_nonneg h.knn (mul_nonneg h.knn hb.pair_nn)
  have key (e : E) (_ : e ∈ univ) : 2*dev s w v M t*(x e*(-1*inc s v e*residual s x e)) ≤
      x e*inc s v e*(k*(dev s w v M t)^2) +
        ∑ u, x e*inc s v e*inc s u e*(dev s w u M t)^2 + x e*inc s v e*(2*L*R) := by
    by_cases he : x e = 0
    · simp [he]
    by_cases hv : v ∈ s e
    · have hi : inc s v e = 1 := if_pos hv
      have hr := hres e he
      have h1 : ∑ u, x e*inc s v e*inc s u e*(dev s w u M t)^2 =
          x e * ∑ u ∈ s e, (dev s w u M t)^2 := by
        rw [← sum_inc s e, mul_sum]
        exact sum_congr rfl fun u _ => by rw [hi]; ring
      have h2 : 2*|dev s w v M t| * ∑ u ∈ s e, |dev s w u M t| ≤
          k*(dev s w v M t)^2 + ∑ u ∈ s e, (dev s w u M t)^2 := by
        have h3 : 2*|dev s w v M t| * ∑ u ∈ s e, |dev s w u M t| ≤
            ∑ u ∈ s e, ((dev s w v M t)^2 + (dev s w u M t)^2) := by
          rw [mul_sum]
          refine sum_le_sum fun u _ => ?_
          rw [← sq_abs (dev s w v M t), ← sq_abs (dev s w u M t)]
          nlinarith only [sq_nonneg (|dev s w v M t| - |dev s w u M t|)]
        rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h3
        linarith only [h3, mul_le_mul_of_nonneg_right (h.rank e) (sq_nonneg (dev s w v M t))]
      have h4 : -(2*dev s w v M t*residual s x e) ≤
          2*|dev s w v M t| * |residual s x e| := by
        have := neg_abs_le (2*dev s w v M t*residual s x e)
        rw [abs_mul, abs_mul, abs_two] at this
        linarith only [this]
      have h5 := mul_le_mul_of_nonneg_left hr (mul_nonneg zero_le_two (abs_nonneg (dev s w v M t)))
      have h6 := mul_le_mul_of_nonneg_right hdv hR
      rw [h1, hi]
      have h7 := mul_le_mul_of_nonneg_left
        (show -(2*dev s w v M t*residual s x e) ≤ k*(dev s w v M t)^2 +
          ∑ u ∈ s e, (dev s w u M t)^2 + 2*L*R by linarith only [h2, h4, h5, h6]) (hb.nn e)
      linarith only [h7]
    · simp [inc, hv]
  rw [linearPart, mul_sum]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_comm]
  have h8 : ∑ e, x e*inc s v e ≤ L := hb.cap v
  have h9 : ∑ u, ∑ e, x e*inc s v e*inc s u e*(dev s w u M t)^2 =
      ∑ u, link s x v u * (dev s w u M t)^2 :=
    sum_congr rfl fun u _ => (sum_mul _ _ _).symm
  rw [h9]
  have h10 := mul_le_mul_of_nonneg_right h8 (mul_nonneg h.knn (sq_nonneg (dev s w v M t)))
  have h11 := mul_le_mul_of_nonneg_right h8 (mul_nonneg (mul_nonneg zero_le_two hL) hR)
  linarith only [h10, h11]

variable [DecidableEq E]

theorem Inst.energy_drift (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T)
    (hM : Matching s M) :
    Drift (weight s w M t) M t (energy s w g)
      (exp (k*T)*(3*k+1) * energy s w g M t + 3*exp (k*T)^3*k^2*q*∑ v, g v) := by
  have hb := h.bounds ht M
  have hu (v : V) : Drift (weight s w M t) M t (fun R u => dev s w v R u ^ 2)
      (linearPart s (weight s w M t) (inc s v) 1 (dev s w v M t) +
        variancePart s (weight s w M t) (inc s v) 1) :=
    discrepancy_drift h.nonempty w (inc s v) M 1 (a:=fun _ => 1)
      (show HasDerivAt (fun _ : ℝ => (1:ℝ)) (1-1) t by rw [sub_self]; exact hasDerivAt_const _ _)
  refine (drift_sum fun v => (hu v).scale (h.gnn v)).mono ?_
  have h1 (v : V) (_ : v ∈ univ) : g v * (linearPart s (weight s w M t) (inc s v) 1 (dev s w v M t) +
      variancePart s (weight s w M t) (inc s v) 1) ≤
      exp (k*T)*(k+1)*(g v*(dev s w v M t)^2) +
        ∑ u, g v*link s (weight s w M t) v u*(dev s w u M t)^2 +
        3*exp (k*T)^3*k^2*q*g v := by
    have h2 := h.linear ht hM v
    have h3 : variancePart s (weight s w M t) (inc s v) 1 ≤ exp (k*T)*(dev s w v M t)^2 +
        k*(exp (k*T)*q)*(exp (k*T)*(k*exp (k*T))) := hb.local_sq (tracks_dev s w M t) v
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (h.gnn v)
    have h5 : ∑ u, g v*link s (weight s w M t) v u*(dev s w u M t)^2 =
        g v * ∑ u, link s (weight s w M t) v u*(dev s w u M t)^2 := by
      rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    rw [h5]
    linarith only [h4]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  have h6 : ∑ u, ∑ v, g v*link s (weight s w M t) v u*(dev s w u M t)^2 ≤
      2*k*exp (k*T) * energy s w g M t := by
    rw [energy, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right (h.super_at ht M u) (sq_nonneg (dev s w u M t))]
  have h7 : energy s w g M t = ∑ v, g v*(dev s w v M t)^2 := rfl
  rw [← h7]
  linarith only [h6]

/-- Drift of the signed discrepancy of `c`. -/
theorem Inst.goal_drift (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T)
    (hδ : 0 < δ) (hσ : |σ| = 1) :
    Drift (weight s w M t) M t (fun R u => σ * goal s w T c R u)
      (exp (k*T)*δ*(2*k*Y) + exp (k*T)/δ * energy s w g M t +
        exp (k*T)*(k*(k*(exp (k*T)*q)))*Y) := by
  have hb := h.bounds ht M
  have hres := fun e he => h.abs_residual (M:=M) ht e he
  have hwt (e : E) := weight_le (h.rank e) h.knn (h.nn e) ht M (t:=t)
  refine ⟨_, (discrepancy_deriv s w c M (target T 0 * ∑ e, w e * c e)
    (target_deriv T t)).const_mul σ, ?_⟩
  have hj : jump (weight s w M t) M t (fun R u => σ * goal s w T c R u) =
      σ * ∑ e, weight s w M t e * charge s (weight s w M t) c (target T t) e := by
    rw [jump, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : weight s w M t e = 0
    · simp [he]
    rw [← mul_sub, goal, discrepancy_after (h.nonempty e) he]
    ring
  rw [hj, ← mul_add, derivative_cancel]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, hσ, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hE : energy s w g M t = ∑ v, g v*(dev s w v M t)^2 := rfl
  rw [hE]
  have ha := target_range ht.2
  generalize weight s w M t = x at *
  generalize target T t = a at *
  generalize exp (k*T) = L at *
  generalize hRd : k*(k*(L*q)) = R at *
  have hL : 0 ≤ L := hb.cap_nn
  have hR : 0 ≤ R := by
    rw [← hRd]; exact mul_nonneg h.knn (mul_nonneg h.knn hb.pair_nn)
  have key (e : E) (_ : e ∈ univ) : |x e*(-a*c e*residual s x e)| ≤
      ∑ u, L*(w e*c e*inc s u e*|dev s w u M t|) + L*R*(w e*c e) := by
    have hwc := mul_nonneg (h.nn e) (h.cnn e)
    have h0 : ∑ u, L*(w e*c e*inc s u e*|dev s w u M t|) =
        L*(w e*c e)*∑ u ∈ s e, |dev s w u M t| := by
      rw [← sum_inc s e, mul_sum]
      exact sum_congr rfl fun u _ => by ring
    rw [h0]
    have hS : 0 ≤ ∑ u ∈ s e, |dev s w u M t| := sum_nonneg fun _ _ => abs_nonneg _
    by_cases he : x e = 0
    · rw [he, zero_mul, abs_zero]
      positivity
    have h1 := hres e he
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (hb.nn e), abs_of_nonneg ha.1,
      abs_of_nonneg (h.cnn e)]
    have h2 : a * c e * |residual s x e| ≤ c e * (∑ u ∈ s e, |dev s w u M t| + R) :=
      mul_le_mul (mul_le_of_le_one_left (h.cnn e) ha.2) h1 (abs_nonneg _) (h.cnn e)
    have h3 := mul_le_mul (hwt e) h2
      (mul_nonneg (mul_nonneg ha.1 (h.cnn e)) (abs_nonneg _)) (mul_nonneg hL (h.nn e))
    linarith only [h3]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  have h4 : ∑ u, ∑ e, L*(w e*c e*inc s u e*|dev s w u M t|) ≤
      L*δ*(∑ u, g u) + L/δ*∑ u, g u*(dev s w u M t)^2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have h5 : ∑ e, L*(w e*c e*inc s u e*|dev s w u M t|) =
        L*(load s (fun e => w e*c e) u*|dev s w u M t|) := by
      rw [← mul_sum, load, sum_mul]
    have h6 : |dev s w u M t| ≤ δ + (dev s w u M t)^2/δ := by
      rw [← sq_abs, ← sub_le_iff_le_add', le_div_iff₀ hδ]
      nlinarith only [sq_nonneg (|dev s w u M t| - δ), abs_nonneg (dev s w u M t), hδ]
    have h7 := mul_le_mul (h.hg u) h6 (abs_nonneg _) (h.gnn u)
    have h8 := mul_le_mul_of_nonneg_left h7 hL
    rw [h5]
    refine h8.trans (le_of_eq ?_)
    ring
  have h9 := mul_le_mul_of_nonneg_left h.gtot (mul_nonneg hL hδ.le)
  have h10 := mul_le_mul_of_nonneg_left h.tot (mul_nonneg hL hR)
  linarith only [h4, h9, h10]

theorem Inst.energy_jump (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T)
    (hM : Matching s M) {f : E} (hf : weight s w M t f ≠ 0) :
    |energy s w g (insert f M) t - energy s w g M t| ≤
      2*exp (k*T)*(1+2*k*exp (k*T)) * ∑ u ∈ s f, g u := by
  have hb := h.bounds ht M
  have hM' := active_insert hM (active_of_ne hf)
  have h1 (v : V) (_ : v ∈ univ) :
      |g v*(dev s w v (insert f M) t)^2 - g v*(dev s w v M t)^2| ≤
        2*exp (k*T)*(g v*inc s v f) +
          2*exp (k*T)*∑ u ∈ s f, g v*link s (weight s w M t) v u := by
    have h2 : dev s w v (insert f M) t - dev s w v M t =
        inc s v f - 1 * lost s (weight s w M t) v (s f) :=
      discrepancy_after (h.nonempty f) hf (inc s v) (fun _ => 1) 1
    have h3 : lost s (weight s w M t) v (s f) ≤ ∑ u ∈ s f, link s (weight s w M t) v u :=
      union_le s (fun e => mul_nonneg (hb.nn e) (inc_nn _ _ _)) (s f)
    have h4 := lost_nn s hb.nn v (s f)
    have h5 : |dev s w v (insert f M) t - dev s w v M t| ≤
        inc s v f + ∑ u ∈ s f, link s (weight s w M t) v u := by
      rw [h2, abs_le]
      constructor <;> linarith only [h3, h4, inc_nn s v f]
    have h6 : |dev s w v (insert f M) t + dev s w v M t| ≤ 2*exp (k*T) :=
      (abs_add _ _).trans (by linarith only [h.abs_dev ht hM' v, h.abs_dev ht hM v])
    have h7 := mul_le_mul h5 h6 (abs_nonneg _) ((abs_nonneg _).trans h5)
    rw [← abs_mul] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 (h.gnn v)
    rw [← abs_of_nonneg (h.gnn v), ← abs_mul, abs_of_nonneg (h.gnn v)] at h8
    refine (le_of_eq (congrArg abs (by ring))).trans (h8.trans (le_of_eq ?_))
    rw [← mul_sum]
    ring
  rw [energy, energy, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_inc, sum_comm]
  have h9 : ∑ u ∈ s f, ∑ v, g v*link s (weight s w M t) v u ≤
      2*k*exp (k*T) * ∑ u ∈ s f, g u := by
    rw [mul_sum]
    exact sum_le_sum fun u _ => h.super_at ht M u
  linarith only [mul_le_mul_of_nonneg_left h9 (mul_nonneg zero_le_two (exp_pos (k*T)).le)]

theorem Inst.goal_jump (h : Inst s w c g k q B Y) (ht : t ∈ Set.Icc (0:ℝ) T)
    {f : E} (hf : weight s w M t f ≠ 0) :
    |goal s w T c (insert f M) t - goal s w T c M t| ≤ c f + exp (k*T) * ∑ u ∈ s f, g u := by
  have hb := h.bounds ht M
  have h1 : goal s w T c (insert f M) t - goal s w T c M t =
      c f - target T t * removal s (weight s w M t) c f :=
    discrepancy_after (h.nonempty f) hf c (target T) _
  have h2 : 0 ≤ removal s (weight s w M t) c f :=
    amount_nn s (fun e => mul_nonneg (hb.nn e) (h.cnn e)) _
  have h3 : removal s (weight s w M t) c f ≤ exp (k*T) * ∑ u ∈ s f, g u := by
    refine (union_le s (fun e => mul_nonneg (hb.nn e) (h.cnn e)) (s f)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    refine (load_dom s (w:=fun e => w e*c e) (a:=exp (k*T)) (fun e => ?_) u).trans
      (mul_le_mul_of_nonneg_left (h.hg u) (exp_pos _).le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_le (h.rank e) h.knn (h.nn e) ht M) (h.cnn e)
  have ha := target_range ht.2
  have h4 := mul_nonneg ha.1 h2
  have h5 := mul_le_of_le_one_left h2 ha.2
  rw [h1, abs_le]
  constructor <;> linarith only [h.cnn f, h3, h4, h5, h2]

end LargeTrees.Round
