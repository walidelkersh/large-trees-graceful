import Graceful.Rounding
import Mathlib.Topology.Order.Lattice

/-!
# Tools for rounding with many large objectives

Generic parts of the deterministic proof of Lemma `roundboth` (`dense.tex`) for fixed availability.
The paper iterates a Poisson nibble and uses martingale tails. Here Dumas's minimum principle for
growing matchings is applied to exponential potentials instead, so no random process is needed.
-/

noncomputable section

namespace LargeTrees.Round
open Finset Real RandomTree.Rounding
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

omit [DecidableEq V] in
/-- A nonnegative vector `h` is dominated by a supersolution of a symmetric kernel of row sums `≤ k`,
of at most twice the maximum and twice the sum. -/
theorem exists_super {W : V → V → ℝ} (h0 : ∀ u v, 0 ≤ W u v) (hs : ∀ u v, W u v = W v u)
    {k : ℝ} (hk : 0 < k) (hr : ∀ u, ∑ v, W u v ≤ k) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v)
    {H : ℝ} (hH : ∀ v, h v ≤ H) :
    ∃ g : V → ℝ, (∀ v, h v ≤ g v) ∧ (∀ u, ∑ v, W u v * g v ≤ 2 * k * g u) ∧
      (∀ v, g v ≤ 2 * H) ∧ ∑ v, g v ≤ 2 * ∑ v, h v := by
  let a : ℕ → V → ℝ := fun i => Nat.rec h (fun _ b u => (2 * k)⁻¹ * ∑ v, W u v * b v) i
  have ha (i : ℕ) (u : V) : a (i + 1) u = (2 * k)⁻¹ * ∑ v, W u v * a i v := rfl
  have h2k : (0 : ℝ) < 2 * k := by positivity
  have hnn (i : ℕ) : ∀ v, 0 ≤ a i v := by
    induction i with
    | zero => exact hh
    | succ i ih =>
      exact fun u => mul_nonneg (inv_nonneg.2 h2k.le)
        (sum_nonneg fun v _ => mul_nonneg (h0 u v) (ih v))
  have hmax (i : ℕ) : ∀ v, a i v ≤ H * (1 / 2) ^ i := by
    induction i with
    | zero => simpa using hH
    | succ i ih =>
      intro u
      have hp : 0 ≤ H * (1 / 2 : ℝ) ^ i := (hnn i u).trans (ih u)
      rw [ha, inv_mul_le_iff₀ h2k]
      calc ∑ v, W u v * a i v ≤ ∑ v, W u v * (H * (1 / 2) ^ i) :=
            sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ih v) (h0 u v)
        _ = (∑ v, W u v) * (H * (1 / 2) ^ i) := (sum_mul _ _ _).symm
        _ ≤ k * (H * (1 / 2) ^ i) := mul_le_mul_of_nonneg_right (hr u) hp
        _ = _ := by rw [pow_succ]; ring
  have hsum (i : ℕ) : ∑ v, a i v ≤ (∑ v, h v) * (1 / 2) ^ i := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have h1 : ∑ u, ∑ v, W u v * a i v ≤ k * ∑ v, a i v := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun v _ => ?_
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hnn i v)
        simpa only [hs _ v] using hr v
      calc ∑ u, a (i + 1) u = (2 * k)⁻¹ * ∑ u, ∑ v, W u v * a i v := by simp only [ha, mul_sum]
        _ ≤ (2 * k)⁻¹ * (k * ((∑ v, h v) * (1 / 2) ^ i)) := mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left ih hk.le)) (inv_nonneg.2 h2k.le)
        _ = _ := by rw [pow_succ]; field_simp; ring
  have hgeo : Summable fun i : ℕ => (1 / 2 : ℝ) ^ i := summable_geometric_two
  have hsm (v : V) : Summable fun i => a i v :=
    Summable.of_nonneg_of_le (fun i => hnn i v) (fun i => hmax i v) (hgeo.mul_left H)
  refine ⟨fun v => ∑' i, a i v, fun v => (hsm v).le_tsum 0 fun i _ => hnn i v, fun u => ?_,
    fun v => ?_, ?_⟩
  · have h1 : ∑ v, W u v * ∑' i, a i v = ∑' i, 2 * k * a (i + 1) u := by
      simp only [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun v _ => (hsm v).mul_left _]
      refine tsum_congr fun i => ?_
      rw [ha, mul_inv_cancel_left₀ h2k.ne']
    rw [h1, tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ h2k.le
    show _ ≤ ∑' i, a i u
    rw [(hsm u).tsum_eq_zero_add]
    exact le_add_of_nonneg_left (hnn 0 u)
  · calc ∑' i, a i v ≤ ∑' i : ℕ, H * (1 / 2 : ℝ) ^ i :=
          (hsm v).tsum_le_tsum (fun i => hmax i v) (hgeo.mul_left H)
      _ = 2 * H := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]
  · rw [← Summable.tsum_finsetSum fun v _ => hsm v]
    calc ∑' i, ∑ v, a i v ≤ ∑' i : ℕ, (∑ v, h v) * (1 / 2 : ℝ) ^ i :=
          (summable_sum fun v _ => hsm v).tsum_le_tsum hsum (hgeo.mul_left _)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]

variable [DecidableEq E]

/-- Minimum principle for growing matchings (after Dumas's `minimum_principle`, here for any start value): if every state of `S` has
drift at most `L F + C` and steps stay in `S`, some state has a small potential at time `T`. Proof: `exp (-(L+1)t) (F + C)`, minimized over
`S` and `[0,T]`, takes its minimum at `T`, because its derivative at an earlier minimum would be negative. -/
theorem minimum_principle' {F : Value E} (S : Finset (Finset E)) (h0 : ∅ ∈ S) (X : Finset E → ℝ → E → ℝ) {T L C : ℝ}
    (hT : 0 ≤ T) (hL : 0 < L) (hc : 0 < C) (hp : ∀ M ∈ S, ∀ t ∈ Set.Icc (0:ℝ) T, 0 ≤ F M t)
    (hstep : ∀ M ∈ S, ∀ t ∈ Set.Icc (0:ℝ) T, ∀ e, X M t e = 0 ∨ 0 < X M t e ∧ insert e M ∈ S)
    (hf : ∀ M ∈ S, ∀ t ∈ Set.Icc (0:ℝ) T, Drift (X M t) M t F (L*F M t + C)) :
    ∃ M ∈ S, F M T ≤ exp ((L+1)*T) * (F ∅ 0 + C) := by
  have wt : ∀ t : ℝ, HasDerivAt (fun t => exp (-((L+1)*t))) (exp (-((L+1)*t)) * -(L+1)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (L+1)).neg.exp
  have cont : ∀ M ∈ S, ContinuousOn (fun t => exp (-((L+1)*t)) * (F M t + C)) (Set.Icc 0 T) := fun M hM t ht => by
    obtain ⟨d, hd, -⟩ := hf M hM t ht
    exact ((wt t).continuousAt.mul (hd.continuousAt.add continuousAt_const)).continuousWithinAt
  obtain ⟨m, hm, least⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hT) (ContinuousOn.finset_inf'_apply ⟨∅, h0⟩ cont)
  obtain ⟨M, hM, hMm⟩ := S.exists_mem_eq_inf' ⟨∅, h0⟩ fun M => exp (-((L+1)*m)) * (F M m + C)
  have low : ∀ R ∈ S, ∀ v ∈ Set.Icc (0:ℝ) T, exp (-((L+1)*m)) * (F M m + C) ≤ exp (-((L+1)*v)) * (F R v + C) := fun R hR v hv =>
    hMm.symm.le.trans ((least hv).trans (inf'_le _ hR))
  rcases hm.2.eq_or_lt with rfl | early
  · refine ⟨M, hM, ?_⟩
    have h := mul_le_mul_of_nonneg_left (low ∅ h0 0 ⟨le_rfl, hT⟩) (exp_pos ((L+1)*m)).le
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_zero, neg_zero, exp_zero, one_mul, one_mul] at h
    linarith only [h, hc]
  · obtain ⟨d, hd, hdrift⟩ := hf M hM m hm
    have up : 0 ≤ jump (X M m) M m F := sum_nonneg fun e _ => by
      rcases hstep M hM m hm e with h | ⟨h, hi⟩
      · simp [h]
      · exact mul_nonneg h.le (by linarith only [le_of_mul_le_mul_left (low _ hi m hm) (exp_pos _)])
    have slope := right_min ((wt m).mul (hd.add_const C)) hm.1 early (low M hM)
    have neg : exp (-((L+1)*m)) * (d - (L+1)*(F M m + C)) < 0 :=
      mul_neg_of_pos_of_neg (exp_pos _) (by nlinarith only [hdrift, up, hp M hM m hm, mul_pos hL hc])
    linarith only [slope, neg]

omit [DecidableEq V] [Fintype V] in
/-- Multiplying a potential by a function of time. -/
theorem drift_mul {x : E → ℝ} {M : Finset E} {t b p : ℝ} {F : Value E} {φ : ℝ → ℝ}
    (h : Drift x M t F b) (hφ : HasDerivAt φ p t) (h0 : 0 ≤ φ t) :
    Drift x M t (fun S u => φ u * F S u) (p * F M t + φ t * b) := by
  obtain ⟨d, hd, hb⟩ := h
  refine ⟨p * F M t + φ t * d, hφ.mul hd, ?_⟩
  have : jump x M t (fun S u => φ u * F S u) = φ t * jump x M t F := by
    simp only [jump, mul_sum, ← mul_sub, mul_left_comm _ (φ t)]
  rw [this, add_assoc, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb h0)

/-- Drift of an exponential potential with jumps `≤ 1/l`. -/
theorem drift_exp {x : E → ℝ} {M : Finset E} {t b c l : ℝ} {Z : Value E} (hx : ∀ e, 0 ≤ x e)
    (h : Drift x M t Z b) (hl : 0 ≤ l)
    (hj : ∀ e, x e ≠ 0 → |l * (Z (insert e M) t - Z M t)| ≤ 1)
    (hc : l * ∑ e, x e * (Z (insert e M) t - Z M t) ^ 2 ≤ c) :
    Drift x M t (fun S u => exp (l * Z S u)) (l * (b + c) * exp (l * Z M t)) := by
  obtain ⟨d, hd, hb⟩ := h
  refine ⟨_, (hd.const_mul l).exp, ?_⟩
  have h1 : jump x M t (fun S u => exp (l * Z S u)) ≤ exp (l * Z M t) *
      (l * jump x M t Z + l * (l * ∑ e, x e * (Z (insert e M) t - Z M t) ^ 2)) := by
    simp only [jump, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases he : x e = 0
    · simp [he]
    have h2 := (abs_le.1 (abs_exp_sub_one_sub_id_le (hj e he))).2
    have h3 : exp (l * Z (insert e M) t) =
        exp (l * Z M t) * exp (l * (Z (insert e M) t - Z M t)) := by rw [← exp_add]; ring_nf
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hx e) (exp_pos (l * Z M t)).le)
    rw [h3]
    linarith only [h4]
  have h5 : l * jump x M t Z + l * (l * ∑ e, x e * (Z (insert e M) t - Z M t) ^ 2) + l * d ≤
      l * (b + c) := by
    nlinarith only [mul_le_mul_of_nonneg_left hb hl, mul_le_mul_of_nonneg_left hc hl]
  have h6 := mul_le_mul_of_nonneg_left h5 (exp_pos (l * Z M t)).le
  linarith only [h1, h6]

end LargeTrees.Round
