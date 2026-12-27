import LargeTrees.LongChains.Constants.FirstConstants
import LargeTrees.LongChains.Hubs.MainRowLoads

/-!
# Class 4: balance and numbers of the tilted hub links

`Bulk.Bal4`: balance of rows with hub links. Tilted hub links count like edges of tilted connectors, so a tree without leaves outside the hubs is allowed; `rt`: number of tilted edges per unit of the tilt.
**`hub_num`**: the numbers of `hub_load`, `Bulk.hnd_nod` and `gen4s` for `rt*θ` in `[10⁻¹⁴/2, 10⁻¹⁴]`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- **Balance with tilted hub links.** -/
structure Bulk.Bal4 {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] {Kh : ℕ} (Z : Bulk R J₀ E₀ St) (gb : R → J₀ → Option (Fin Kh)) (fx : R → J₀ → Option ℤ) (rt g : ℕ) : Prop where
  lab : Z.LBal g
  slope : (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 = 2).card + (univ.filter fun h : HLk gb fx => Z.κ h.1.1 h.1.2 ≠ 0).card = (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 = 1).card + g
  tot : (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 ≠ 0).card + (univ.filter fun h : HLk gb fx => Z.κ h.1.1 h.1.2 ≠ 0).card ≤ rt*g

theorem hub_num {kB U₀ U₁ u m b rt : ℕ} {ρ c₁ β ρ₁ ρ₂ X₀ X₁ θ n : ℝ} (P : Pre4 kB U₀ U₁ u m ρ c₁ β ρ₁ ρ₂ X₀ X₁) (hr : 1 ≤ rt) (lr : ∀ x : ℝ, 1 ≤ x → x ≤ X₀ + 1 → rt*(Real.log x / Real.log (X₁/X₀)) ≤ ρ₂/10^5)
    (mr : 10^30*(rt:ℝ)^2 ≤ m) (mρ : 10^5 ≤ m*ρ₂) (ur : 10^15*(2*(m:ℝ)+1)*rt ≤ u) (t1 : 1/(2*10^14) ≤ rt*θ) (t2 : rt*θ ≤ 1/10^14) (hb : 0 < b) (n0 : 0 ≤ n) (hn : 20*n ≤ u*b) :
    12 ≤ X₀ ∧ X₁ ≤ 16*u ∧ 0 < tw (20*u) X₀ X₁ ∧ Real.log 12 / Real.log (X₁/X₀) / tw (20*u) X₀ X₁ ≤ 2*(1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) ∧ 3*n ≤ (b:ℝ)*tw (20*u) X₀ X₁ ∧
    n * ((4/tw (20*u) X₀ X₁ + (1/(20*u : ℕ)*(12*θ^2 + 4/(2*m+1)) + 17*(1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀)))))/b) ≤ 1/100 ∧
    n * plE (20*u) m X₀ X₁ (1/(20*u : ℕ)) (1/(20*u : ℕ)*(Real.log 4 / Real.log (X₁/X₀))) / b ≤ ρ₂/10^5/2 ∧
    0 ≤ hubTiltError u m θ ∧ rt*hubTiltError u m θ ≤ 71/10^14*θ ∧ Real.log 4 / Real.log (X₁/X₀) * (rt*(2*hubTiltError u m θ + 96)) ≤ 161/1000*ρ₂ := by
  have r0 := P.r20
  have r2 := P.r21
  have m1 := P.m1
  have rR : (1:ℝ) ≤ rt := by exact_mod_cast hr
  have T0 : 0 < θ := by by_contra h; have := mul_nonpos_of_nonneg_of_nonpos (by linarith only [rR] : (0:ℝ) ≤ rt) (not_lt.1 h); norm_num at t1; linarith only [this, t1]
  have x0 : (0:ℝ) < 2*m+1 := by positivity
  have uR : (1:ℝ) ≤ u := by linarith only [P.u3, m1]
  have u0 : (0:ℝ) < u := by linarith only [uR]
  have hu : 0 < u := by exact_mod_cast u0
  have bR : (0:ℝ) < b := by exact_mod_cast hb
  have X00 : 0 < X₀ := by linarith only [P.x1, m1]
  have X12 : 12 ≤ X₀ := by linarith only [P.x1, m1]
  have hu1 : ρ₂/48*(20*(u:ℝ)) ≤ 1/20*(20*u) := mul_le_mul_of_nonneg_right (by linarith only [r2]) (by positivity)
  have tb : 39*(u:ℝ) ≤ tw (20*u) X₀ X₁ := by
    have h1 := (tw_bounds (N := 20*u) X00 P.x2 (by omega)).1
    push_cast at h1; linarith only [h1, P.u1, hu1]
  have W0 : 0 < tw (20*u) X₀ X₁ := by linarith only [tb, uR]
  have cN : ((20*u : ℕ):ℝ) = 20*u := by push_cast; ring
  have L0 : 0 < Real.log (X₁/X₀) := Real.log_pos ((one_lt_div X00).2 P.x2)
  obtain ⟨l0, -⟩ := P.ln 4 (by norm_num) (by linarith only [X12])
  obtain ⟨a0, -⟩ := P.ln 12 (by norm_num) (by linarith only [X12])
  have lr4 := lr 4 (by norm_num) (by linarith only [X12])
  have lr12 := lr 12 (by norm_num) (by linarith only [X12])
  have la : Real.log 12 / Real.log (X₁/X₀) ≤ 2*(Real.log 4 / Real.log (X₁/X₀)) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ L0.le
    rw [show 2*Real.log 4 = Real.log (4^2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log 4 / Real.log (X₁/X₀) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Real.log 12 / Real.log (X₁/X₀) := ⟨_, rfl⟩
  rw [← hl] at l0 lr4 la ⊢
  rw [← hk] at a0 lr12 la ⊢
  have l1 : l ≤ ρ₂/10^5 := (le_mul_of_one_le_left l0 rR).trans lr4
  have k1 : k ≤ ρ₂/10^5 := (le_mul_of_one_le_left a0 rR).trans lr12
  obtain ⟨t, ht⟩ : ∃ t, t = tw (20*u) X₀ X₁ := ⟨_, rfl⟩
  rw [← ht] at tb W0 ⊢
  have i1 : u/t ≤ 1/39 := by rw [div_le_div_iff₀ W0 (by norm_num)]; linarith only [tb]
  have i0 : 0 ≤ u/t := by positivity
  have nb : n/(u*b) ≤ 1/20 := by rw [div_le_iff₀ (by positivity)]; linarith only [hn]
  have nb0 : 0 ≤ n/(u*b) := by positivity
  have y1 : 1/(2*(m:ℝ)+1) ≤ ρ₂/(2*10^5) := by
    rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [mρ, r0]
  have y0 : 0 ≤ 1/(2*(m:ℝ)+1) := by positivity
  have θ1 : θ ≤ 1/10^14 := (le_mul_of_one_le_left T0.le rR).trans t2
  have θ2 : θ^2 ≤ 1/10^14 := by rw [pow_two]; exact (mul_le_mul θ1 θ1 T0.le (by norm_num)).trans (by norm_num)
  have e0 : 0 ≤ hubTiltError u m θ := by unfold hubTiltError; positivity
  have e1 : rt*hubTiltError u m θ ≤ 71/10^14*θ := by
    have h1 : rt*θ^2 ≤ 1/10^14*θ := by rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_right t2 T0.le
    have h2 : rt*(θ*(2*m+1)/(20*u : ℕ)) ≤ 1/10^15*θ := by
      rw [cN, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left ur T0.le
      linarith only [this, mul_pos T0 u0]
    have h3 : rt*(240/(2*(m:ℝ)+1)) ≤ 240/10^16*θ := by
      rw [← mul_div_assoc, div_le_iff₀ x0]
      have h4 := mul_le_mul_of_nonneg_left t1 (by positivity : (0:ℝ) ≤ 10^30*rt)
      have h5 := mul_le_mul_of_nonneg_left mr T0.le
      linarith only [h4, h5, T0]
    unfold hubTiltError
    linarith only [h1, h2, h3, T0]
  have e2 : hubTiltError u m θ ≤ 1 := (le_mul_of_one_le_left e0 rR).trans (e1.trans (by linarith only [θ1]))
  refine ⟨X12, by linarith only [P.u1, hu1, u0], W0, ?_, ?_, ?_, ?_, e0, e1, ?_⟩
  · rw [cN, div_le_iff₀ W0]
    have h1 : 1 ≤ 1/(20*(u:ℝ))*t := by rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]; linarith only [tb, u0]
    have h2 := mul_le_mul_of_nonneg_left h1 l0
    linarith only [h2, la]
  · have := mul_le_mul_of_nonneg_left tb bR.le
    linarith only [this, hn, mul_pos u0 bR]
  · rw [cN]
    have e : n*((4/t + (1/(20*(u:ℝ))*(12*θ^2 + 4/(2*m+1)) + 17*(1/(20*(u:ℝ))*l)))/b) = n/(u*b)*(4*(u/t) + 1/20*(12*θ^2 + 4*(1/(2*m+1))) + 17/20*l) := by field_simp; ring
    rw [e]
    refine (mul_le_mul nb (show _ ≤ (1:ℝ)/8 by linarith only [i1, θ2, y1, l1, r2]) (by positivity) (by norm_num)).trans (by norm_num)
  · unfold plE; rw [cN, ← hk, ← ht]
    have e : n*(2*k/t + 5*(8*(1/(20*(u:ℝ)))/(2*m+1) + 2*(1/(20*(u:ℝ))*l)) + 11*(1/(20*(u:ℝ))*l))/b = n/(u*b)*(2*(k*(u/t)) + 2*(1/(2*m+1)) + 21/20*l) := by field_simp; ring
    have h1 := mul_le_mul k1 i1 i0 (by positivity)
    rw [e]
    refine (mul_le_mul nb (show _ ≤ ρ₂/10^5*3 by linarith only [h1, y1, l1, r0]) (by positivity) (by norm_num)).trans (by linarith only [r0])
  · have h1 := mul_le_mul lr4 (show 2*hubTiltError u m θ + 96 ≤ 98 by linarith only [e2]) (by linarith only [e0]) (by positivity)
    calc _ = rt*l*(2*hubTiltError u m θ + 96) := by ring
      _ ≤ _ := h1
      _ ≤ _ := by linarith only [r0]

end LargeTrees.LongChains
