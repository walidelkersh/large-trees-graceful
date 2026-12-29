import LargeTrees.LongChains.Boundary.ForkBundle
import LargeTrees.LongChains.Stage.Stage

/-!
# Class 3: weights of the bundle of eight forks (constants)

The bundle `fkb 1000`. `b3_gain`: its lengths exceed half its labels by a fixed relative amount `10⁻⁷`; `b3_cen`: few centres; `b3_card`: number of variables and links; `b3_len`: length weight with an error `ι` per link.
**`tier3`**: load factor `(1-ρ/4)/Len`, windows `ρ/1000`: full loads at most 1, loss of the supply at most `ρ`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Length weight of the bundle. -/
def ln3B : ℝ := LenB 1000

theorem fkb_a (l : ℕ) (j) : 6 ≤ (fkb l).bun.a j := by
  rcases j with c | p
  · exact (slp_pos _).1
  · exact (slp_pos _).1

theorem card_F3 : Fintype.card (FkF ⊕ Fin ((fkb 1000).n-1)) = 3168519 := by
  have h : (fkb 1000).n = 66*(24*(2*1000)) := rfl
  rw [Fintype.card_sum, Fintype.card_fin, h]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

/-- Stated for every bundle: with the numbers of `fkb 1000` filled in, the checker nanoda runs out of memory. -/
theorem card_J_le {C F : Type} [Fintype C] (X : Fk C F) : Fintype.card X.J ≤ Fintype.card C + X.n := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add_left ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)) _

theorem b3_card : Fintype.card (fkb 1000).J + Fintype.card (FkF ⊕ Fin ((fkb 1000).n-1)) ≤ 10^7 := by
  have h : Fintype.card FkC + (fkb 1000).n = 3168528 := by
    have h2 : Fintype.card FkC = 528 := by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    rw [h2]; rfl
  exact (Nat.add_le_add ((card_J_le _).trans_eq h) card_F3.le).trans (by norm_num)

theorem b3_lam0 : 0 ≤ (fkb 1000).bun.lam := by
  unfold Bun.lam; exact sum_nonneg fun i _ => div_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)

theorem b3_gain0 : (fkb 1000).bun.lam/2 + 1/20 ≤ ln3B := fkb_gain (l := 1000) (by norm_num)

theorem b3_pos : 1/20 ≤ ln3B := by linarith only [b3_gain0, b3_lam0]

theorem b3_le : ln3B ≤ 3*10^5 := by
  have h : ln3B ≤ ∑ _e : FkF ⊕ Fin ((fkb 1000).n-1), (1/12 : ℝ) := by
    unfold ln3B LenB
    refine sum_le_sum fun e _ => ?_
    have h1 : (6:ℝ) ≤ (fkb 1000).bun.a ((fkb 1000).bun.l e) := by exact_mod_cast fkb_a 1000 _
    have h2 : (6:ℝ) ≤ (fkb 1000).bun.a ((fkb 1000).bun.r e) := by exact_mod_cast fkb_a 1000 _
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h1, h2])
  refine h.trans ?_
  rw [sum_const, card_univ, card_F3, nsmul_eq_mul]; norm_num

/-- **Relative gain.** -/
theorem b3_gain : (fkb 1000).bun.lam/2 ≤ (1 - 1/10^7)*ln3B := by linarith only [b3_gain0, b3_le]

/-- **Few centres.** -/
theorem b3_cen : (fkb 1000).bun.cen ≤ ln3B/3000 := by
  have h := fkb_cen (l := 1000) (by norm_num)
  have h1 : 6*((1000:ℕ):ℝ)*(fkb 1000).bun.cen ≤ (fkb 1000).bun.lam := h
  push_cast at h1
  linarith only [h1, b3_gain0]

theorem b3_cen0 : 0 ≤ (fkb 1000).bun.cen := by
  unfold Bun.cen; exact sum_nonneg fun i _ => div_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)

theorem b3_len (ι : ℝ) : (fkb 1000).bun.len ι = ln3B*(1 + 3168519*ι/ln3B) := by
  have h0 : ln3B ≠ 0 := by have := b3_pos; exact ne_of_gt (by linarith only [this])
  have h : (fkb 1000).bun.len ι = ln3B + 3168519*ι := by
    unfold Bun.len; rw [sum_add_distrib, sum_const, card_univ, card_F3, nsmul_eq_mul, Nat.cast_ofNat]; rfl
  rw [h]; field_simp

/-- Error of the length weight. -/
theorem b3_err {ρ ι : ℝ} (h0 : 0 ≤ ι) (h : ι ≤ ρ/10^11) : 0 ≤ 3168519*ι/ln3B ∧ 3168519*ι/ln3B ≤ ρ/1000 := by
  have p := b3_pos
  have p0 : 0 < ln3B := by linarith only [p]
  refine ⟨by positivity, (div_le_iff₀ p0).2 ?_⟩
  have h1 := mul_le_mul_of_nonneg_left p (by linarith only [h0, h] : 0 ≤ ρ/1000)
  linarith only [h1, h, h0]

/-- Load factor for the loss `ρ`. -/
def kb3 (ρ : ℝ) : ℝ := (1 - ρ/4)/ln3B

theorem kb3_mul (ρ x : ℝ) : kb3 ρ * (ln3B*x) = (1 - ρ/4)*x := by
  have h0 : ln3B ≠ 0 := by have := b3_pos; exact ne_of_gt (by linarith only [this])
  unfold kb3; rw [div_mul_eq_mul_div, div_eq_iff h0]; ring

theorem kb3_bd {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 ≤ kb3 ρ ∧ kb3 ρ ≤ 20 := by
  have p := b3_pos
  have p0 : 0 < ln3B := by linarith only [p]
  unfold kb3
  exact ⟨div_nonneg (by linarith only [h1]) p0.le, (div_le_iff₀ p0).2 (by linarith only [p, h0])⟩

theorem kb3_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : kb3 ρ' ≤ kb3 ρ := by
  have p := b3_pos
  exact div_le_div_of_nonneg_right (by linarith only [h]) (by linarith only [p])

theorem los3 {k ϑ i e l w : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (t0 : 0 ≤ ϑ) (i0 : 0 ≤ i) (i1 : i ≤ 1) (e0 : 0 ≤ e) (l0 : 0 ≤ l) (w1 : w ≤ 1) :
    k*(1 + 6*ϑ)*(1 + i)*w - (12*ϑ + 2*i + l + e) ≤ (k*(w - l) - e)*(1 - 6*ϑ)*(1 - i) := by
  have h1 : k*(12*ϑ + 2*i)*w ≤ 12*ϑ + 2*i := by
    have h : 0 ≤ k*(12*ϑ + 2*i) := by positivity
    exact (mul_le_of_le_one_right h w1).trans (mul_le_of_le_one_left (by positivity) k1)
  have h2 : (k*l + e)*((1 - 6*ϑ)*(1 - i)) ≤ l + e := by
    have h : (1 - 6*ϑ)*(1 - i) ≤ 1 := mul_le_one₀ (by linarith only [t0]) (by linarith only [i1]) (by linarith only [i0])
    have h3 : k*l ≤ l := mul_le_of_le_one_left l0 k1
    exact (mul_le_of_le_one_right (by positivity) h).trans (by linarith only [h3])
  have e1 : (k*(w - l) - e)*(1 - 6*ϑ)*(1 - i) = k*(1 + 6*ϑ)*(1 + i)*w - k*(12*ϑ + 2*i)*w - (k*l + e)*((1 - 6*ϑ)*(1 - i)) := by ring
  rw [e1]; linarith only [h1, h2]

/-- **Constants for the loss `ρ`.** `ζ = (1-ρ/4)(1+6ϑ)(1+i)`. -/
theorem tier3 {ρ la l ε ι f p₀ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1/100) (a0 : 0 ≤ la) (a1 : la ≤ ρ/1000) (l0 : 0 ≤ l) (l1 : l ≤ ρ/1000) (e0 : 0 ≤ ε) (e1 : ε ≤ ρ/10^9) (i0 : 0 ≤ ι) (i1 : ι ≤ ρ/10^11) (hf : f ≤ ρ/10^8) (hp : p₀ ≤ ρ/10^8) :
    kb3 ρ*(1 + la)*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι + (52*1200 : ℕ)*f + p₀ ≤ 1 ∧
    kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι ≤ 1 - ρ/8 ∧ 1 - ρ/2 ≤ kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι ∧
    (∀ w : ℝ, w ≤ 1 → kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι*w - ρ/50 ≤ (kb3 ρ*(w - l) - ε)*(1 - 6*(ρ/1000))*(fkb 1000).bun.len (-ι)) := by
  have p := b3_pos
  have p0 : 0 < ln3B := by linarith only [p]
  obtain ⟨i, hi⟩ : ∃ i, i = 3168519*ι/ln3B := ⟨_, rfl⟩
  obtain ⟨j0, j1⟩ := b3_err i0 i1
  rw [← hi] at j0 j1
  have L1 : (fkb 1000).bun.len ι = ln3B*(1 + i) := by rw [b3_len, hi]
  have L2 : (fkb 1000).bun.len (-ι) = ln3B*(1 - i) := by rw [b3_len, hi]; ring
  have z : kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι = (1 - ρ/4)*(1 + 6*(ρ/1000))*(1 + i) := by
    rw [L1, show kb3 ρ*(1 + 6*(ρ/1000))*(ln3B*(1 + i)) = kb3 ρ*(ln3B*((1 + 6*(ρ/1000))*(1 + i))) by ring, kb3_mul]; ring
  have ρ2 : ρ^2 ≤ ρ/100 := by nlinarith only [h0, h1]
  have f1 : 1 ≤ (1 + 6*(ρ/1000))*(1 + i) := by nlinarith only [h0, j0]
  have f2 : (1 + 6*(ρ/1000))*(1 + i) ≤ 1 + ρ/100 := by nlinarith only [h0, j0, j1, h1]
  have w0 : 0 ≤ 1 - ρ/4 := by linarith only [h1]
  have g1 := mul_le_mul_of_nonneg_left f1 w0
  have g2 := mul_le_mul_of_nonneg_left f2 w0
  have g3 : (1 - ρ/4)*(1 + ρ/100) ≤ 1 - 6/25*ρ := by nlinarith only [h0]
  have z1 : kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι ≤ 1 - 6/25*ρ := by rw [z, mul_assoc]; exact g2.trans g3
  have z0 : 0 ≤ kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι := by rw [z]; positivity
  refine ⟨?_, by linarith only [z1, h0], by rw [z, mul_assoc]; linarith only [g1, h0], fun w hw => ?_⟩
  · have h2 : la*(kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι) ≤ la := mul_le_of_le_one_right a0 (by linarith only [z1, h0])
    have e : kb3 ρ*(1 + la)*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι = kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι + la*(kb3 ρ*(1 + 6*(ρ/1000))*(fkb 1000).bun.len ι) := by ring
    rw [e]; push_cast; linarith only [z1, h2, a1, hf, hp, h0]
  · have h3 := los3 (k := 1 - ρ/4) (ϑ := ρ/1000) (i := i) (e := ε*ln3B) (l := l) (w := w) w0 (by linarith only [h0]) (by positivity) j0 (by linarith only [j1, h1]) (by positivity) l0 hw
    have h4 : (kb3 ρ*(w - l) - ε)*(1 - 6*(ρ/1000))*(fkb 1000).bun.len (-ι) = ((1 - ρ/4)*(w - l) - ε*ln3B)*(1 - 6*(ρ/1000))*(1 - i) := by
      rw [L2, show (kb3 ρ*(w - l) - ε)*(1 - 6*(ρ/1000))*(ln3B*(1 - i)) = kb3 ρ*(ln3B*((w - l)*(1 - 6*(ρ/1000))*(1 - i))) - ε*ln3B*(1 - 6*(ρ/1000))*(1 - i) by ring, kb3_mul]; ring
    have h5 : ε*ln3B ≤ ρ/1000 := by
      have := mul_le_mul e1 b3_le p0.le (by positivity : 0 ≤ ρ/10^9); linarith only [this, h0]
    rw [h4, z]; linarith only [h3, j1, l1, h5, h0]

end LargeTrees.LongChains
