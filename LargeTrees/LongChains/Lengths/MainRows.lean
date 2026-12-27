import LargeTrees.LongChains.Rows.StringCorrections
import LargeTrees.LongChains.Rows.StringsInRow

/-!
# Classes 3/4: length loads of all main rows together, reference lengths of the strings

`lq κ D`: block law of the length of a main edge whose tilted end has kind `κ`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

section main
variable {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ}

def lq (N m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (κ D : ℕ) : ℝ := if κ = 0 then 2 * w (N-1-D) else
  ((tdef (kc κ) N m θ (sgn κ 0) 0 w (N-1-D : ℕ) + tdef (kc κ) N m θ (sgn κ 0) 0 w (N-1+D : ℕ)) + (tdef (kc κ) N m θ (sgn κ 1) 1 w (N-1-D : ℕ) + tdef (kc κ) N m θ (sgn κ 1) 1 w (N-1+D : ℕ)))/2

theorem lenP_eq (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {V : Type} [Fintype V] [DecidableEq V] (v : V) {h₀ κ : ℕ} (hh : h₀ ≤ 1) (hκ : κ ≠ 3) {D : ℕ} (hD : D < N) :
    lenP hw hN m θ κ h₀ v D = lq N m θ w κ D := by
  unfold lq lenP
  split_ifs with h
  · subst h; exact len0 hw hN v hh hD
  · exact lenT hw hN h0 h1 hs v hh (by omega) hD

/-- Tents as an interpolation. -/
theorem tent_itp {b N : ℕ} (hb : 0 < b) (c : ℕ → ℝ) (hc : ∀ D, N ≤ D → c D = 0) (d : ℕ) : (∑ D ∈ range N, c D * tent b D d) / b^2 = itp b (fun D => c D / b) d := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hr := Nat.mod_lt d hb
  have h := sum_tent hr N c (q := d/b)
  rw [mul_comm (d/b) b, Nat.div_add_mod] at h
  rw [h]
  unfold itp
  have e1 : (if d/b < N then c (d/b) * ((b:ℝ) - (d%b : ℕ)) else 0) = c (d/b) * ((b:ℝ) - (d%b : ℕ)) := by
    split_ifs with h1
    · rfl
    · rw [hc _ (by omega), zero_mul]
  have e2 : (if d/b + 1 < N then c (d/b+1) * ((d%b : ℕ):ℝ) else 0) = c (d/b+1) * (d%b : ℕ) := by
    split_ifs with h1
    · rfl
    · rw [hc _ (by omega), zero_mul]
  rw [e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_div, sq]

theorem itp_mono {b : ℕ} (hb : 0 < b) {g g' : ℕ → ℝ} (h : ∀ D, g D ≤ g' D) (d : ℕ) : itp b g d ≤ itp b g' d := by
  unfold itp
  have h1 : ((d%b : ℕ):ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt d hb).le
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (h _) (by linarith)) (mul_le_mul_of_nonneg_right (h _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

theorem itp_add {b : ℕ} (g g' : ℕ → ℝ) (d : ℕ) : itp b (fun D => g D + g' D) d = itp b g d + itp b g' d := by unfold itp; ring
theorem itp_mul {b : ℕ} (c : ℝ) (g : ℕ → ℝ) (d : ℕ) : itp b (fun D => c * g D) d = c * itp b g d := by unfold itp; ring
theorem itp_const {b : ℕ} (hb : 0 < b) (c : ℝ) (d : ℕ) : itp b (fun _ => c) d = c := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold itp; field_simp; ring

end main

/-- Counting with `ch`. -/
theorem card_ch {X : Type} (S : Finset X) (p : X → Prop) [DecidablePred p] : ∑ y ∈ S, ch (p y) = (S.filter p).card := by
  rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun y _ => by unfold ch; split_ifs <;> simp

section strings
variable {u b : ℕ} (hu : 0 < u) (hb : 0 < b) {q : ℕ} {P₀ P₁ : Law (Fin (20*(u*b)))}

/-- Lengths of a reference window: two independent uniform labels. -/
theorem win_len {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 20*(u*b)) : lenOf (win14 hu hb) d = 26*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2 := by
  have M0 : ((20*(u*b) : ℕ):ℝ) ≠ 0 := by have := Nat.mul_pos hu hb; positivity
  unfold lenOf win14
  rw [mean_sum]
  have h (e : Fin (0+13)) : mean (product fun _ : Fin (0+13+1) => un hu hb) (fun ω => ch (Nat.dist (ω e.castSucc) (ω e.succ) = d)) = 2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2 := by
    rw [mean_edge (fun _ => un hu hb) (Fin.castSucc_lt_succ e).ne fun a a' => ch (Nat.dist a a' = d), exchange]
    have h1 (y : Fin (20*(u*b))) : mean (un hu hb) (fun a => ch (Nat.dist a y = d)) = (ch (y.1 < 20*(u*b)-d) + ch (d ≤ y.1))/(20*(u*b) : ℕ) := by
      rw [← cnl_count hd y.2]; exact mean_unif _ fun c => ch (Nat.dist c y = d)
    simp only [h1]
    refine (mean_unif _ fun y => (ch (y < 20*(u*b)-d) + ch (d ≤ y))/(20*(u*b) : ℕ)).trans ?_
    rw [← sum_div, sum_add_distrib]
    have h2 : ∑ y ∈ range (20*(u*b)), ch (y < 20*(u*b)-d) = (20*(u*b) : ℕ) - (d:ℝ) := by
      refine (card_ch _ _).trans ?_
      rw [show (range (20*(u*b))).filter (fun y => y < 20*(u*b)-d) = range (20*(u*b)-d) from ext fun y => by rw [mem_filter, mem_range, mem_range]; omega, card_range, Nat.cast_sub hd']
    have h3 : ∑ y ∈ range (20*(u*b)), ch (d ≤ y) = (20*(u*b) : ℕ) - (d:ℝ) := by
      refine (card_ch _ _).trans ?_
      rw [show (range (20*(u*b))).filter (fun y => d ≤ y) = Ico d (20*(u*b)) from ext fun y => by rw [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico, Nat.cast_sub hd']
    rw [h2, h3, div_div]; ring
  rw [sum_congr rfl fun e _ => h e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
end strings

end LargeTrees.LongChains
