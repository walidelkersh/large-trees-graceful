import LargeTrees.LongChains.Lengths.Sums

/-!
# Classes 3/4: the length balance

`hl`, `gl`: what is left of the short lengths and of the nodes of the long lengths after main rows, anchors and reference strings. **`len_node`**: `|gl| ≤ G`, where `G` is the full reference load of the segments;
near the ends the segments are cancelled completely.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Lengths of a reference string (without the edge to its anchor). -/
def slen {u b : ℕ} (hu : 0 < u) (hb : 0 < b) (q L : ℕ) (P₀ P₁ : Law (Fin (20*(u*b)))) (d : ℕ) : ℝ :=
  lenOf (zref hu hb q P₀ P₁) d + L * lenOf (win14 hu hb) d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))

/-- Target of the long lengths. -/
def tgn (N : ℕ) (X₀ X₁ ε ζ : ℝ) (D : ℕ) : ℝ := if D < N then 1 - ε - ζ * uw N X₀ X₁ (N-1-D) else 0

def hl (Z : Bulk R J₀ E₀ St) (nd : ℕ → ℝ) {u b : ℕ} (hu : 0 < u) (hb : 0 < b) (q L m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (P₀ P₁ : Law (Fin (20*(u*b)))) (vd : ℕ → ℝ) (K : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then K else vd d - (itp b nd d + 2*Fintype.card Z.Ed/b^2) - itp b (Z.anod m θ w u b) d - Fintype.card Z.An * slen hu hb q L P₀ P₁ d

def gl (Z : Bulk R J₀ E₀ St) (nd : ℕ → ℝ) (u b q L m : ℕ) (θ : ℝ) (w tg : ℕ → ℝ) (D : ℕ) : ℝ := tg D - nd D - Z.anod m θ w u b D - Fintype.card Z.An * snod u b q L D

/-- The numbers of the length balance. -/
structure LenNum (Z : Bulk R J₀ E₀ St) (u b q L g : ℕ) (θ X₀ X₁ A C τ e₃ α G : ℝ) : Prop where
  Ae : A = 2*Fintype.card Z.Ed/(tw (20*u) X₀ X₁*b)
  Ce : C = g*θ/(tw (20*u) X₀ X₁*b)
  τ0 : 0 ≤ τ
  e0 : 0 ≤ e₃
  αe : α = 2*Fintype.card Z.An/(tw (20*u) X₀ X₁*b)
  Ge : G = Fintype.card Z.An * (2*((q:ℝ)+11)/((40*u-1)*b))
  θe : g*θ = 28*L*Fintype.card Z.An
  X4 : X₁ ≤ 4*u-1
  L1 : 1 ≤ L

section
variable {H u b T m q L g : ℕ} {θ X₀ X₁ A C τ e₃ α G κ e : ℝ} {Z : Bulk R J₀ E₀ St} {nd : ℕ → ℝ}

omit [Fintype E₀] [DecidableEq St] in
theorem adn_le (hb : 0 < b) (hW : 0 < tw (20*u) X₀ X₁) (hα : α = 2*Fintype.card Z.An/(tw (20*u) X₀ X₁*b)) (j : ℕ) :
    0 ≤ Z.adn m θ (baseW (20*u) X₀ X₁) u b j ∧ Z.adn m θ (baseW (20*u) X₀ X₁) u b j ≤ α := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have t (a : Z.An) : 0 ≤ lb (20*u) m θ (baseW (20*u) X₀ X₁) 0 (tb (20*u) (Z.β a.1.1.1 a.1.2) j) / b ∧ lb (20*u) m θ (baseW (20*u) X₀ X₁) 0 (tb (20*u) (Z.β a.1.1.1 a.1.2) j) / b ≤ 2/(tw (20*u) X₀ X₁*b) := by
    rw [lb_ul]
    obtain ⟨p0, p1⟩ := ul_mem (X₀ := X₀) (X₁ := X₁) (20*u) (tb (20*u) (Z.β a.1.1.1 a.1.2) j)
    rw [div_div]
    exact ⟨div_nonneg (by linarith) (by positivity), div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  refine ⟨sum_nonneg fun a _ => (t a).1, (sum_le_card_nsmul _ _ _ fun a _ => (t a).2).trans_eq ?_⟩
  rw [card_univ, nsmul_eq_mul, hα]; ring

omit [Fintype E₀] [DecidableEq St] in
theorem anod_le (hu : 0 < u) (hb : 0 < b) (hW : 0 < tw (20*u) X₀ X₁) (hα : α = 2*Fintype.card Z.An/(tw (20*u) X₀ X₁*b)) {D : ℕ} (hD : D < 20*u) :
    0 ≤ Z.anod m θ (baseW (20*u) X₀ X₁) u b D ∧ Z.anod m θ (baseW (20*u) X₀ X₁) u b D ≤ 2*α*(1 - (D:ℝ)/(20*u : ℕ)) := by
  have n0 : (0:ℝ) < (20*u : ℕ) := by exact_mod_cast (by omega : 0 < 20*u)
  have t := adn_le (m := m) (θ := θ) (Z := Z) hb hW hα
  refine ⟨div_nonneg (add_nonneg (sum_nonneg fun j _ => (t j).1) (sum_nonneg fun j _ => (t j).1)) n0.le, ?_⟩
  unfold Bulk.anod
  rw [div_le_iff₀ n0]
  have h1 := sum_le_card_nsmul (range (20*u-D)) _ _ fun j _ => (t j).2
  have h2 := sum_le_card_nsmul (Ico D (20*u)) _ _ fun j _ => (t j).2
  rw [card_range, nsmul_eq_mul, Nat.cast_sub hD.le] at h1
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hD.le] at h2
  refine (add_le_add h1 h2).trans_eq ?_
  field_simp; ring

omit [DecidableEq St] in
/-- Everything at one node. -/
theorem node_facts (hu : 0 < u) (hb : 0 < b) (fit : Z.Fit nd u b m T H θ X₀ X₁ A C τ e₃ κ e) (h0 : 0 ≤ θ)
    (hX₀ : 0 < X₀) (hX : X₀ < X₁) (nu : LenNum Z u b q L g θ X₀ X₁ A C τ e₃ α G) :
    0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ τ ∧ 0 ≤ e₃ ∧ 0 ≤ α ∧ ∀ D < 20*u, ∃ π y : ℝ, π = uw (20*u) X₀ X₁ (20*u-1-D) ∧ y = (D:ℝ)/(20*u : ℕ) ∧ 0 ≤ π ∧ π ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ π*(1-y) ≤ X₁/(20*u : ℕ) ∧
      nd D ≤ (1-π)*(A + C*(2*y-1)) + (1-π)*τ + e₃ ∧ (1-π)*(A + C*(2*y-1)) - (1-π)*τ - e₃ ≤ nd D ∧
      0 ≤ Z.anod m θ (baseW (20*u) X₀ X₁) u b D ∧ Z.anod m θ (baseW (20*u) X₀ X₁) u b D ≤ 2*α*(1-y) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have n0 : (0:ℝ) < (20*u : ℕ) := by exact_mod_cast (by omega : 0 < 20*u)
  have hW : 0 < tw (20*u) X₀ X₁ := by
    have := (tw_bounds hX₀ hX (by omega : 1 ≤ 20*u)).1
    push_cast at this; linarith [nu.X4]
  have Wb := mul_pos hW b0
  refine ⟨by rw [nu.Ae]; positivity, by rw [nu.Ce]; positivity, nu.τ0, nu.e0, by rw [nu.αe]; positivity, fun D hD => ⟨_, _, rfl, rfl, uw_nn _, uw_le _, by positivity, ?_, ?_, ?_, ?_, anod_le hu hb hW nu.αe hD⟩⟩
  · rw [div_le_one n0]; exact_mod_cast hD.le
  · by_cases h : X₁ ≤ ((20*u - D : ℕ) : ℝ)
    · rw [uw_zero hX₀ hX (by omega) (by
        have : dep (20*u) (20*u-1-D) + 1 = 20*u - D := by unfold dep; omega
        exact_mod_cast (by rw [show ((dep (20*u) (20*u-1-D) : ℝ) + 1) = ((dep (20*u) (20*u-1-D) + 1 : ℕ):ℝ) by push_cast; ring, this]; exact h : X₁ ≤ (dep (20*u) (20*u-1-D) : ℝ) + 1)), zero_mul]
      exact div_nonneg (hX₀.trans hX).le n0.le
    · push_neg at h
      rw [Nat.cast_sub hD.le] at h
      have h2 : 1 - (D:ℝ)/(20*u : ℕ) ≤ X₁/(20*u : ℕ) := by rw [le_div_iff₀ n0, sub_mul, div_mul_cancel₀ _ n0.ne']; linarith
      have h3 : 0 ≤ 1 - (D:ℝ)/(20*u : ℕ) := by rw [sub_nonneg, div_le_one n0]; exact_mod_cast hD.le
      exact (mul_le_of_le_one_left h3 (uw_le _)).trans h2
  · have h2 := (abs_le.1 (fit.near D hD)).2
    rw [mul_div_assoc] at h2; linarith
  · have h2 := (abs_le.1 (fit.near D hD)).1
    rw [mul_div_assoc] at h2; linarith

omit [DecidableEq St] in
/-- The linear part of the strings against the tilt. -/
theorem str_tilt (hu : 0 < u) (hb : 0 < b) (hX₀ : 0 < X₀) (hX : X₀ < X₁) (nu : LenNum Z u b q L g θ X₀ X₁ A C τ e₃ α G) (C0 : 0 ≤ C) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    Fintype.card Z.An * ((28*L-2) * (1-y)/((20*u : ℕ)*b)) ≤ 2*C*(1-y) ∧ 2*C*(1-y) - C*(2*X₁+3)/(20*u : ℕ) - 2*Fintype.card Z.An/((20*u : ℕ)*b) ≤ Fintype.card Z.An * ((28*L-2) * (1-y)/((20*u : ℕ)*b)) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have n0 : (0:ℝ) < (20*u : ℕ) := by exact_mod_cast (by omega : 0 < 20*u)
  obtain ⟨w1, w2⟩ := tw_bounds (N := 20*u) hX₀ hX (by omega)
  have X1 : 0 < X₁ := hX₀.trans hX
  have hW : 0 < tw (20*u) X₀ X₁ := by push_cast at w1; linarith [nu.X4]
  have e1 : 28*L*(Fintype.card Z.An : ℝ) = C * tw (20*u) X₀ X₁ * b := by rw [← nu.θe, nu.Ce]; field_simp; ring
  have S0 : (0:ℝ) ≤ Fintype.card Z.An := Nat.cast_nonneg _
  have e2 : (Fintype.card Z.An : ℝ) * ((28*L-2) * (1-y)/((20*u : ℕ)*b)) = C*(tw (20*u) X₀ X₁/(20*u : ℕ))*(1-y) - 2*Fintype.card Z.An/((20*u : ℕ)*b)*(1-y) := by
    rw [show (Fintype.card Z.An : ℝ) * ((28*L-2) * (1-y)/((20*u : ℕ)*b)) = (28*L*Fintype.card Z.An)*(1-y)/((20*u : ℕ)*b) - 2*Fintype.card Z.An/((20*u : ℕ)*b)*(1-y) by ring, e1]
    congr 1; field_simp; ring
  have f1 : 0 ≤ 2*(Fintype.card Z.An : ℝ)/((20*u : ℕ)*b) := by positivity
  have f2 : tw (20*u) X₀ X₁/(20*u : ℕ) ≤ 2 := by rw [div_le_iff₀ n0]; linarith
  have f3 : 2 - (2*X₁+3)/(20*u : ℕ) ≤ tw (20*u) X₀ X₁/(20*u : ℕ) := by rw [le_div_iff₀ n0, sub_mul, div_mul_cancel₀ _ n0.ne']; linarith
  have y' : 0 ≤ 1-y := by linarith
  rw [e2]
  constructor
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f2 C0) y'
    linarith [mul_nonneg f1 y']
  · have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f3 C0) y'
    have a2 : C*((2*X₁+3)/(20*u : ℕ))*(1-y) ≤ C*((2*X₁+3)/(20*u : ℕ)) := mul_le_of_le_one_right (by positivity) (by linarith)
    have a3 := mul_le_of_le_one_right f1 (by linarith : 1-y ≤ 1)
    have a4 : C*(2*X₁+3)/(20*u : ℕ) = C*((2*X₁+3)/(20*u : ℕ)) := mul_div_assoc _ _ _
    rw [a4]; linarith

omit [DecidableEq St] in
/-- **Nodes of the long lengths.** -/
theorem len_node (hu : 0 < u) (hb : 0 < b) (fit : Z.Fit nd u b m T H θ X₀ X₁ A C τ e₃ κ e) (h0 : 0 ≤ θ)
    (hX₀ : 0 < X₀) (hX : X₀ < X₁) (nu : LenNum Z u b q L g θ X₀ X₁ A C τ e₃ α G) {ε ζ : ℝ} (ε0 : 0 ≤ ε)
    (hA : A + C + τ + 2*α + (e₃ + 2*(α+C)*(X₁/(20*u : ℕ))) + ε ≤ 1) (hB : e₃ + 2*(α+C)*(X₁/(20*u : ℕ)) + ε + ζ ≤ 1)
    (hC : 1 + τ + (e₃ + C*(2*X₁+3)/(20*u : ℕ) + 2*Fintype.card Z.An/((20*u : ℕ)*b)) ≤ 2*G + A + C) (hD : 1 + (e₃ + C*(2*X₁+3)/(20*u : ℕ) + 2*Fintype.card Z.An/((20*u : ℕ)*b)) ≤ 2*G + ζ) (D : ℕ) :
    |gl Z nd u b q L m θ (baseW (20*u) X₀ X₁) (tgn (20*u) X₀ X₁ ε ζ) D| ≤ G ∧ (20*u ≤ D → gl Z nd u b q L m θ (baseW (20*u) X₀ X₁) (tgn (20*u) X₀ X₁ ε ζ) D = 0) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have n0 : (0:ℝ) < (20*u : ℕ) := by exact_mod_cast (by omega : 0 < 20*u)
  have G0 : 0 ≤ G := by rw [nu.Ge]; exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (mul_nonneg (by linarith) b0.le))
  have far : 20*u ≤ D → gl Z nd u b q L m θ (baseW (20*u) X₀ X₁) (tgn (20*u) X₀ X₁ ε ζ) D = 0 := fun h => by
    unfold gl tgn Bulk.anod snod
    rw [fit.far D h, if_neg (by omega), if_neg (by omega), Nat.sub_eq_zero_of_le h, range_zero, sum_empty, Ico_eq_empty_of_le h, sum_empty]; simp
  refine ⟨?_, far⟩
  by_cases h : D < 20*u
  swap
  · rw [far (not_lt.1 h), abs_zero]; exact G0
  obtain ⟨A0, C0, τ0, e0, α0, nf⟩ := node_facts hu hb fit h0 hX₀ hX nu
  obtain ⟨π, y, hπ, hy, p0, p1, y0, y1, py, m1, m2, a1, a2⟩ := nf D h
  obtain ⟨s1, s2⟩ := str_tilt hu hb hX₀ hX nu C0 y0 y1
  have e1 : (Fintype.card Z.An : ℝ) * snod u b q L D = G + Fintype.card Z.An * ((28*L-2) * (1-y)/((20*u : ℕ)*b)) := by
    unfold snod
    rw [if_pos h, nu.Ge, mul_add, hy, Nat.cast_sub h.le]
    have e3 : 1 - (D:ℝ)/(20*u : ℕ) = ((20*u : ℕ) - D) * ((20*u : ℕ):ℝ)⁻¹ := by rw [sub_mul, mul_inv_cancel₀ n0.ne']; rfl
    rw [e3]; ring
  have e2 : tgn (20*u) X₀ X₁ ε ζ D = 1 - ε - ζ*π := by unfold tgn; rw [if_pos h, hπ]
  unfold gl
  rw [e1, e2]
  generalize (Fintype.card Z.An : ℝ) * ((28*L-2) * (1-y)/((20*u : ℕ)*b)) = sv at *
  generalize nd D = mv at *
  generalize Z.anod m θ (baseW (20*u) X₀ X₁) u b D = av at *
  generalize C*(2*X₁+3)/((20*u : ℕ):ℝ) + 2*Fintype.card Z.An/(((20*u : ℕ):ℝ)*b) = ev at *
  generalize X₁/((20*u : ℕ):ℝ) = xv at *
  have q0 : 0 ≤ 1-π := by linarith
  have t1 := mul_le_mul_of_nonneg_left py C0
  have t2 := mul_le_mul_of_nonneg_left py α0
  have t3 := mul_nonneg (mul_nonneg C0 p0) (by linarith : 0 ≤ 1-y)
  have t4 := mul_nonneg (mul_nonneg α0 q0) y0
  rw [abs_le]
  constructor
  · have k1 := mul_le_mul_of_nonneg_left hA q0
    have k2 := mul_le_mul_of_nonneg_left hB p0
    linarith
  · have k1 := mul_le_mul_of_nonneg_left hC q0
    have k2 := mul_le_mul_of_nonneg_left hD p0
    linarith
end
end LargeTrees.LongChains
