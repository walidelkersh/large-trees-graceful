import LargeTrees.LongChains.Constants.ProfileNumbers
import LargeTrees.LongChains.Rows.MainRowLoads
import LargeTrees.LongChains.Rows.StringSegments

/-!
# Classes 3/4: the label balance

`Bulk.cov x`: how often the main rows cover the label `x` (sides of gadgets included). `fl`: what is left of the budget `vl` after main rows and reference strings.
**`lab_fit`**: `fl ≥ -K` everywhere and `∑ min fl K ≥ 0`, from two linear conditions at the profile values `0` and `1`, an upper condition, and the count of the labels.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Balance of the tilted variables. -/
structure Bulk.Bal (Z : Bulk R J₀ E₀ St) (g : ℕ) : Prop where
  ko : ∀ ρ i, (Z.D ρ).cla i = some 0 → Z.κ ρ i = 0 ∨ Z.κ ρ i = 2
  kg : ∀ ρ i, (Z.D ρ).cla i = some 1 → Z.κ ρ i = 0 ∨ Z.κ ρ i = 1
  bal : ∀ β, (univ.filter fun o : Z.V 0 => Z.κ o.1.1 o.1.2 = 2 ∧ Z.β o.1.1 o.1.2 = β).card =
    (univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1 ∧ Z.β o.1.1 o.1.2 = β).card + 2*(univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1 ∧ Z.β o.1.1 o.1.2 = !β).card
  g0 : (univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1).card = g
  e1 : (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 = 1).card = 5*g
  e2 : (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 = 2).card = 6*g
  k2 : ∀ ρ i, Z.κ ρ i ≤ 2

/-- Number of labels of kind `κ` and type `β` (sides of gadgets included). -/
def Bulk.lc (Z : Bulk R J₀ E₀ St) : ℕ → Bool → ℕ := lcnt (fun o : Z.V 0 => Z.κ o.1.1 o.1.2) (fun o : Z.V 0 => Z.β o.1.1 o.1.2) (fun o : Z.V 1 => Z.κ o.1.1 o.1.2) (fun o : Z.V 1 => Z.β o.1.1 o.1.2)

/-- **Balance of the labels**: tilts in pairs for both types, at most `3g` pairs. -/
structure Bulk.LBal (Z : Bulk R J₀ E₀ St) (g : ℕ) : Prop where
  b1 : ∀ β, Z.lc 1 β = Z.lc 2 β
  b4 : ∀ β, Z.lc 4 β = Z.lc 5 β
  le : Z.lc 1 false + Z.lc 1 true + (Z.lc 4 false + Z.lc 4 true) ≤ 3*g

omit [Fintype St] [DecidableEq St] in
theorem Bulk.Bal.lbal {Z : Bulk R J₀ E₀ St} {g : ℕ} (bal : Z.Bal g) : Z.LBal g := by
  have z0 (κ : ℕ) (h0 : κ ≠ 0) (h2 : κ ≠ 2) (β : Bool) : (univ.filter fun o : Z.V 0 => Z.κ o.1.1 o.1.2 = κ ∧ Z.β o.1.1 o.1.2 = β).card = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ h => by have := bal.ko _ _ o.2; omega)
  have z1 (κ : ℕ) (h0 : κ ≠ 0) (h1 : κ ≠ 1) (β : Bool) : (univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = κ ∧ Z.β o.1.1 o.1.2 = β).card = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ h => by have := bal.kg _ _ o.2; omega)
  have c1 (β) : Z.lc 1 β = (univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1 ∧ Z.β o.1.1 o.1.2 = β).card + 2*(univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1 ∧ Z.β o.1.1 o.1.2 = !β).card := by
    unfold Bulk.lc lcnt; rw [z0 1 (by decide) (by decide), zero_add]
  have c2 (β) : Z.lc 2 β = (univ.filter fun o : Z.V 0 => Z.κ o.1.1 o.1.2 = 2 ∧ Z.β o.1.1 o.1.2 = β).card := by
    unfold Bulk.lc lcnt; rw [z1 2 (by decide) (by decide), z1 2 (by decide) (by decide)]; rfl
  have c4 (κ) (h : 2 < κ) (β) : Z.lc κ β = 0 := by unfold Bulk.lc lcnt; rw [z0 κ (by omega) (by omega), z1 κ (by omega) (by omega), z1 κ (by omega) (by omega)]
  refine ⟨fun β => by rw [c1, c2, bal.bal], fun β => by rw [c4 4 (by decide), c4 5 (by decide)], ?_⟩
  have h := filter_card_add_filter_neg_card_eq_card (s := univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1) (fun o => Z.β o.1.1 o.1.2 = false)
  rw [filter_filter, filter_filter, bal.g0] at h
  have e : (univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1 ∧ ¬ Z.β o.1.1 o.1.2 = false) = univ.filter fun o : Z.V 1 => Z.κ o.1.1 o.1.2 = 1 ∧ Z.β o.1.1 o.1.2 = true := filter_congr fun o _ => by simp
  rw [e] at h
  rw [c1, c1, c4 4 (by decide), c4 4 (by decide), Bool.not_false, Bool.not_true]; omega

/-- Number of labels of the main rows. -/
def Bulk.nl (Z : Bulk R J₀ E₀ St) : ℕ := Fintype.card (Z.V 0) + 3*Fintype.card (Z.V 1)

/-- Covering of a label by the main rows. -/
def Bulk.cov (Z : Bulk R J₀ E₀ St) (N m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (b T H x : ℕ) : ℝ :=
  ∑ o : Z.V 0, den N m θ w b T (Z.κ o.1.1 o.1.2) (Z.β o.1.1 o.1.2) x + ∑ g : Z.V 1, (den N m θ w b T (Z.κ g.1.1 g.1.2) (Z.β g.1.1 g.1.2) x +
    den N m θ w b T (Z.κ g.1.1 g.1.2) (Z.β g.1.1 g.1.2) (H-x) + den N m θ w b T (Z.κ g.1.1 g.1.2) (Z.β g.1.1 g.1.2) (H-1-x))

section
variable {H u b T m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)

include hu hb hH hw in
omit [Fintype R] [Fintype E₀] [Fintype St] [DecidableEq St] in
/-- Every variable has one label. -/
theorem den_total (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (ρ : R) (i : J₀) (S : Finset ℕ) (φ : ℕ → ℕ) (hφ : Set.InjOn φ S) :
    ∑ x ∈ S, den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) (φ x) ≤ 1 := by
  have hN : 0 < 20*u := by omega
  have nn := den_nn (T := T) hw hN hb h0 h1 hs (ok.k2 ρ i).1 (Z.β ρ i)
  rw [← sum_image (f := fun y => den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) y) hφ]
  have z : ∀ y, H ≤ y → den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) y = 0 := fun y hy => by unfold den; rw [if_neg (by omega)]
  have h2 : ∑ y ∈ S.image φ, den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) y ≤ ∑ y ∈ range H, den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) y := by
    rw [← sum_filter_add_sum_filter_not (S.image φ) (· < H), sum_eq_zero (s := (S.image φ).filter fun y => ¬ y < H) fun y hy => z y (not_lt.1 (mem_filter.1 hy).2), add_zero]
    exact sum_le_sum_of_subset_of_nonneg (fun y hy => mem_range.2 (mem_filter.1 hy).2) fun y _ _ => nn y
  refine h2.trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun y => den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) y) H, sum_congr rfl fun x _ => (bk_den hu hb hH hw ok h0 h1 hs ρ i x).symm]
  unfold pr
  rw [← mean_sum]
  have h3 : ∀ ω' : J₀ → Fin H, ∑ x, ch (ω' i = x) = 1 := fun ω' => by
    rw [sum_eq_single (ω' i) (fun x _ hx => ch_not fun h => hx h.symm) fun h => absurd (mem_univ _) h, ch_of rfl]
  simp only [h3, constant]

omit [Fintype E₀] [Fintype St] [DecidableEq St] in
include hu hb hH hw in
theorem cov_total (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) : ∑ x ∈ range (20*(u*b)), Z.cov (20*u) m θ w b T H (T+x) ≤ Z.nl := by
  unfold Bulk.cov Bulk.nl
  have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
  have t := den_total (m := m) hu hb hH hw ok h0 h1 hs
  rw [sum_add_distrib, sum_comm, sum_comm (s := range _)]
  push_cast
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ 1 fun o _ => t _ _ _ (fun x => T+x) fun x _ y _ h => by dsimp only at h; omega).trans_eq (by rw [card_univ, nsmul_eq_mul, mul_one])
  · refine (sum_le_card_nsmul _ _ 3 fun o _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul, mul_comm])
    rw [sum_add_distrib, sum_add_distrib]
    have a1 := t o.1.1 o.1.2 (range (20*(u*b))) (fun x => T+x) fun x _ y _ h => by dsimp only at h; omega
    have a2 := t o.1.1 o.1.2 (range (20*(u*b))) (fun x => H-(T+x)) fun x hx y hy h => by dsimp only at h; have := mem_range.1 hx; have := mem_range.1 hy; omega
    have a3 := t o.1.1 o.1.2 (range (20*(u*b))) (fun x => H-1-(T+x)) fun x hx y hy h => by dsimp only at h; have := mem_range.1 hx; have := mem_range.1 hy; omega
    linarith

theorem win_lab {x : ℕ} (hx : x < 20*(u*b)) : labOf (win14 hu hb) x = 14/(20*(u*b) : ℕ) := by
  unfold labOf win14
  rw [mean_sum]
  have h (j : Fin (0+13+1)) : mean (product fun _ : Fin (0+13+1) => un hu hb) (fun ω => ch ((ω j : ℕ) = x)) = 1/(20*(u*b) : ℕ) :=
    (mean_coord (fun _ => un hu hb) j fun a => ch ((a:ℕ) = x)).trans (un_at hu hb hx)
  rw [sum_congr rfl fun j _ => h j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

variable {P₀ P₁ : Law (Fin (20*(u*b)))} {X₀ X₁ : ℝ}

/-- What is left for the corrections of the strings. -/
def fl (Z : Bulk R J₀ E₀ St) (hu : 0 < u) (hb : 0 < b) (q L m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (T H : ℕ) (P₀ P₁ : Law (Fin (20*(u*b)))) (vl : ℕ → ℝ) (x : ℕ) : ℝ :=
  vl x - Z.cov (20*u) m θ w b T H (T+x) - Fintype.card Z.An * (labOf (zref hu hb q P₀ P₁) x - mean P₀ (fun a => ch ((a:ℕ) = x)) + L * labOf (win14 hu hb) x)

/-- Mean profile at a label block. -/
def ul (N : ℕ) (X₀ X₁ : ℝ) (j : ℕ) : ℝ := (uw N X₀ X₁ (2*j) + uw N X₀ X₁ (2*j+1))/2

theorem ul_mem (N : ℕ) (j : ℕ) : 0 ≤ ul N X₀ X₁ j ∧ ul N X₀ X₁ j ≤ 1 := by
  have a := uw_nn (N := N) (X₀ := X₀) (X₁ := X₁); have b := uw_le (N := N) (X₀ := X₀) (X₁ := X₁)
  unfold ul; constructor <;> linarith [a (2*j), a (2*j+1), b (2*j), b (2*j+1)]

theorem lb_ul (N m j : ℕ) : lb N m θ (baseW N X₀ X₁) 0 j = 2*(1 - ul N X₀ X₁ j)/tw N X₀ X₁ := by
  unfold lb ul; rw [if_pos rfl, baseW_uw, baseW_uw]; ring

theorem sum_ul (N : ℕ) : ∑ j ∈ range N, ul N X₀ X₁ j = (∑ k ∈ range (2*N), uw N X₀ X₁ k)/2 := by
  have h : ∀ n, ∑ k ∈ range (2*n), uw N X₀ X₁ k = ∑ j ∈ range n, (uw N X₀ X₁ (2*j) + uw N X₀ X₁ (2*j+1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih]; ring
  rw [h, sum_div]; rfl

/-- **What strings and fillers have to know about the main rows**: `cov` covering of the labels (`κ`: density in the middle), `near` nodes `nd` of the lengths (hub links included) in terms of the profile, `tot` their total. -/
structure Bulk.Fit (Z : Bulk R J₀ E₀ St) (nd : ℕ → ℝ) (u b m T H : ℕ) (θ X₀ X₁ A C τ e₃ κ e : ℝ) : Prop where
  cov : ∀ j < 20*u, ∀ r < b, Z.cov (20*u) m θ (baseW (20*u) X₀ X₁) b T H (T+(j*b+r)) ≤ κ*(1 - ul (20*u) X₀ X₁ j) + e ∧
    (0 < j ∨ 0 < r → κ*(1 - ul (20*u) X₀ X₁ j) - e ≤ Z.cov (20*u) m θ (baseW (20*u) X₀ X₁) b T H (T+(j*b+r)))
  near : ∀ D < 20*u, |nd D - (1 - uw (20*u) X₀ X₁ (20*u-1-D)) * (A + C*(2*D/(20*u : ℕ) - 1))| ≤ (1 - uw (20*u) X₀ X₁ (20*u-1-D)) * τ + e₃
  nn : ∀ D, 0 ≤ nd D
  far : ∀ D, 20*u ≤ D → nd D = 0
  tot : ∑ d ∈ Ico 1 (20*(u*b)), itp b nd d ≤ Fintype.card Z.Ed + b*X₁

/-- **Nodes of the lengths** with relative error `Θ` per tilted edge. -/
structure Bulk.Nod (Z : Bulk R J₀ E₀ St) (nd : ℕ → ℝ) (u b g : ℕ) (θ ω X₀ X₁ Θ Ξ : ℝ) : Prop where
  near : ∀ D < 20*u, |nd D - (1 - uw (20*u) X₀ X₁ (20*u-1-D)) * (2*Fintype.card Z.Ed/(tw (20*u) X₀ X₁*b) + g*θ/(tw (20*u) X₀ X₁*b)*(2*D/(20*u : ℕ) - 1))| ≤
    (1 - uw (20*u) X₀ X₁ (20*u-1-D)) * (g*Θ/(tw (20*u) X₀ X₁*b)) + g*ω*Ξ/b
  nn : ∀ D, 0 ≤ nd D
  far : ∀ D, 20*u ≤ D → nd D = 0
  tot : ∑ d ∈ Ico 1 (20*(u*b)), itp b nd d ≤ Fintype.card Z.Ed + b*X₁

include hu hH hb in
omit [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
/-- Covering of the labels from their balance. -/
theorem Bulk.LBal.cov {g : ℕ} (bal : Z.LBal g) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω)
    {κ e : ℝ} (hκ : κ = 2*Z.nl/(tw (20*u) X₀ X₁*b)) (he : (3*Z.nl*ω + 3*g*(B*(12*θ^2 + 4/(2*m+1)) + 19*ω) + Fintype.card (Z.V 1) * (8*B/(2*m+1)))/b ≤ e) (j : ℕ) (hj : j < 20*u) (r : ℕ) (hr : r < b) :
    Z.cov (20*u) m θ (baseW (20*u) X₀ X₁) b T H (T+(j*b+r)) ≤ κ*(1 - ul (20*u) X₀ X₁ j) + e ∧
      (0 < j ∨ 0 < r → κ*(1 - ul (20*u) X₀ X₁ j) - e ≤ Z.cov (20*u) m θ (baseW (20*u) X₀ X₁) b T H (T+(j*b+r))) := by
  have hN : 0 < 20*u := by omega
  have h2 := main_cover (O := Z.V 0) (G := Z.V 1) hw hN hb hH h0 h1 hs (fun o => Z.κ o.1.1 o.1.2) (fun o => Z.β o.1.1 o.1.2) (fun o => Z.κ o.1.1 o.1.2) (fun o => Z.β o.1.1 o.1.2)
    (fun o => ok.k2 _ _) (fun o => ok.k2 _ _) bal.b1 bal.b4 (P := 3*g) (by exact_mod_cast bal.le) hj hr
  dsimp only at h2
  rw [lb_ul] at h2
  have e1 : ((Fintype.card (Z.V 0) : ℝ) + 3*Fintype.card (Z.V 1)) = Z.nl := by unfold Bulk.nl; push_cast; ring
  rw [e1] at h2
  have e2 : (Z.nl:ℝ) * (2*(1 - ul (20*u) X₀ X₁ j)/tw (20*u) X₀ X₁) / b = κ*(1 - ul (20*u) X₀ X₁ j) := by rw [hκ, div_mul_eq_div_div]; ring
  rw [e2] at h2
  exact ⟨h2.1.trans (by linarith), fun h => (by linarith : _ ≤ _).trans (h2.2 h)⟩

omit [DecidableEq St] in
include hH in
/-- **Label balance.** `κ`: density of the main rows in the middle; `e`: error of `main_cover`; `p₁`: bound of the anchor law. -/
theorem lab_fit (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hX₀ : 0 < X₀) (hX : X₀ < X₁) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω)
    {κ e p₁ ζ v₀ s K : ℝ} (hκ : κ = 2*Z.nl/(tw (20*u) X₀ X₁*b)) {A C τ e₃ : ℝ} {nd : ℕ → ℝ} (fit : Z.Fit nd u b m T H θ X₀ X₁ A C τ e₃ κ e)
    (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁) (hK : 0 ≤ K) {vl : ℕ → ℝ} (hv : ∀ j < 20*u, ∀ r < b, 1 - v₀ - ζ * ul (20*u) X₀ X₁ j ≤ vl (j*b+r)) (hv1 : ∀ x, vl x ≤ 1)
    (hvs : (20*(u*b) : ℕ) - s ≤ ∑ x ∈ range (20*(u*b)), vl x)
    (hA : κ + v₀ + e + Fintype.card Z.An * (2*(q+12)/((40*u-1)*b) + p₁ + 14*L/(20*(u*b) : ℕ)) ≤ 1 + K)
    (hB : ζ + v₀ + e + Fintype.card Z.An * (2*(q+12)/((40*u-1)*b) + p₁ + 14*L/(20*(u*b) : ℕ)) ≤ 1 + K)
    (hC : 1 + e ≤ κ + Fintype.card Z.An * (14*L/(20*(u*b) : ℕ)) + K)
    (hD : Z.nl + Fintype.card Z.An * (q+13+14*L) + s + κ*b*(2*X₁+3)/2 + 1 ≤ (20*(u*b) : ℕ)) :
    (∀ x < 20*(u*b), -K ≤ fl Z hu hb q L m θ (baseW (20*u) X₀ X₁) T H P₀ P₁ vl x) ∧ 0 ≤ ∑ x ∈ range (20*(u*b)), min (fl Z hu hb q L m θ (baseW (20*u) X₀ X₁) T H P₀ P₁ vl x) K := by
  have hN : 0 < 20*u := by omega
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have S0 : (0:ℝ) ≤ Fintype.card Z.An := Nat.cast_nonneg _
  have W0 : 0 ≤ tw (20*u) X₀ X₁ := sum_nonneg fun _ _ => rawW_nn
  have κ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by positivity) (mul_nonneg W0 b0.le)
  have dm (x : ℕ) (hx : x < 20*(u*b)) : x/b < 20*u ∧ x%b < b ∧ x/b*b + x%b = x := ⟨(Nat.div_lt_iff_lt_mul hb).2 (by rwa [mul_assoc]), Nat.mod_lt _ hb, Nat.div_add_mod' x b⟩
  have str (x : ℕ) (hx : x < 20*(u*b)) : 14*L/((20*(u*b) : ℕ):ℝ) ≤ labOf (zref hu hb q P₀ P₁) x - mean P₀ (fun a => ch ((a:ℕ) = x)) + L * labOf (win14 hu hb) x ∧
      labOf (zref hu hb q P₀ P₁) x - mean P₀ (fun a => ch ((a:ℕ) = x)) + L * labOf (win14 hu hb) x ≤ 2*(q+12)/((40*u-1)*b) + p₁ + 14*L/(20*(u*b) : ℕ) := by
    obtain ⟨r1, r2⟩ := ref_lab hu hb (q := q) (P₀ := P₀) (P₁ := P₁) x
    have r3 := hp x
    have r4 : 0 ≤ mean P₁ (fun a => ch ((a:ℕ) = x)) := mean_nn _ fun _ => ch_nn _
    rw [win_lab hu hb hx, show (L:ℝ) * (14/(20*(u*b) : ℕ)) = 14*L/(20*(u*b) : ℕ) by ring]
    constructor <;> linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨d1, d2, d3⟩ := dm x hx
    have c1 := (fit.cov (x/b) d1 (x%b) d2).1
    have c2 := hv (x/b) d1 (x%b) d2
    rw [d3] at c1 c2
    have c3 := mul_le_mul_of_nonneg_left (str x hx).2 S0
    obtain ⟨p0, p1⟩ := ul_mem (X₀ := X₀) (X₁ := X₁) (20*u) (x/b)
    unfold fl
    generalize ul (20*u) X₀ X₁ (x/b) = π at *
    have k1 := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 p1)
    have k2 := mul_le_mul_of_nonneg_left hB p0
    linarith
  · -- excess over `K`
    have ex : ∀ x ∈ range (20*(u*b)), fl Z hu hb q L m θ (baseW (20*u) X₀ X₁) T H P₀ P₁ vl x - (κ * ul (20*u) X₀ X₁ (x/b) + if x = 0 then 1 else 0) ≤ min (fl Z hu hb q L m θ (baseW (20*u) X₀ X₁) T H P₀ P₁ vl x) K := fun x hx => by
      have hx' := mem_range.1 hx
      obtain ⟨p0, p1⟩ := ul_mem (X₀ := X₀) (X₁ := X₁) (20*u) (x/b)
      have k0 := mul_nonneg κ0 p0
      refine le_min (sub_le_self _ (add_nonneg k0 (by split_ifs <;> norm_num))) ?_
      have c3 := mul_le_mul_of_nonneg_left (str x hx').1 S0
      by_cases hx0 : x = 0
      · rw [if_pos hx0]
        have n0 : 0 ≤ Z.cov (20*u) m θ (baseW (20*u) X₀ X₁) b T H (T+x) := by
          have nn := fun {κ' : ℕ} (hκ' : κ' ≠ 3) (β : Bool) (y : ℕ) => den_nn (T := T) hw hN hb h0 h1 hs hκ' β y
          exact add_nonneg (sum_nonneg fun o _ => nn (ok.k2 _ _).1 _ _) (sum_nonneg fun o _ => add_nonneg (add_nonneg (nn (ok.k2 _ _).1 _ _) (nn (ok.k2 _ _).1 _ _)) (nn (ok.k2 _ _).1 _ _))
        have s0 : (0:ℝ) ≤ Fintype.card Z.An * (14*L/(20*(u*b) : ℕ)) := by positivity
        unfold fl; linarith [hv1 x]
      · rw [if_neg hx0, add_zero]
        obtain ⟨d1, d2, d3⟩ := dm x hx'
        have a1 : 0 < x/b ∨ 0 < x%b := by
          by_contra h
          rw [Nat.eq_zero_of_not_pos (not_or.1 h).1, Nat.eq_zero_of_not_pos (not_or.1 h).2, zero_mul] at d3; exact hx0 d3.symm
        have c1 := (fit.cov (x/b) d1 (x%b) d2).2 a1
        rw [d3] at c1
        unfold fl; linarith [hv1 x]
    refine le_trans ?_ (sum_le_sum ex)
    rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq' (range (20*(u*b))) 0 fun _ => (1:ℝ), if_pos (mem_range.2 (by have := Nat.mul_pos hu hb; omega)), ← mul_sum]
    have b1 : ∑ x ∈ range (20*(u*b)), ul (20*u) X₀ X₁ (x/b) = b * ∑ j ∈ range (20*u), ul (20*u) X₀ X₁ j := by
      have h2 : ∀ k, ∑ y ∈ range (k*b), ul (20*u) X₀ X₁ (y/b) = b * ∑ j ∈ range k, ul (20*u) X₀ X₁ j := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, sum_congr rfl fun r hr => (show ul (20*u) X₀ X₁ ((k*b+r)/b) = ul (20*u) X₀ X₁ k by rw [show (k*b+r)/b = k by rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (mem_range.1 hr), add_zero]]), sum_const, card_range, nsmul_eq_mul]; ring
      rw [← mul_assoc]; exact h2 _
    have b2 : κ * (b * ∑ j ∈ range (20*u), ul (20*u) X₀ X₁ j) ≤ κ*b*(2*X₁+3)/2 := by
      rw [sum_ul, ← mul_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (uw_sum hX₀ hX hN) (mul_nonneg κ0 b0.le)) two_pos.le
    have b3 : ∑ x ∈ range (20*(u*b)), (labOf (zref hu hb q P₀ P₁) x - mean P₀ (fun a => ch ((a:ℕ) = x)) + L * labOf (win14 hu hb) x) = q+13+14*L := by
      rw [sum_add_distrib, sum_sub_distrib, sum_labOf, ← mul_sum, sum_labOf, ← mean_sum]
      have : ∀ a : Fin (20*(u*b)), ∑ x ∈ range (20*(u*b)), ch ((a:ℕ) = x) = 1 := fun a => sum_ch a.2
      simp only [this, constant]; push_cast; ring
    have b4 : ∑ x ∈ range (20*(u*b)), fl Z hu hb q L m θ (baseW (20*u) X₀ X₁) T H P₀ P₁ vl x = ∑ x ∈ range (20*(u*b)), vl x - ∑ x ∈ range (20*(u*b)), Z.cov (20*u) m θ (baseW (20*u) X₀ X₁) b T H (T+x) - Fintype.card Z.An * (q+13+14*L) := by
      unfold fl; rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, b3]
    rw [b4, b1]
    linarith [cov_total (T := T) (m := m) hu hb hH hw ok h0 h1 hs]
end
end LargeTrees.LongChains
