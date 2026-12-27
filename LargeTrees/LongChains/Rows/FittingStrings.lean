import LargeTrees.LongChains.Lengths.ShortAndTotal
import LargeTrees.LongChains.Rows.StringsInFreeSlots

/-!
# Classes 3/4: strings that fit to the main rows

**`bulk_fit`**: under the numerical conditions `BalNum` there are strings (laws `Zs`, `F`) such that main rows and strings together stay below the budget `vl` of the labels and `vd` of the short lengths, and hit the target `tgn`
of the long lengths exactly.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- All numerical conditions of the balance. -/
structure BalNum (Z : Bulk R J₀ E₀ St) (u b q L g : ℕ) (θ X₀ X₁ A C τ e₃ α G κ e p₁ ζ v₀ s K ε ζ' v₁ s₁ C₀ : ℝ) : Prop where
  len : LenNum Z u b q L g θ X₀ X₁ A C τ e₃ α G
  κe : κ = 2*Z.nl/(tw (20*u) X₀ X₁*b)
  K0 : 0 ≤ K
  la : κ + v₀ + e + Fintype.card Z.An * (2*(q+12)/((40*u-1)*b) + p₁ + 14*L/(20*(u*b) : ℕ)) ≤ 1 + K
  lb : ζ + v₀ + e + Fintype.card Z.An * (2*(q+12)/((40*u-1)*b) + p₁ + 14*L/(20*(u*b) : ℕ)) ≤ 1 + K
  lc : 1 + e ≤ κ + Fintype.card Z.An * (14*L/(20*(u*b) : ℕ)) + K
  ld : Z.nl + Fintype.card Z.An * (q+13+14*L) + s + κ*b*(2*X₁+3)/2 + 1 ≤ (20*(u*b) : ℕ)
  ε0 : 0 ≤ ε
  ζ1 : ζ' ≤ 1
  na : A + C + τ + 2*α + (e₃ + 2*(α+C)*(X₁/(20*u : ℕ))) + ε ≤ 1
  nb : e₃ + 2*(α+C)*(X₁/(20*u : ℕ)) + ε + ζ' ≤ 1
  nc : 1 + τ + (e₃ + C*(2*X₁+3)/(20*u : ℕ) + 2*Fintype.card Z.An/((20*u : ℕ)*b)) ≤ 2*G + A + C
  nd : 1 + (e₃ + C*(2*X₁+3)/(20*u : ℕ) + 2*Fintype.card Z.An/((20*u : ℕ)*b)) ≤ 2*G + ζ'
  AC : C ≤ A
  se : A + C + τ + e₃ + 2*α + 2*Fintype.card Z.Ed/b^2 + Fintype.card Z.An * (2*(q+15)/((40*u-1)*b) + 2/(20*(u*b) : ℕ)) + v₁ ≤ 1 + K
  sf : 1 + τ + (e₃ + C*(2*X₁+3)/(20*u : ℕ) + 2*Fintype.card Z.An/((20*u : ℕ)*b)) ≤ A + C + K
  tg : Fintype.card Z.Ed + Fintype.card Z.An * (q+14*L+14) + 32*u*Fintype.card Z.Ed/b + s₁ + ε*(20*(u*b) : ℕ) + b*(3*X₁+4) + 1 ≤ (20*(u*b) : ℕ)
  GK : G ≤ K
  KS : 3*K*(20*(u*b : ℕ)) ≤ C₀*Fintype.card Z.An
  LC : 36000*C₀ ≤ L
  S0 : 0 < Fintype.card Z.An

variable {H u b T m q L g : ℕ} {θ B ω X₀ X₁ A C τ e₃ α G κ e p₁ ζ v₀ s K ε ζ' v₁ s₁ C₀ : ℝ} {Z : Bulk R J₀ E₀ St} {nd : ℕ → ℝ} {P₀ P₁ : Law (Fin (20*(u*b)))}

omit [DecidableEq St] in
/-- **Strings that fit.** -/
theorem bulk_fit (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (fit : Z.Fit nd u b m T H θ X₀ X₁ A C τ e₃ κ e) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω)
    (hX₀ : 0 < X₀) (hX : X₀ < X₁) (nu : BalNum Z u b q L g θ X₀ X₁ A C τ e₃ α G κ e p₁ ζ v₀ s K ε ζ' v₁ s₁ C₀) (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b))
    (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁) {vl vd : ℕ → ℝ} (hv : ∀ j < 20*u, ∀ r < b, 1 - v₀ - ζ * ul (20*u) X₀ X₁ j ≤ vl (j*b+r)) (hv1 : ∀ x, vl x ≤ 1) (hvs : (20*(u*b) : ℕ) - s ≤ ∑ x ∈ range (20*(u*b)), vl x)
    (hd : ∀ d, 1 ≤ d → d ≤ 16*(u*b) → 1 - v₁ ≤ vd d ∧ vd d ≤ 1) (hds : (16*(u*b) : ℕ) - s₁ ≤ ∑ d ∈ Ico 1 (16*(u*b)+1), vd d) :
    ∃ (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))),
      (∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) ∧ (∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω) ∧
      (∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a) ∧ (∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a) ∧
      (∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) ∧ (∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) ∧
      (∀ x < 20*(u*b), Z.cov (20*u) m θ (baseW (20*u) X₀ X₁) b T H (T+x) + Fintype.card Z.An * (labOf Zs x + L * labOf F x - mean P₀ fun a => ch ((a:ℕ) = x)) ≤ vl x) ∧
      (∀ d, 1 ≤ d → d ≤ 16*(u*b) → itp b nd d + 2*Fintype.card Z.Ed/b^2 + itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) ≤ vd d) ∧
      ∀ d < 20*(u*b), 16*(u*b) < d → itp b nd d + itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζ') d := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have S0 : (0:ℝ) < Fintype.card Z.An := by exact_mod_cast nu.S0
  obtain ⟨l1, l2⟩ := lab_fit (q := q) (L := L) (P₀ := P₀) (P₁ := P₁) hu hb hH ok h0 h1 hX₀ hX hw hs nu.κe fit hp nu.K0 hv hv1 hvs nu.la nu.lb nu.lc nu.ld
  have l3 := len_node hu hb fit h0 hX₀ hX nu.len nu.ε0 nu.na nu.nb nu.nc nu.nd
  have l4 := fun d (h : d ≤ 16*(u*b)) => len_short (P₀ := P₀) (P₁ := P₁) hu hb fit h0 hX₀ hX nu.len nu.K0 hd nu.se nu.sf h
  have l5 := len_total hu hb hH hw ok h0 h1 hs fit hX₀ hX nu.len.L1 hP₀ hP₁ nu.K0 nu.ε0 nu.ζ1 (fun d h => (l4 d h).2) hds nu.tg
  obtain ⟨Zs, F, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := strings_fit hu hb hP₀ hP₁ nu.len.L1 nu.LC (q := q) (G := G) (S := Fintype.card Z.An) (le_of_eq (by
    rw [nu.len.Ge]; have : (40*(u:ℝ)-1) ≠ 0 := by linarith
    field_simp; ring)) nu.GK S0 nu.K0 nu.KS l1 l2 (fun d h => (l4 d h).1) (fun D => (l3 D).1) ((l3 _).2 le_rfl) l5
  refine ⟨Zs, F, z1, z2, z3, z4, z5, z6, fun x hx => ?_, fun d d1 d2 => ?_, fun d d1 d2 => ?_⟩
  · have h2 := z7 x hx
    unfold fl at h2
    linarith
  · have h2 := z8 d d2
    unfold hl slen at h2
    rw [if_neg (by omega)] at h2
    linarith
  · have h2 := z9 d d1 d2
    have h3 : itp b (gl Z nd u b q L m θ (baseW (20*u) X₀ X₁) (tgn (20*u) X₀ X₁ ε ζ')) d = itp b (tgn (20*u) X₀ X₁ ε ζ') d - itp b nd d -
        itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d - Fintype.card Z.An * itp b (snod u b q L) d := by unfold itp gl; ring
    rw [h3, ← str_long (P₀ := P₀) (P₁ := P₁) hu hb hP₀ hP₁ d2 d1] at h2
    linarith
end LargeTrees.LongChains
