import LargeTrees.LongChains.Deficits.FillerString
import LargeTrees.LongChains.Rows.StringCorrections

/-!
# Classes 3/4: strings fitted to the free slots

`S` strings with one segment and `L` windows each. `f` is what is left of the labels, `h` of the short lengths and the nodes `g` of the long lengths, after the reference loads of the strings have been subtracted.
Pointwise only `≥ -K` is needed, and in total `≥ 0`. **`strings_fit`**: then there are strings with the same ends that fit.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {u b : ℕ} (hu : 0 < u) (hb : 0 < b) {q : ℕ} {P₀ P₁ : Law (Fin (20*(u*b)))}

theorem strings_fit (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b))
    {C₀ S K G : ℝ} {L : ℕ} (L1 : 1 ≤ L) (hL : 36000*C₀ ≤ L) (hGq : G*b*(40*u-1) ≤ 2*(q+11)*S) (hGK : G ≤ K) (hS : 0 < S) (hK : 0 ≤ K) (hKS : 3*K*(20*(u*b : ℕ)) ≤ C₀*S) {f h g : ℕ → ℝ}
    (hf : ∀ x < 20*(u*b), -K ≤ f x) (f0 : 0 ≤ ∑ x ∈ range (20*(u*b)), min (f x) K) (hh : ∀ d ≤ 16*(u*b), -K ≤ h d) (hg : ∀ D, |g D| ≤ G) (gN : g (20*u) = 0)
    (h0 : 0 ≤ ∑ d ∈ range (16*(u*b)+1), min (h d) K + ∑ d ∈ Ico (16*(u*b)+1) (20*(u*b)), itp b g d) :
    ∃ (Z : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))),
      (∀ ω, Z.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) ∧ (∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω) ∧
      (∀ f : ℕ → ℝ, mean Z (fun ω => f (ω 0)) = mean P₀ fun a => f a) ∧ (∀ f : ℕ → ℝ, mean Z (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a) ∧
      (∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) ∧ (∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) ∧
      (∀ x < 20*(u*b), S * (labOf Z x + L * labOf F x) ≤ S * (labOf (zref hu hb q P₀ P₁) x + L * labOf (win14 hu hb) x) + f x) ∧
      (∀ d ≤ 16*(u*b), S * (lenOf Z d + L * lenOf F d) ≤ S * (lenOf (zref hu hb q P₀ P₁) d + L * lenOf (win14 hu hb) d) + h d) ∧
      ∀ d < 20*(u*b), 16*(u*b) < d → S * (lenOf Z d + L * lenOf F d) = S * (lenOf (zref hu hb q P₀ P₁) d + L * lenOf (win14 hu hb) d) + itp b g d := by
  have m0 : 0 < u*b := Nat.mul_pos hu hb
  have M0 : (0:ℝ) < 20*(u*b : ℕ) := by have : (0:ℝ) < (u*b : ℕ) := Nat.cast_pos.2 m0; linarith
  have k3 : 3*K/S ≤ C₀/(20*(u*b : ℕ)) := (div_le_div_iff₀ hS M0).2 hKS
  have k2 : 2*K/S ≤ C₀/(20*(u*b : ℕ)) := (div_le_div_of_nonneg_right (by linarith) hS.le).trans k3
  obtain ⟨a, s, s0, a1, a2, a3⟩ := corr_lab (M := 20*(u*b)) (by omega) hS hK hf f0
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hg 0)
  obtain ⟨t, τ, s', s1, t1, t2, t3, t4, t5, t6, t7, t8⟩ := corr_len hu hb hS hK hh (fun D => (hg D).trans hGK) gN h0
  obtain ⟨Z, F, z1, z2, z3, z4, z5, z6, z7, z8⟩ := exists_string hu hb q P₀ P₁ hP₀ hP₁ L1 hL (T := G/S) ((div_le_div_of_nonneg_right (by linarith) hS.le).trans k3)
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hS]; exact hGq) (fun x => (a1 x).trans k2) a2 (fun d => (t1 d).trans k3) t2
    (fun D => by rw [t8, abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right (hg D) hS.le) t4 t5
  refine ⟨Z, F, z1, z2, z3, z4, z5, z6, fun x hx => ?_, fun d hd => ?_, fun d hd hd' => ?_⟩
  · rw [z7 x hx, mul_add]; linarith [a3 x hx]
  · rw [z8 d (by omega), mul_add]; linarith [t6 d hd]
  · rw [z8 d hd, mul_add, t7 d hd']

end LargeTrees.LongChains
