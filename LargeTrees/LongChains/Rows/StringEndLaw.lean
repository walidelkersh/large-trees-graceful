import LargeTrees.LongChains.Colouring.Palette

/-!
# Classes 3/4: the law of the ends of the strings (constants)

`cenL`: uniform on `[9ub, 11ub]`. **`cen_ok`**: its hypotheses in `stage` and `stage_caps` (`hP₀`, `hp`, `hE`) and in `FamNum` (`m0`, `m1`), if `5a + p₀ ≤ 10q'` for the share `a` of strings.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion

def cenS (u b : ℕ) : Finset (Fin (20*(u*b))) := univ.filter fun a => 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)

theorem cenS_card {u b : ℕ} (hu : 0 < u) (hb : 0 < b) : 2*(u*b) + 1 ≤ (cenS u b).card := by
  have h0 := Nat.mul_pos hu hb
  have h1 : Icc (9*(u*b)) (11*(u*b)) ⊆ (cenS u b).image Fin.val := fun x hx => by
    have h2 := mem_Icc.1 hx
    exact mem_image.2 ⟨⟨x, by omega⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩
  have h3 := (card_le_card h1).trans card_image_le
  rw [Nat.card_Icc] at h3; omega

def cenL {u b : ℕ} (hu : 0 < u) (hb : 0 < b) : Law (Fin (20*(u*b))) where
  mass a := if a ∈ cenS u b then 1/((cenS u b).card : ℝ) else 0
  pos a := by split_ifs <;> positivity
  total := by
    have h : ((cenS u b).card : ℝ) ≠ 0 := by have := cenS_card hu hb; exact_mod_cast (by omega : (cenS u b).card ≠ 0)
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div, div_self h]

/-- A central set of `H` places has at most `H/10 + 1` elements. -/
theorem central_le (H : ℕ) : 10*(centralSet H).card ≤ H + 10 := by
  have h1 : (centralSet H).image Fin.val ⊆ Icc ((45*H+99)/100) (55*H/100) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have h2 := (mem_filter.1 hy).2
    exact mem_Icc.2 (by omega)
  have h3 := card_le_card h1
  rw [card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h3; omega

theorem mean_at_le {A : ℕ} {p : Law (Fin A)} {m : ℝ} (m0 : 0 ≤ m) (h : ∀ a, p.mass a ≤ m) (y : ℕ) : RandomTree.Colour.mean p (fun a => ch ((a:ℕ) = y)) ≤ m := by
  by_cases hy : y < A
  · refine le_trans (le_of_eq ?_) (h ⟨y, hy⟩)
    rw [← mean_ch p ⟨y, hy⟩]
    unfold RandomTree.Colour.mean
    exact sum_congr rfl fun a _ => by simp only [Fin.ext_iff]
  · refine le_trans (le_of_eq ?_) m0
    unfold RandomTree.Colour.mean
    exact sum_eq_zero fun a _ => by
      show p.mass a * ch ((a:ℕ) = y) = 0
      rw [ch_not (by have := a.2; omega), mul_zero]

theorem cen_ok {u b T H : ℕ} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) {q' p₀ a An : ℝ} (hq : 0 < q') (p0 : 0 ≤ p₀) (a0 : 0 ≤ a) (hA : An = a*(20*u*b)) (h : 5*a + p₀ ≤ 10*q') :
    (∀ x, (cenL hu hb).mass x ≠ 0 → 9*(u*b) ≤ x.1 ∧ x.1 ≤ 11*(u*b)) ∧ (∀ x, (cenL hu hb).mass x ≤ 1/b) ∧ (∀ x : ℕ, RandomTree.Colour.mean (cenL hu hb) (fun a => ch ((a:ℕ) = x)) ≤ 1/(2*(u*b)+1)) ∧ (1/(2*(u*b)+1) : ℝ)*(20*u*b) ≤ 10 ∧
      ∀ x : Fin H, T + 9*(u*b) ≤ x.1 → x.1 ≤ T + 11*(u*b) → An * RandomTree.Colour.mean (cenL hu hb) (fun a => ch ((a:ℕ) = x-T)) + p₀ ≤ uProb q' x := by
  have P1 : (1:ℝ) ≤ u*b := by exact_mod_cast Nat.mul_pos hu hb
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have c1 : (2*(u*b)+1 : ℝ) ≤ (cenS u b).card := by exact_mod_cast cenS_card hu hb
  have Q0 : (0:ℝ) < 2*(u*b)+1 := by linarith only [P1]
  have ms : ∀ x, (cenL hu hb).mass x ≤ 1/(2*(u*b)+1) := fun x => by
    show (if x ∈ cenS u b then 1/((cenS u b).card : ℝ) else 0) ≤ _
    split_ifs
    · exact one_div_le_one_div_of_le Q0 c1
    · positivity
  have mn := fun y => mean_at_le (p := cenL hu hb) (by positivity : (0:ℝ) ≤ 1/(2*(u*b)+1)) ms y
  refine ⟨fun x hx => ?_, fun x => (ms x).trans (one_div_le_one_div_of_le b0 (by nlinarith only [u1, b0])), mn, ?_, fun x x1 x2 => ?_⟩
  · by_contra h1
    exact hx (if_neg (show ¬ x ∈ cenS u b from fun h2 => h1 (mem_filter.1 h2).2))
  · rw [one_div, inv_mul_le_iff₀ Q0]; linarith only [P1]
  · have hx : x ∈ centralSet H := mem_filter.2 ⟨mem_univ _, by rw [mul_assoc] at hH; omega⟩
    have C0 : (0:ℝ) < (centralSet H).card := by exact_mod_cast card_pos.2 ⟨x, hx⟩
    have C1 : 10*((centralSet H).card : ℝ) ≤ H + 10 := by exact_mod_cast central_le H
    have H1 : 20*((u:ℝ)*b) ≤ H := by exact_mod_cast (by rw [mul_assoc] at hH; omega : 20*(u*b) ≤ H)
    have A0 : 0 ≤ An := by rw [hA]; positivity
    refine (add_le_add_right (mul_le_mul_of_nonneg_left (mn _) A0) _).trans ?_
    rw [uProb, if_pos hx, le_div_iff₀ C0]
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = u*b := ⟨_, rfl⟩
    rw [hA, show a*(20*u*b) = 20*a*(u*b) by ring, ← hP, mul_one_div]
    rw [← hP] at P1 H1 Q0
    obtain ⟨y, hy⟩ : ∃ y, y = 20*a*P/(2*P+1) + p₀ := ⟨_, rfl⟩
    have y1 : y*(2*P+1) ≤ 40*q'*P := by
      have h1 : y*(2*P+1) = 20*a*P + p₀*(2*P+1) := by rw [hy, add_mul, div_mul_cancel₀ _ Q0.ne']
      have h2 := mul_le_mul_of_nonneg_right h (by linarith only [P1] : 0 ≤ 4*P)
      have h3 := mul_nonneg p0 (by linarith only [P1] : 0 ≤ 2*P-1)
      rw [h1]; linarith only [h2, h3]
    have y2 : y ≤ 20*q' := by
      refine not_lt.1 fun h1 => ?_
      have h2 := mul_lt_mul_of_pos_right h1 Q0
      linarith only [h2, y1, hq]
    have y0 : 0 ≤ y := by rw [hy]; positivity
    rw [← hy]
    have h1 := mul_le_mul_of_nonneg_left C1 y0
    have h2 := mul_le_mul_of_nonneg_right y2 (by linarith only [H1] : (0:ℝ) ≤ H - 20*P)
    linarith only [h1, h2, y1]

end LargeTrees.LongChains
