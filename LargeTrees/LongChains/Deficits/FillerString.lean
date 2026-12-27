import LargeTrees.LongChains.Deficits.FreshPaths
import LargeTrees.LongChains.Deficits.ZigzagFillers

/-!
# Classes 3/4: the filler string

A filler string is a chain of independent segments: one zigzag segment with central ends, then `L` fresh windows of 14 uniform labels.
**`exists_string`**: every zero-sum change of the label and length loads of size `C₀/M`, block-linear on the lengths `≥ 16ub`, is attained exactly
by segment laws with density at most `2`. The laws of the segment ends do not change, so the joining edges keep their loads. The capacity `C₀` is any
constant, at the price of long strings (`L ≥ 36000 C₀`, `q ≥ C₀`).
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset Function RandomTree.Colour
open scoped Classical

/-- Label and length loads of a law on label paths. -/
def labOf {r M : ℕ} (p : Law (Fin r → Fin M)) (x : ℕ) : ℝ := mean p fun ω => ∑ j, ch ((ω j : ℕ) = x)
def lenOf {r M : ℕ} (p : Law (Fin (r+1) → Fin M)) (d : ℕ) : ℝ := mean p fun ω => ∑ e : Fin r, ch (Nat.dist (ω e.castSucc) (ω e.succ) = d)

/-- Mixture of laws. -/
def mix {A : Type} [Fintype A] (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ → Law A) (h0 : ∀ k ∈ S, 0 ≤ w k) (h1 : ∑ k ∈ S, w k = 1) : Law A where
  mass a := ∑ k ∈ S, w k * (p k).mass a
  pos a := sum_nonneg fun k hk => mul_nonneg (h0 k hk) ((p k).pos a)
  total := by rw [sum_comm]; simp only [← mul_sum, (p _).total, mul_one, h1]

theorem mean_mix {A : Type} [Fintype A] {S : Finset ℕ} {w : ℕ → ℝ} {p : ℕ → Law A} {h0 : ∀ k ∈ S, 0 ≤ w k} {h1 : ∑ k ∈ S, w k = 1} (F : A → ℝ) :
    mean (mix S w p h0 h1) F = ∑ k ∈ S, w k * mean (p k) F := by
  unfold mean mix
  simp only [sum_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by ring

/-- A law with density `1+G`. -/
def dens {A : Type} [Fintype A] (p : Law A) (G : A → ℝ) (h : ∀ a, |G a| ≤ 1) (h0 : mean p G = 0) : Law A where
  mass a := p.mass a * (1 + G a)
  pos a := mul_nonneg (p.pos a) (by linarith [(abs_le.1 (h a)).1])
  total := by simp only [mul_add, mul_one, sum_add_distrib, p.total]; rw [show ∑ a, p.mass a * G a = 0 from h0, add_zero]

theorem mean_dens {A : Type} [Fintype A] {p : Law A} {G : A → ℝ} {h : ∀ a, |G a| ≤ 1} {h0 : mean p G = 0} (F : A → ℝ) :
    mean (dens p G h h0) F = mean p F + mean p fun a => G a * F a := by
  unfold mean dens
  rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring

theorem sum_ch {M a : ℕ} (h : a < M) : ∑ x ∈ range M, ch (a = x) = 1 := by
  rw [sum_eq_single a (fun x _ hx => ch_not fun h => hx h.symm) fun h' => absurd (mem_range.2 h) h', ch_of rfl]

theorem sum_labOf {r M : ℕ} (p : Law (Fin r → Fin M)) : ∑ x ∈ range M, labOf p x = r := by
  unfold labOf
  rw [← mean_sum]
  have h : ∀ ω : Fin r → Fin M, ∑ x ∈ range M, ∑ j, ch ((ω j : ℕ) = x) = r := fun ω => by
    rw [sum_comm, sum_congr rfl fun j _ => sum_ch (ω j).2]; simp
  simp only [h, constant]

theorem sum_lenOf {r M : ℕ} (p : Law (Fin (r+1) → Fin M)) : ∑ d ∈ range M, lenOf p d = r := by
  unfold lenOf
  rw [← mean_sum]
  have h : ∀ ω : Fin (r+1) → Fin M, ∑ d ∈ range M, ∑ e : Fin r, ch (Nat.dist (ω e.castSucc) (ω e.succ) = d) = r := fun ω => by
    rw [sum_comm, sum_congr rfl fun e _ => sum_ch (M := M) (by have := (ω e.castSucc).2; have := (ω e.succ).2; unfold Nat.dist; omega)]; simp
  simp only [h, constant]

section string
variable {u b : ℕ} (hu : 0 < u) (hb : 0 < b) (q : ℕ) (P₀ P₁ : Law (Fin (20*(u*b))))

theorem bases_total {u : ℕ} (hu : 0 < u) : ∑ _k ∈ range (2*(20*u)-1), 1/(40*(u:ℝ)-1) = 1 := by
  have u0 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have K0 : (0:ℝ) < 40*u-1 := by linarith
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast; field_simp; ring

/-- Reference law of the zigzag segment: all bases equally likely. -/
def zref : Law (Fin (q+13+1) → Fin (20*(u*b))) := mix (range (2*(20*u)-1)) (fun _ => 1/(40*u-1)) (fun k => product (zlaw hu hb q P₀ P₁ k))
  (fun _ _ => by have u0 : (1:ℝ) ≤ u := by exact_mod_cast hu
                 exact div_nonneg zero_le_one (by linarith)) (bases_total hu)

/-- Uniform label in `[0, 20ub)`. -/
def un : Law (Fin (20*(u*b))) := Place.unif _ (Nat.mul_pos (by norm_num) (Nat.mul_pos hu hb))

/-- Reference law of a fresh window. -/
def win14 : Law (Fin (0+13+1) → Fin (20*(u*b))) := product fun _ => un hu hb

set_option maxHeartbeats 1000000 in
/-- **The filler string.** -/
theorem exists_string (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b))
    {C₀ : ℝ} {L : ℕ} (L1 : 1 ≤ L) (hL : 36000*C₀ ≤ L) {T : ℝ} (hTC : T ≤ C₀/(20*(u*b : ℕ))) (hTq : T*b*(40*u-1) ≤ 2*(q+11)) {a t τ : ℕ → ℝ} (ha : ∀ x, |a x| ≤ C₀/(20*(u*b : ℕ))) (ha0 : ∑ x ∈ range (20*(u*b)), a x = 0)
    (ht : ∀ d, |t d| ≤ C₀/(20*(u*b : ℕ))) (ht0 : ∑ d ∈ range (20*(u*b)), t d = 0) (hτ : ∀ D, |τ D| ≤ T) (hN : τ (20*u) = 0)
    (hl : ∀ D r, 16*(u*b) < D*b+r → D < 20*u → r < b → t (D*b+r) = (τ D * (b-r) + τ (D+1) * r) / b) :
    ∃ (Z : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))),
      (∀ ω, Z.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) ∧ (∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω) ∧
      (∀ f : ℕ → ℝ, mean Z (fun ω => f (ω 0)) = mean P₀ fun a => f a) ∧ (∀ f : ℕ → ℝ, mean Z (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a) ∧
      (∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) ∧ (∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) ∧
      (∀ x < 20*(u*b), labOf Z x + L * labOf F x = labOf (zref hu hb q P₀ P₁) x + L * labOf (win14 hu hb) x + a x) ∧
      ∀ d < 20*(u*b), lenOf Z d + L * lenOf F d = lenOf (zref hu hb q P₀ P₁) d + L * lenOf (win14 hu hb) d + t d := by
  have hub := Nat.mul_pos hu hb
  have M0 : (0:ℝ) < 20*(u*b : ℕ) := by positivity
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have u0 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have l0 : (0:ℝ) < L := by exact_mod_cast L1
  have K0 : (0:ℝ) < 40*u-1 := by linarith
  have c0 : 0 ≤ C₀ := by have := (abs_nonneg _).trans (ha 0); rwa [le_div_iff₀ M0, zero_mul] at this
  -- the zigzag segment
  have T0 : 0 ≤ T := (abs_nonneg _).trans (hτ 0)
  obtain ⟨δ, d1, d2, d3, d4, d5⟩ := zig_corr hu hb q P₀ P₁ hP₀ hP₁ (τ := τ) (T := T) hτ hN
  have hδ1 : ∀ k, |δ k| ≤ 1/(40*u-1) := fun k => (d1 k).trans (by
    rw [div_le_div_iff₀ (by positivity) K0]; linarith)
  have hw1 : ∑ k ∈ range (2*(20*u)-1), (1/(40*(u:ℝ)-1) + δ k) = 1 := by rw [sum_add_distrib, d2, add_zero]; exact bases_total hu
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = mix (range (2*(20*u)-1)) (fun k => 1/(40*u-1) + δ k) (fun k => product (zlaw hu hb q P₀ P₁ k))
    (fun k _ => by linarith [(abs_le.1 (hδ1 k)).1]) hw1 := ⟨_, rfl⟩
  have mZ : ∀ F : (Fin (q+13+1) → Fin (20*(u*b))) → ℝ, mean Z F = mean (zref hu hb q P₀ P₁) F + ∑ k ∈ range (2*(20*u)-1), δ k * mean (product (zlaw hu hb q P₀ P₁ k)) F := fun F => by
    rw [hZ, zref, mean_mix, mean_mix, ← sum_add_distrib]; exact sum_congr rfl fun k _ => add_mul _ _ _
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun x => ∑ k ∈ range (2*(20*u)-1), δ k * labZ hu hb q P₀ P₁ k x := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, C = fun d => ∑ k ∈ range (2*(20*u)-1), δ k * lenZ hu hb q P₀ P₁ k d := ⟨_, rfl⟩
  have A1 : ∀ x, labOf Z x = labOf (zref hu hb q P₀ P₁) x + A x := fun x => by rw [hA]; exact mZ _
  have C1 : ∀ x, lenOf Z x = lenOf (zref hu hb q P₀ P₁) x + C x := fun x => by rw [hC]; exact mZ _
  have A0 : ∑ x ∈ range (20*(u*b)), A x = 0 := by
    have h1 := sum_labOf Z
    rw [sum_congr rfl fun x _ => A1 x, sum_add_distrib, sum_labOf] at h1; linarith
  have C0 : ∑ x ∈ range (20*(u*b)), C x = 0 := by
    have h1 := sum_lenOf Z
    rw [sum_congr rfl fun x _ => C1 x, sum_add_distrib, sum_lenOf] at h1; linarith
  -- the fresh windows
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ → ℝ, a' = fun x => (a x - A x)/L := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℝ, t' = fun x => (t x - C x)/L := ⟨_, rfl⟩
  have res : ∀ {x y : ℝ}, |x| ≤ C₀/(20*(u*b : ℕ)) → |y| ≤ 2*T → |(x - y)/L| ≤ (3*C₀/L)/(20*(u*b : ℕ)) := fun {x y} hx hy => by
    rw [abs_div, abs_of_pos l0, div_le_iff₀ l0]
    have h2 : (3*C₀/L)/(20*((u*b : ℕ):ℝ))*L = C₀/(20*(u*b : ℕ)) + 2*(C₀/(20*(u*b : ℕ))) := by field_simp; ring
    rw [h2]; exact (abs_sub _ _).trans (add_le_add hx (hy.trans (by linarith)))
  have tz : ∀ d, 16*(u*b) < d → d < 20*(u*b) → t' d = 0 := fun d h1 h2 => by
    have e : d = d/b*b + d%b := (Nat.div_add_mod' d b).symm
    have h3 : 16*u ≤ d/b := (Nat.le_div_iff_mul_le hb).2 (by rw [mul_assoc]; exact h1.le)
    have h4 : d/b < 20*u := (Nat.div_lt_iff_lt_mul hb).2 (by rw [mul_assoc]; exact h2)
    have h5 := hl (d/b) (d%b) (by rw [← e]; exact h1) h4 (Nat.mod_lt d hb)
    have h6 := d5 (d/b) (d%b) h3 h4 (Nat.mod_lt d hb)
    rw [← e] at h5 h6
    have h7 : C d = (τ (d/b) * (b - (d%b : ℕ)) + τ (d/b+1) * (d%b : ℕ)) / b := by rw [hC]; exact h6
    rw [ht']; show (t d - C d)/L = 0
    rw [h5, h7, sub_self, zero_div]
  have t0 : ∑ d ∈ range (16*(u*b)+1), t' d = 0 := by
    have h1 : ∑ d ∈ range (20*(u*b)), t' d = 0 := by rw [ht', ← sum_div, sum_sub_distrib, ht0, C0]; simp
    rw [← h1]
    exact sum_subset (range_mono (by omega)) fun d hd hd' => tz d (by rw [mem_range] at hd'; omega) (mem_range.1 hd)
  have a0 : ∑ x ∈ range (20*(u*b)), a' x = 0 := by rw [ha', ← sum_div, sum_sub_distrib, ha0, A0]; simp
  obtain ⟨G, g1, g0, g2, g3⟩ := fresh_corr (q := 0) (Nat.mul_pos (by norm_num) hub) (fun _ => un hu hb) (fun _ _ _ => rfl) (a := a') (t := t') (ε := 3*C₀/L)
    (fun x => by rw [ha']; exact res (ha x) (by rw [hA]; exact d3 x)) a0 (fun x => by rw [ht']; exact res (ht x) (by rw [hC]; exact d4 x)) t0
  have hG : ∀ ω, |G ω| ≤ 1 := fun ω => (g1 ω).trans (by rw [show 12000*(3*C₀/L) = 36000*C₀/L by ring, div_le_one l0]; exact hL)
  have G0 : mean (win14 hu hb) G = 0 := by
    have h1 := g2 fun _ => 1
    simp only [mul_one, a0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : mean (product fun _ => un hu hb) (fun ω => ((0+14 : ℕ):ℝ) * G ω) = 0 := by rw [← h1]; exact congrArg _ (funext fun ω => mul_comm _ _)
    rw [RandomTree.Colour.mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have ends : ∀ (i : Fin (0+13+1)), i ∉ univ.filter (fun j : Fin (0+14) => 2 ≤ j.1 ∧ j.1 ≤ 11) → ∀ f : ℕ → ℝ, mean (dens (win14 hu hb) G hG G0) (fun ω => f (ω i)) = mean (un hu hb) fun a => f a := fun i hi f => by
    rw [mean_dens]
    have h1 : mean (win14 hu hb) (fun ω => G ω * f (ω i)) = 0 :=
      mean_zero (fun _ => un hu hb) g0 (b := {i}) (fun x y h => by rw [h i (mem_singleton_self i)]) (disjoint_singleton_right.2 hi) G0
    rw [h1, add_zero]; exact mean_coord (fun _ => un hu hb) i fun a => f a
  have zend : ∀ (i : Fin (q+13+1)) (P : Law (Fin (20*(u*b)))), (∀ k, zlaw hu hb q P₀ P₁ k i = P) → ∀ f : ℕ → ℝ, mean Z (fun ω => f (ω i)) = mean P fun a => f a := fun i P hP f => by
    have h1 : ∀ k, mean (product (zlaw hu hb q P₀ P₁ k)) (fun ω => f (ω i)) = mean P fun a => f a := fun k => by
      rw [mean_coord (zlaw hu hb q P₀ P₁ k) i fun a => f a, hP]
    rw [hZ, mean_mix, sum_congr rfl fun k _ => by rw [h1 k], ← sum_mul, hw1, one_mul]
  refine ⟨Z, dens (win14 hu hb) G hG G0, fun ω => ?_, fun ω => ?_, zend 0 P₀ fun k => if_pos rfl, zend (Fin.last _) P₁ fun k => ?_,
    ends 0 (by simp), ends (Fin.last _) (fun h => absurd (mem_filter.1 h).2.2 (by decide)), fun x hx => ?_, fun d hd => ?_⟩
  · rw [hZ]
    show ∑ k ∈ range (2*(20*u)-1), (1/(40*(u:ℝ)-1) + δ k) * (product (zlaw hu hb q P₀ P₁ k)).mass ω ≤ 2 * ∑ k ∈ range (2*(20*u)-1), 1/(40*(u:ℝ)-1) * (product (zlaw hu hb q P₀ P₁ k)).mass ω
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (show 1/(40*(u:ℝ)-1) + δ k ≤ 2*(1/(40*u-1)) by linarith [(abs_le.1 (hδ1 k)).2]) ((product (zlaw hu hb q P₀ P₁ k)).pos ω)
    rw [mul_assoc] at h1; exact h1
  · show (win14 hu hb).mass ω * (1 + G ω) ≤ _
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hG ω)).2]) ((win14 hu hb).pos ω)
  · unfold zlaw; rw [if_neg (by simp), if_pos (by simp)]
  · have h1 := g2 fun y => ch (y = x)
    have h2 : ∑ y ∈ range (20*(u*b)), a' y * ch (y = x) = a' x := by
      rw [sum_eq_single x (fun y _ hy => by rw [ch_not hy, mul_zero]) fun h => absurd (mem_range.2 hx) h, ch_of rfl, mul_one]
    rw [h2] at h1
    have h3 : labOf (dens (win14 hu hb) G hG G0) x = labOf (win14 hu hb) x + a' x := by rw [← h1]; exact mean_dens _
    rw [h3, A1, ha']; field_simp; ring
  · have h1 := g3 fun y => ch (y = d)
    have h2 : ∑ y ∈ range (16*(u*b)+1), t' y * ch (y = d) = t' d := by
      by_cases hd' : d < 16*(u*b)+1
      · rw [sum_eq_single d (fun y _ hy => by rw [ch_not hy, mul_zero]) fun h => absurd (mem_range.2 hd') h, ch_of rfl, mul_one]
      · rw [tz d (by omega) hd]
        exact sum_eq_zero fun y hy => by rw [ch_not (by rw [mem_range] at hy; omega), mul_zero]
    rw [h2] at h1
    have h3 : lenOf (dens (win14 hu hb) G hG G0) d = lenOf (win14 hu hb) d + t' d := by rw [← h1]; exact mean_dens _
    rw [h3, C1, ht']; field_simp; ring

end string
end LargeTrees.LongChains
