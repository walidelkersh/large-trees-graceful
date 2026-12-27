import LargeTrees.LongChains.Labelling.LabelBalance
import LargeTrees.LongChains.Lengths.LocalLoads

/-!
# Classes 3/4: sums over all lengths, and nodes of the main edges

`itp_sum`, `cnl_sum`, `lq_total`: totals over the lengths. **`mnod_sum`**, **`anod_sum`**: the main edges and the anchors use at most their number of lengths. **`mnod_near`**: the nodes of the main edges in terms of the profile;
**`str_long`**: long lengths of the strings are linear on blocks.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

theorem itp_le_at {b : ℕ} {g g' : ℕ → ℝ} {d : ℕ} (hb : 0 < b) (h1 : g (d/b) ≤ g' (d/b)) (h2 : g (d/b+1) ≤ g' (d/b+1)) : itp b g d ≤ itp b g' d := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have h3 : ((d%b : ℕ):ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt d hb).le
  unfold itp
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right h1 (by linarith)) (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))) b0.le

theorem itp_lin {b : ℕ} (hb : 0 < b) (c c' : ℝ) (d : ℕ) : itp b (fun D => c + c' * D) d = c + c' * (d/b) := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h : (d:ℝ) = (d/b : ℕ) * b + (d%b : ℕ) := by exact_mod_cast (Nat.div_add_mod' d b).symm
  unfold itp
  rw [h]; push_cast; field_simp; ring

theorem itp_blk {b : ℕ} (hb : 0 < b) (G : ℕ → ℝ) (D : ℕ) : ∑ r ∈ range b, itp b G (D*b+r) = G D * (b+1)/2 + G (D+1) * (b-1)/2 := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [sum_congr rfl fun r hr => itp_eq G (mem_range.1 hr), ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have h : ∀ n : ℕ, ∑ r ∈ range n, (r:ℝ) = n*(n-1)/2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h]; field_simp; ring

/-- Total of an interpolation over the lengths `1 ≤ d < N b`. -/
theorem itp_sum {b N : ℕ} (hb : 0 < b) (hN : 0 < N) {G : ℕ → ℝ} (h0 : ∀ D, 0 ≤ G D) : ∑ d ∈ Ico 1 (N*b), itp b G d ≤ b * (∑ D ∈ Ico 1 N, G D + G 0/2 + G N/2) := by
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have full : ∀ k, ∑ d ∈ range (k*b), itp b G d = ∑ D ∈ range k, (G D * (b+1)/2 + G (D+1) * (b-1)/2) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, itp_blk hb]
  have h1 : ∑ d ∈ Ico 1 (N*b), itp b G d = ∑ d ∈ range (N*b), itp b G d - G 0 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.mul_pos hN hb)]
    have : itp b G 0 = G 0 := by have := itp_eq G (D := 0) (r := 0) hb; rw [zero_mul, zero_add] at this; rw [this]; push_cast; field_simp
    rw [this]; ring
  have h2 : ∑ D ∈ range N, G D = G 0 + ∑ D ∈ Ico 1 N, G D := by rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN]
  have h3 : ∑ D ∈ range N, G (D+1) = ∑ D ∈ Ico 1 N, G D + G N := by
    rw [← sum_Ico_succ_top (by omega : 1 ≤ N), sum_Ico_eq_sum_range]; exact sum_congr (by simp) fun D _ => by rw [add_comm]
  rw [h1, full, sum_add_distrib]
  simp only [mul_div_assoc]
  rw [← sum_mul, ← sum_mul, h2, h3]
  nlinarith [h0 0, h0 N]

/-- Total of the lengths of an edge to a uniform label. -/
theorem cnl_sum {M : ℕ} {π : ℕ → ℝ} (h0 : ∀ y, 0 ≤ π y) : ∑ d ∈ Ico 1 M, cnl M π d ≤ ∑ y ∈ range M, π y := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  unfold cnl
  rw [← sum_div, div_le_iff₀ M0, sum_mul]
  have h1 : ∀ d ∈ Ico 1 M, ∑ y ∈ range (M-d), π y + ∑ y ∈ Ico d M, π y = ∑ y ∈ range M, π y * (ch (y < M-d) + ch (d ≤ y)) := fun d hd => by
    simp only [mul_add]
    rw [sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [show range (M-d) = (range M).filter fun y => y < M-d from ext fun y => by rw [mem_filter, mem_range, mem_range]; omega, sum_filter]
      exact sum_congr rfl fun y _ => by unfold ch; split_ifs <;> simp
    · rw [show Ico d M = (range M).filter fun y => d ≤ y from ext fun y => by rw [mem_filter, mem_range, mem_Ico]; omega, sum_filter]
      exact sum_congr rfl fun y _ => by unfold ch; split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_le_sum fun y hy => ?_
  rw [← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (h0 y)
  rw [card_ch, card_ch, ← Nat.cast_add]
  have hy' := mem_range.1 hy
  have a1 : ((Ico 1 M).filter fun d => y < M-d) ⊆ Ico 1 (M-y) := fun d hd => by have := mem_filter.1 hd; have := mem_Ico.1 this.1; rw [mem_Ico]; omega
  have a2 : ((Ico 1 M).filter fun d => d ≤ y) ⊆ Ico 1 (y+1) := fun d hd => by have := mem_filter.1 hd; have := mem_Ico.1 this.1; rw [mem_Ico]; omega
  have a3 := card_le_card a1; have a4 := card_le_card a2
  rw [Nat.card_Ico] at a3 a4
  exact_mod_cast (by omega : _ + _ ≤ M)

theorem lq_total {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ : ℕ} (hκ : κ ≠ 3) :
    ∑ D ∈ Ico 1 N, lq N m θ w κ D + lq N m θ w κ 0/2 ≤ 1 := by
  have e (D : ℕ) (hD : D < N) := lenP_eq hw hN h0 h1 hs () zero_le_one hκ hD
  rw [← e 0 hN, sum_congr rfl fun D hD => (e D (mem_Ico.1 hD).2).symm]
  have d0 : dbl 0 = 2 := by simp [dbl]
  have d1 (D : ℕ) (hD : 1 ≤ D) : dbl D = 1 := by unfold dbl; rw [if_neg (by omega)]
  unfold lenP
  rw [d0, mul_div_right_comm, div_self two_ne_zero, one_mul, sum_congr rfl fun D hD => by rw [d1 D (mem_Ico.1 hD).1, one_mul], ← mean_sum, ← add]
  refine (mono _ (g := fun _ => 1) fun z => ?_).trans_eq (constant _ _)
  dsimp only
  generalize mdif N m θ κ ((0 + z.1.2) % 2) z.1.1 (z.2.1 ()) (z.2.2 ()) = x
  have h2 : ∑ D ∈ Ico 1 N, ch (x = D) + ch (x = 0) = ∑ D ∈ range N, ch (x = D) := by rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, add_comm]
  rw [h2, card_ch]
  have h3 : ((range N).filter fun D => x = D).card ≤ 1 := card_le_one.2 fun a ha a' ha' => (mem_filter.1 ha).2.symm.trans (mem_filter.1 ha').2
  exact_mod_cast h3

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
section
variable {H u b T m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H)

include hu hb in
omit [Fintype St] [DecidableEq St] in
theorem mnod_sum (hw : BaseW (20*u) w) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (nn : ∀ D, 0 ≤ Z.mnod m θ w u b D) :
    ∑ d ∈ Ico 1 (20*(u*b)), itp b (Z.mnod m θ w u b) d ≤ Fintype.card Z.Ed := by
  have hN : 0 < 20*u := by omega
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← mul_assoc]
  refine (itp_sum hb hN nn).trans ?_
  have e1 : Z.mnod m θ w u b (20*u) = 0 := by unfold Bulk.mnod; rw [if_neg (lt_irrefl _)]
  have e2 (D : ℕ) (hD : D < 20*u) : Z.mnod m θ w u b D = (∑ e : Z.Ed, lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D) / b := by unfold Bulk.mnod; rw [if_pos hD]
  rw [e1, zero_div, add_zero, e2 0 hN, sum_congr rfl fun D hD => e2 D (mem_Ico.1 hD).2, ← sum_div, sum_comm]
  have e3 : (b:ℝ) * ((∑ e : Z.Ed, ∑ D ∈ Ico 1 (20*u), lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D) / b + (∑ e : Z.Ed, lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) 0) / b / 2) =
      ∑ e : Z.Ed, (∑ D ∈ Ico 1 (20*u), lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) D + lq (20*u) m θ w (Z.κ e.1.1.1 e.1.2.1.1) 0/2) := by
    rw [sum_add_distrib, ← sum_div]; field_simp; ring
  rw [e3]
  exact (sum_le_card_nsmul _ _ 1 fun e _ => lq_total hw hN h0 h1 hs (ok.k2 _ _).1).trans_eq (by rw [card_univ, nsmul_eq_mul, mul_one])

omit [Fintype E₀] [DecidableEq St] in
include hu hb hH in
theorem anod_sum (hw : BaseW (20*u) w) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) :
    ∑ d ∈ Ico 1 (20*(u*b)), itp b (Z.anod m θ w u b) d ≤ Fintype.card Z.An := by
  have hN : 0 < 20*u := by omega
  have h2 : ∀ d ∈ Ico 1 (20*(u*b)), itp b (Z.anod m θ w u b) d = cnl (20*(u*b)) (fun y => ∑ a : Z.An, den (20*u) m θ w b T (Z.κ a.1.1.1 a.1.2) (Z.β a.1.1.1 a.1.2) (T+y)) d := fun d hd => by
    have h3 := cnl_block (N := 20*u) hb (π := fun y => ∑ a : Z.An, den (20*u) m θ w b T (Z.κ a.1.1.1 a.1.2) (Z.β a.1.1.1 a.1.2) (T+y)) (c := Z.adn m θ w u b)
      (fun j hj r hr => sum_congr rfl fun a _ => by rw [den_at hb _ _ hj hr, ok.an _ _ _ a.2]) (d := d) (by have := (mem_Ico.1 hd).2; rw [mul_assoc]; omega)
    rw [← mul_assoc]; exact h3.symm
  rw [sum_congr rfl h2]
  refine (cnl_sum fun y => sum_nonneg fun a _ => den_nn hw hN hb h0 h1 hs (ok.k2 _ _).1 _ _).trans ?_
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ 1 fun a _ => den_total hu hb hH hw ok h0 h1 hs _ _ _ (fun x => T+x) fun x _ y _ h => by dsimp only at h; omega).trans_eq (by rw [card_univ, nsmul_eq_mul, mul_one])

variable {X₀ X₁ : ℝ}

/-- Relative error of the nodes per tilted packet (Class 3). -/
def tlE (u m : ℕ) (θ : ℝ) : ℝ := 66*θ^2 + 34*θ*(2*m+1)/(20*u : ℕ) + 400/(2*m+1)
theorem tlE_nn (u m : ℕ) (h0 : 0 ≤ θ) : 0 ≤ tlE u m θ := by unfold tlE; positivity

omit [Fintype St] [DecidableEq St] in
/-- **Nodes of the main edges** in terms of the profile `π`. -/
theorem mnod_near (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (hu : 0 < u) (hb : 0 < b) {g : ℕ} (bal : Z.Bal g) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω) {A C τ e₃ Θ : ℝ}
    (hΘ : Θ = tlE u m θ) (hA : A = 2*Fintype.card Z.Ed/(tw (20*u) X₀ X₁*b)) (hC : C = g*θ/(tw (20*u) X₀ X₁*b)) (hτ : τ = g*Θ/(tw (20*u) X₀ X₁*b)) (he : e₃ = g*ω*(Θ+160)/b) {D : ℕ} (hD : D < 20*u) :
    |Z.mnod m θ (baseW (20*u) X₀ X₁) u b D - (1 - uw (20*u) X₀ X₁ (20*u-1-D)) * (A + C*(2*D/(20*u : ℕ) - 1))| ≤ (1 - uw (20*u) X₀ X₁ (20*u-1-D)) * τ + e₃ := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have h2 := nodes_loc hw (by omega : 0 < 20*u) h0 h1 hs (fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1) (fun e => bal.k2 _ _) bal.e1 bal.e2 hD
  rw [← tlE, ← hΘ, baseW_uw] at h2
  unfold Bulk.mnod
  rw [if_pos hD]
  have h3 := div_le_div_of_nonneg_right h2 b0.le
  rw [← abs_of_pos b0, ← abs_div, abs_of_pos b0] at h3
  refine le_of_eq_of_le (congrArg _ ?_) (h3.trans_eq ?_)
  · rw [hA, hC, sub_div, div_mul_eq_div_div, div_mul_eq_div_div]; ring
  · rw [hτ, he, div_mul_eq_div_div]; ring

omit [Fintype St] [DecidableEq St] in
theorem mnod_nn (hu : 0 < u) (hw : BaseW (20*u) w) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (D : ℕ) : 0 ≤ Z.mnod m θ w u b D := by
  unfold Bulk.mnod
  split_ifs with h
  · refine div_nonneg (sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
    rw [← lenP_eq hw (by omega) h0 h1 hs () zero_le_one (ok.k2 _ _).1 h]
    exact mul_nonneg (by unfold dbl; split_ifs <;> norm_num) (mean_nn _ fun _ => ch_nn _)
  · exact le_rfl

omit [Fintype St] [DecidableEq St] in
/-- **The nodes in Class 3.** -/
theorem Bulk.Bal.nod {g : ℕ} (bal : Z.Bal g) (ok : Z.Ok) (hu : 0 < u) (hb : 0 < b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hX : 0 ≤ X₁) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω) :
    Z.Nod (Z.mnod m θ (baseW (20*u) X₀ X₁) u b) u b g θ ω X₀ X₁ (tlE u m θ) (tlE u m θ + 160) where
  near _ hD := mnod_near hw hu hb bal h0 h1 hs rfl rfl rfl rfl rfl hD
  nn := mnod_nn hu hw ok h0 h1 hs
  far D hD := by unfold Bulk.mnod; rw [if_neg (by omega)]
  tot := (mnod_sum hu hb hw ok h0 h1 hs (mnod_nn hu hw ok h0 h1 hs)).trans (le_add_of_nonneg_right (by positivity))

variable {P₀ P₁ : Law (Fin (20*(u*b)))}

/-- Nodes of the long lengths of a string. -/
def snod (u b q L D : ℕ) : ℝ := (if D < 20*u then 2*((q:ℝ)+11)/((40*u-1)*b) else 0) + (28*L-2) * ((20*u-D : ℕ):ℝ)/((20*u : ℕ)^2*b)

theorem cnl_far (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) {d : ℕ} (hd : 16*(u*b) < d) : cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d = 0 := by
  have z (y : ℕ) (hy : y < 9*(u*b) ∨ 11*(u*b) < y) : mean P₁ (fun a => ch ((a:ℕ) = y)) = 0 := sum_eq_zero fun a _ => by
    by_cases h : P₁.mass a = 0
    · rw [h, zero_mul]
    · have := hP₁ a h; beta_reduce; rw [ch_not (by omega), mul_zero]
  unfold cnl
  rw [sum_eq_zero fun y hy => z y (by have := mem_range.1 hy; omega), sum_eq_zero fun y hy => z y (by have := mem_Ico.1 hy; omega), add_zero, zero_div]

include hu hb in
theorem lin_str {d : ℕ} (hd : d ≤ 20*(u*b)) : itp b (fun D => (28*(L:ℝ)-2) * ((20*u-D : ℕ):ℝ)/((20*u : ℕ)^2*b)) d = (28*L-2) * ((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2 := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have u0 : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  obtain ⟨D, r, hr, rfl⟩ : ∃ D r, r < b ∧ d = D*b+r := ⟨d/b, d%b, Nat.mod_lt _ hb, (Nat.div_add_mod' d b).symm⟩
  rw [itp_eq _ hr]
  have hD : D ≤ 20*u := by by_contra h; have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (not_le.1 h)); rw [Nat.succ_mul, mul_assoc] at this; have := Nat.pos_of_ne_zero (by exact_mod_cast b0 : b ≠ 0); omega
  rcases hD.lt_or_eq with h | rfl
  · rw [Nat.cast_sub hD, Nat.cast_sub (by omega : D+1 ≤ 20*u)]; push_cast; field_simp; ring
  · have : r = 0 := by rw [mul_assoc] at hd; omega
    subst this
    rw [Nat.sub_self]; push_cast; simp only [mul_zero, zero_mul, add_zero, zero_div, mul_assoc, sub_self]

/-- **Long lengths of a string.** -/
theorem str_long (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) {d : ℕ} (hd : 16*(u*b) < d) (hd' : d < 20*(u*b)) :
    lenOf (zref hu hb q P₀ P₁) d + L * lenOf (win14 hu hb) d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2)) = itp b (snod u b q L) d := by
  rw [cnl_far hP₁ hd, ref_long hu hb hP₀ hP₁ hd, win_len hu hb (by omega) hd'.le, zero_add, show snod u b q L = fun D => (if D < 20*u then 2*((q:ℝ)+11)/((40*u-1)*b) else 0) + (28*(L:ℝ)-2) * ((20*u-D : ℕ):ℝ)/((20*u : ℕ)^2*b) from rfl,
    itp_add, lin_str hu hb hd'.le]
  ring
end
end LargeTrees.LongChains
