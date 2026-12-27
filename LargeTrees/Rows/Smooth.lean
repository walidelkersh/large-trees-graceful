import LargeTrees.Place.Offsets

/-!
# Smoothing by reflections in random centres

`resample_on`: a random point stays random if a whole set of coordinates is drawn again. `hit`: for a fixed
row `F` on labels, reflect in the centres of a fresh group of sites: the weight at every label is close to its mean.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

/-- `z` on `G` and `x` elsewhere. -/
def mix (G : Finset I) (z x : I → A) : I → A := fun i => if i ∈ G then z i else x i

omit [Fintype I] [Fintype A] in
theorem mix_mix (G : Finset I) (x z : I → A) : mix G (mix G x z) (mix G z x) = x := by
  funext i; simp only [mix]; split <;> rfl

/-- Swap the coordinates in `G`. -/
def swapOn (G : Finset I) : ((I → A) × (I → A)) ≃ ((I → A) × (I → A)) where
  toFun p := (mix G p.2 p.1, mix G p.1 p.2)
  invFun p := (mix G p.2 p.1, mix G p.1 p.2)
  left_inv _ := Prod.ext (mix_mix G _ _) (mix_mix G _ _)
  right_inv _ := Prod.ext (mix_mix G _ _) (mix_mix G _ _)

theorem resample_on (P : I → Law A) (G : Finset I) (F : (I → A) → ℝ) :
    mean (product P) (fun x => mean (product P) fun z => F (mix G z x)) = mean (product P) F := by
  let g : (I → A) × (I → A) → ℝ := fun p => (product P).mass p.1 * ((product P).mass p.2 * F p.1)
  have h := (swapOn (A:=A) G).sum_comp g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hg (x z : I → A) : g (swapOn G (x, z)) = (product P).mass x * ((product P).mass z * F (mix G z x)) := by
    show (product P).mass (mix G z x) * ((product P).mass (mix G x z) * F (mix G z x)) = _
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    show (∏ i, _) * (∏ i, _) = (∏ i, _) * (∏ i, _)
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [mix]
    split
    · exact mul_comm _ _
    · rfl
  simp only [hg] at h
  unfold mean
  simp only [mul_sum]
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  show ∑ z, (product P).mass x * ((product P).mass z * F x) = _
  rw [← mul_sum, ← sum_mul, (product P).total, one_mul]

/-- If an event is unlikely whenever `G` is drawn again, it is unlikely. -/
theorem prob_resample (P : I → Law A) (G : Finset I) (U : (I → A) → Prop) {ε : ℝ}
    (h : ∀ x, prob (product P) (fun z => U (mix G z x)) ≤ ε) : prob (product P) U ≤ ε := by
  unfold prob at h ⊢
  rw [← resample_on P G, ← constant (product P) ε]
  exact mono _ h

/-! ### One reflection -/

variable {m : ℕ}

/-- The uniform law on labels. -/
def unif (m : ℕ) : Law (Fin (m+1)) where
  mass _ := 1/((m+1 : ℕ) : ℝ)
  pos _ := by positivity
  total := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self (by positivity)]

/-- Weighted sum of a function of the centres. -/
def lin (ω : I → ℝ) (G : Finset I) (g : Fin (m+1) → ℝ) (u : I → Fin (m+1)) : ℝ := ∑ i ∈ G, ω i * g (u i)

variable {ω : I → ℝ} {G : Finset I} {b : Finset (Fin (m+1))} {F g : Fin (m+1) → ℝ} {M : ℝ}

theorem lin_eq (u : I → Fin (m+1)) : lin ω G g u = ∑ i, if i ∈ G then ω i * g (u i) else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]; rfl

theorem mean_lin : mean (product fun _ : I => unif m) (lin ω G g) = (∑ i ∈ G, ω i) * (∑ a, g a) / ((m+1 : ℕ) : ℝ) := by
  have h1 (i : I) : mean (product fun _ : I => unif m) (fun u => if i ∈ G then ω i * g (u i) else 0) =
      if i ∈ G then ω i * (∑ a, g a) / ((m+1 : ℕ) : ℝ) else 0 := by
    rw [← resample _ i]
    simp only [update_self]
    rw [constant]
    split
    · unfold mean
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun a _ => ?_
      show 1 / ((m+1 : ℕ) : ℝ) * _ = _
      ring
    · exact constant _ _
  rw [show lin ω G g = fun u => ∑ i, if i ∈ G then ω i * g (u i) else 0 from funext lin_eq, RandomTree.Colour.mean_sum]
  simp only [h1]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, ← sum_mul]

/-- **Concentration of a weighted sum.** -/
theorem conc (hω : ∀ i, 0 ≤ ω i) (hF : ∀ x, 0 ≤ g x) (hM : ∀ x, g x ≤ M) {V L : ℝ} (hV : 0 < V)
    (hG : ∑ i ∈ G, (ω i)^2 ≤ V) (hL : 0 ≤ L) :
    prob (product fun _ : I => unif m) (fun u => M * √(2*V*L) <
      |lin ω G g u - (∑ i ∈ G, ω i) * (∑ a, g a) / ((m+1 : ℕ) : ℝ)|) ≤ 2*exp (-L) := by
  rcases ((hF 0).trans (hM 0)).eq_or_lt with h0 | hMp
  · have hF0 (x) : g x = 0 := le_antisymm ((hM x).trans h0.ge) (hF x)
    have h1 (u : I → Fin (m+1)) : ¬ M * √(2*V*L) < |lin ω G g u - (∑ i ∈ G, ω i) * (∑ a, g a) / ((m+1 : ℕ) : ℝ)| := by
      simp [lin, hF0, ← h0]
    simp only [prob, h1, if_false]
    rw [constant]
    positivity
  let c : I → ℝ := fun i => if i ∈ G then ω i * M else 0
  have hb (i : I) (a : Fin (m+1)) : 0 ≤ (if i ∈ G then ω i * g a else 0) ∧ (if i ∈ G then ω i * g a else 0) ≤ c i := by
    simp only [c]
    split
    · exact ⟨mul_nonneg (hω i) (hF a), mul_le_mul_of_nonneg_left (hM a) (hω i)⟩
    · exact ⟨le_rfl, le_rfl⟩
  have hc : Changes (fun u : I → Fin (m+1) => lin ω G g u) c := by
    intro i u a a'
    simp only [lin_eq]
    rw [← sum_sub_distrib, sum_eq_single i (fun j _ hj => by rw [update_of_ne hj, update_of_ne hj, sub_self])
      (fun h => absurd (mem_univ _) h), update_self, update_self, abs_le]
    obtain ⟨h1, h2⟩ := hb i a
    obtain ⟨h3, h4⟩ := hb i a'
    constructor <;> linarith
  have hs : ∑ i, (c i)^2 ≤ M^2 * V := by
    have h1 (i : I) : (c i)^2 = if i ∈ G then (ω i)^2 * M^2 else 0 := by
      simp only [c]; split
      · exact mul_pow _ _ _
      · exact zero_pow two_ne_zero
    simp only [h1]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hG (sq_nonneg M)
  have hq : √(2*V*L) * √(2*V*L) = 2*V*L := mul_self_sqrt (by positivity)
  have h := two_sided (fun _ : I => unif m) hc (t:=√(2*V*L) / (V*M)) (by positivity) (M * √(2*V*L))
  rw [mean_lin] at h
  refine le_trans ?_ (h.trans ?_)
  · unfold prob
    refine mono _ fun u => ?_
    by_cases h1 : M * √(2*V*L) < |lin ω G g u - (∑ i ∈ G, ω i) * (∑ a, g a) / ((m+1 : ℕ) : ℝ)|
    · rw [if_pos h1, if_pos h1.le]
    · rw [if_neg h1]; split <;> norm_num
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) two_pos.le
    have h1 : (√(2*V*L) / (V*M))^2 = 2*L/(V*M^2) := by
      rw [div_pow, sq, hq]; field_simp; ring
    have h2 : √(2*V*L) / (V*M) * (M * √(2*V*L)) = 2*L := by
      rw [show √(2*V*L) / (V*M) * (M * √(2*V*L)) = (√(2*V*L) * √(2*V*L)) * M / (V*M) by ring, hq]
      field_simp; ring
    rw [h1, h2]
    have h3 : 2*L/(V*M^2) * ∑ i, (c i)^2 ≤ 2*L/(V*M^2) * (M^2 * V) := mul_le_mul_of_nonneg_left hs (by positivity)
    have h4 : 2*L/(V*M^2) * (M^2 * V) = 2*L := by
      rw [mul_comm (M^2) V]; exact div_mul_cancel₀ _ (by positivity)
    linarith

/-! ### One reflection -/

/-- Weight that a centre `a` in `b` reflects to `y`. -/
def src (b : Finset (Fin (m+1))) (F : Fin (m+1) → ℝ) (y a : Fin (m+1)) : ℝ :=
  ∑ x, if a ∈ b ∧ x.val + y.val = 2 * a.val then F x else 0

/-- Move the weights `F` on labels by one reflection in the centres of `G` that lie in `b`. -/
def push (ω : I → ℝ) (G : Finset I) (b : Finset (Fin (m+1))) (u : I → Fin (m+1)) (F : Fin (m+1) → ℝ)
    (y : Fin (m+1)) : ℝ := lin ω G (src b F y) u

/-- Total weight that some centre in `b` can reflect to `y`. -/
def feed (b : Finset (Fin (m+1))) (F : Fin (m+1) → ℝ) (y : Fin (m+1)) : ℝ :=
  ∑ x, if ∃ a ∈ b, x.val + y.val = 2 * a.val then F x else 0

/-- At most one label is reflected to `y`. -/
theorem src_le (hF : ∀ x, 0 ≤ F x) (hM : ∀ x, F x ≤ M) (y a : Fin (m+1)) : 0 ≤ src b F y a ∧ src b F y a ≤ M := by
  refine ⟨sum_nonneg fun x _ => by split; exact hF x; exact le_rfl, ?_⟩
  unfold src
  by_cases h : ∃ x : Fin (m+1), a ∈ b ∧ x.val + y.val = 2 * a.val
  · obtain ⟨x, hx⟩ := h
    rw [sum_eq_single x (fun z _ hz => if_neg fun h => hz (Fin.ext (by omega))) (fun h => absurd (mem_univ _) h), if_pos hx]
    exact hM x
  · rw [sum_eq_zero fun x _ => if_neg fun hx => h ⟨x, hx⟩]
    exact (hF 0).trans (hM 0)

theorem sum_src (y : Fin (m+1)) : ∑ a, src b F y a = feed b F y := by
  unfold src feed
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∃ a ∈ b, x.val + y.val = 2 * a.val
  · obtain ⟨a, ha, hx⟩ := h
    rw [if_pos ⟨a, ha, hx⟩, sum_eq_single a (fun z _ hz => if_neg fun h => hz (Fin.ext (by omega)))
      (fun h => absurd (mem_univ _) h), if_pos ⟨ha, hx⟩]
  · rw [if_neg h, sum_eq_zero fun a _ => if_neg fun ha => h ⟨a, ha⟩]

/-- **One reflection.** -/
theorem hit (hω : ∀ i, 0 ≤ ω i) (hF : ∀ x, 0 ≤ F x) (hM : ∀ x, F x ≤ M) {V L : ℝ} (hV : 0 < V)
    (hG : ∑ i ∈ G, (ω i)^2 ≤ V) (hL : 0 ≤ L) (y : Fin (m+1)) :
    prob (product fun _ : I => unif m) (fun u => M * √(2*V*L) <
      |push ω G b u F y - (∑ i ∈ G, ω i) * feed b F y / ((m+1 : ℕ) : ℝ)|) ≤ 2*exp (-L) := by
  have h := conc (g:=src b F y) (m:=m) hω (fun a => (src_le hF hM y a).1) (fun a => (src_le hF hM y a).2) hV hG hL
  rwa [sum_src] at h

/-! ### Walks -/

/-- Weights after `j` reflections from `x`, step `j` using the group `G j` and the box `b j`. -/
def run (ω : I → ℝ) (G : ℕ → Finset I) (b : ℕ → Finset (Fin (m+1))) (u : I → Fin (m+1)) (x : Fin (m+1)) :
    ℕ → Fin (m+1) → ℝ
  | 0 => fun y => if y = x then 1 else 0
  | j+1 => push ω (G j) (b j) u (run ω G b u x j)

omit [Fintype I] [DecidableEq I] in
theorem push_nonneg (hω : ∀ i, 0 ≤ ω i) (hF : ∀ x, 0 ≤ F x) (u : I → Fin (m+1)) (y : Fin (m+1)) : 0 ≤ push ω G b u F y :=
  sum_nonneg fun i _ => mul_nonneg (hω i) (sum_nonneg fun x _ => by split; exact hF x; exact le_rfl)

omit [Fintype I] [DecidableEq I] in
/-- Total weight after a reflection. -/
theorem sum_push (u : I → Fin (m+1)) : ∑ y, push ω G b u F y =
    ∑ x, F x * ∑ i ∈ G, if u i ∈ b ∧ x.val ≤ 2 * (u i).val ∧ 2 * (u i).val ≤ x.val + m then ω i else 0 := by
  simp only [push, lin, src, mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  by_cases h : u i ∈ b ∧ x.val ≤ 2 * (u i).val ∧ 2 * (u i).val ≤ x.val + m
  · obtain ⟨h1, h2, h3⟩ := h
    rw [if_pos ⟨h1, h2, h3⟩, sum_eq_single (⟨2 * (u i).val - x.val, by omega⟩ : Fin (m+1))
      (fun y _ hy => by rw [if_neg fun h => hy (Fin.ext (by simp only; omega)), mul_zero]) (fun h => absurd (mem_univ _) h),
      if_pos ⟨h1, by simp only; omega⟩, mul_comm]
  · rw [if_neg h, mul_zero]
    refine sum_eq_zero fun y _ => ?_
    rw [if_neg fun h' => h ⟨h'.1, by omega, by have := y.2; omega⟩, mul_zero]

omit [Fintype I] [DecidableEq I] in
theorem sum_push_le (hω : ∀ i, 0 ≤ ω i) (hF : ∀ x, 0 ≤ F x) (hG : ∑ i ∈ G, ω i ≤ 1) (u : I → Fin (m+1)) :
    ∑ y, push ω G b u F y ≤ ∑ x, F x := by
  rw [sum_push]
  refine sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => ?_).trans hG) (hF x)).trans_eq (mul_one _)
  split
  · exact le_rfl
  · exact hω i

omit [Fintype I] [DecidableEq I] in
theorem push_congr {u u' : I → Fin (m+1)} (h : ∀ i ∈ G, u i = u' i) : push ω G b u F = push ω G b u' F :=
  funext fun _ => sum_congr rfl fun i hi => by rw [h i hi]

variable {G : ℕ → Finset I} {b : ℕ → Finset (Fin (m+1))} {u : I → Fin (m+1)} {x : Fin (m+1)}

omit [Fintype I] [DecidableEq I] in
theorem run_nonneg (hω : ∀ i, 0 ≤ ω i) (j : ℕ) (y : Fin (m+1)) : 0 ≤ run ω G b u x j y := by
  induction j generalizing y with
  | zero => unfold run; split <;> norm_num
  | succ j ih => exact push_nonneg hω ih u y

omit [Fintype I] [DecidableEq I] in
theorem run_sum (hω : ∀ i, 0 ≤ ω i) {l : ℕ} (hG : ∀ j < l, ∑ i ∈ G j, ω i ≤ 1) : ∀ j ≤ l, ∑ y, run ω G b u x j y ≤ 1 := by
  intro j
  induction j with
  | zero => intro _; simp [run]
  | succ j ih => exact fun hj => (sum_push_le hω (run_nonneg hω j) (hG j hj) u).trans (ih (by omega))

omit [Fintype I] [DecidableEq I] in
theorem run_congr {u' : I → Fin (m+1)} (j : ℕ) (h : ∀ k < j, ∀ i ∈ G k, u i = u' i) : run ω G b u x j = run ω G b u' x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show push ω (G j) (b j) u _ = push ω (G j) (b j) u' _
    rw [ih fun k hk => h k (by omega), push_congr (h j (by omega))]

/-- Largest value. -/
def top (F : Fin (m+1) → ℝ) : ℝ := univ.sup' ⟨0, mem_univ _⟩ F
theorem le_top (F : Fin (m+1) → ℝ) (y : Fin (m+1)) : F y ≤ top F := le_sup' F (mem_univ y)

/-- Every step of the walk is close to its mean. -/
def Fine (ω : I → ℝ) (G : ℕ → Finset I) (b : ℕ → Finset (Fin (m+1))) (u : I → Fin (m+1)) (x : Fin (m+1)) (l : ℕ) (ρ : ℝ) : Prop :=
  ∀ j < l, ∀ y, |run ω G b u x (j+1) y - (∑ i ∈ G j, ω i) * feed (b j) (run ω G b u x j) y / ((m+1 : ℕ) : ℝ)| ≤
    top (run ω G b u x j) * ρ

theorem prob_fine (hω : ∀ i, 0 ≤ ω i) {l : ℕ} (hd : ∀ j < l, ∀ k < j, Disjoint (G k) (G j)) {V L : ℝ} (hV : 0 < V)
    (hG : ∀ j < l, ∑ i ∈ G j, (ω i)^2 ≤ V) (hL : 0 ≤ L) (x : Fin (m+1)) :
    prob (product fun _ : I => unif m) (fun u => ¬ Fine ω G b u x l (√(2*V*L))) ≤ l*(m+1 : ℕ)*(2*exp (-L)) := by
  refine (Place.prob_union _ _ (range l ×ˢ (univ : Finset (Fin (m+1)))) (fun z u => top (run ω G b u x z.1) * √(2*V*L) <
    |run ω G b u x (z.1+1) z.2 - (∑ i ∈ G z.1, ω i) * feed (b z.1) (run ω G b u x z.1) z.2 / ((m+1 : ℕ) : ℝ)|) ?_).trans ?_
  · intro u hu
    simp only [Fine, not_forall, not_le] at hu
    obtain ⟨j, hj, y, h⟩ := hu
    exact ⟨(j, y), mem_product.2 ⟨mem_range.2 hj, mem_univ _⟩, h⟩
  · refine (sum_le_card_nsmul _ _ (2*exp (-L)) fun z hz => ?_).trans_eq ?_
    · have hj := mem_range.1 (mem_product.1 hz).1
      refine prob_resample _ (G z.1) _ fun u' => ?_
      have h1 (v : I → Fin (m+1)) : run ω G b (mix (G z.1) v u') x z.1 = run ω G b u' x z.1 :=
        run_congr _ fun k hk i hi => if_neg (disjoint_left.1 (hd z.1 hj k hk) hi)
      have h2 (v : I → Fin (m+1)) : run ω G b (mix (G z.1) v u') x (z.1+1) = push ω (G z.1) (b z.1) v (run ω G b u' x z.1) := by
        show push ω _ _ _ (run ω G b (mix (G z.1) v u') x z.1) = _
        rw [h1]
        exact push_congr fun i hi => if_pos hi
      simp only [h1, h2]
      exact hit hω (run_nonneg hω _) (le_top _) hV (hG _ hj) hL z.2
    · rw [card_product, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

omit [Fintype I] [DecidableEq I] in
/-- **Upper bound after `j` reflections.** -/
theorem Fine.upper {l : ℕ} {ρ : ℝ} (h : Fine ω G b u x l ρ) (hω : ∀ i, 0 ≤ ω i) (hG : ∀ j < l, ∑ i ∈ G j, ω i ≤ 1)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1/2) : ∀ j ≤ l, ∀ y, run ω G b u x j y ≤ ρ^j + 2/((m+1 : ℕ) : ℝ) := by
  have hm : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  intro j
  induction j with
  | zero =>
    intro _ y
    have : (0:ℝ) ≤ 2/((m+1 : ℕ) : ℝ) := by positivity
    simp only [run, pow_zero]
    split <;> linarith
  | succ j ih =>
    intro hj y
    have h2 : top (run ω G b u x j) ≤ ρ^j + 2/((m+1 : ℕ) : ℝ) := sup'_le _ _ fun y _ => ih (by omega) y
    have h3 := (abs_le.1 (h j hj y)).2
    have h4 : feed (b j) (run ω G b u x j) y ≤ 1 := by
      refine (sum_le_sum fun z _ => ?_).trans (run_sum (G:=G) (b:=b) (u:=u) (x:=x) hω hG j (by omega))
      split
      · exact le_rfl
      · exact run_nonneg hω _ _
    have h5 : 0 ≤ feed (b j) (run ω G b u x j) y := sum_nonneg fun z _ => by
      split
      · exact run_nonneg hω _ _
      · exact le_rfl
    have h6 : (∑ i ∈ G j, ω i) * feed (b j) (run ω G b u x j) y / ((m+1 : ℕ) : ℝ) ≤ 1 / ((m+1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_one₀ (hG j hj) h5 h4) hm.le
    have h7 := mul_le_mul_of_nonneg_right h2 h0
    have h8 : 2/((m+1 : ℕ) : ℝ) * ρ ≤ 1 / ((m+1 : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hm.le
    have h9 : 2/((m+1 : ℕ) : ℝ) = 1/((m+1 : ℕ) : ℝ) + 1/((m+1 : ℕ) : ℝ) := by ring
    rw [pow_succ]
    linarith

end LargeTrees.Rows
