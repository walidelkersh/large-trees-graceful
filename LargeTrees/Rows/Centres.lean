import LargeTrees.Rows.Copies
import LargeTrees.Rows.PathLoads
import LargeTrees.Rows.Walk

/-!
# Good centres

`Centres`: what the completion of rows needs to know about the positions of the repeated parents, in terms of groups
`G 0, G 1, ...` of copies with weights `θ`. `centres_of` derives it from the tests of `Smooth` and `Walk`, and
`centres_likely` proves it for independent uniform positions of sites whose weights are at most a power below the total.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

/-- Radii: `r`, and `l r` in the last step. -/
def rr (l r k : ℕ) : ℕ := if k + 1 = l then l * r else r

theorem rad_rr {l r j : ℕ} (hj : j < l) : rad (rr l r) j = 2 * (j * r) := by
  unfold rad
  rw [sum_congr rfl fun k hk => show rr l r k = r from if_neg (by have := mem_range.1 hk; omega), sum_const, card_range, smul_eq_mul]

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq I] {m : ℕ}

abbrev allb (m : ℕ) : ℕ → Finset (Fin (m+1)) := fun _ => univ

/-- Good positions of the copies: no point carries much of a group, walks of length at least `p` are spread, and walks of
length `l` reach every prescribed end through boxes of radius `r` around prescribed targets. -/
structure Centres (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (L p l r : ℕ) (ε c : ℝ) : Prop where
  nn : ∀ c, 0 ≤ θ c
  one : ∀ j < L, ∑ c ∈ G j, θ c = 1
  dis : ∀ i < L, ∀ j < i, Disjoint (G j) (G i)
  pt : ∀ j < L, ∀ a, ∑ c ∈ G j, (if u c = a then θ c else 0) ≤ ε
  up : ∀ i n, i + n ≤ L → p ≤ n → ∀ x y, flow u (ker θ (fun j => G (i+j)) u (allb m)) (dl x) n y ≤ 3 / ((m+1 : ℕ) : ℝ)
  low : ∀ i, i + l ≤ L → ∀ z : ℕ → ℕ, z 0 % 2 = z l % 2 → (∀ k, 1 ≤ k → k < l → 2*(l*r) ≤ z k ∧ z k + 2*(l*r) ≤ m) →
    ∀ s t : Fin (m+1), z 0 = s.val → z l = t.val →
      c / ((m+1 : ℕ) : ℝ) ≤ flow u (ker θ (fun j => G (i+j)) u (bx m z (rr l r))) (dl s) l t

/-- Extend finitely many targets. -/
def ez {l : ℕ} (f : Fin (l+1) → Fin (m+1)) (k : ℕ) : ℕ := if h : k < l+1 then (f ⟨k, h⟩).val else 0

/-- The tests on positions `a` of sites. -/
structure Tests (ω : I → ℝ) (G : ℕ → Finset I) (a : I → Fin (m+1)) (L l r : ℕ) (ρ : ℝ) : Prop where
  full : ∀ i ∈ range L, ∀ x, Fine ω (fun j => G (i+j)) (allb m) a x (L-i) ρ
  boxed : ∀ i ∈ range L, i + l ≤ L → ∀ f : Fin (l+1) → Fin (m+1), Fine ω (fun j => G (i+j)) (bx m (ez f) (rr l r)) a (f 0) l ρ
  mass : ∀ j ∈ range L, ∀ c : Fin (2*m+1), (box m c r).card / ((m+1 : ℕ) : ℝ) - ρ ≤ mass ω (G j) (box m c r) a
  point : ∀ j ∈ range L, ∀ v : Fin (m+1), Rows.mass ω (G j) {v} a ≤ 1 / ((m+1 : ℕ) : ℝ) + ρ

omit [Fintype I] in
theorem centres_of {θ : C → ℝ} {σ : C → I} {G : ℕ → Finset I} {a : I → Fin (m+1)} {L p l r : ℕ} {ρ μ : ℝ}
    (h : Tests (tw θ σ) G a L (l+1) r ρ) (hθ : ∀ c, 0 ≤ θ c) (h1 : ∀ j < L, ∑ i ∈ G j, tw θ σ i = 1)
    (hd : ∀ i < L, ∀ j < i, Disjoint (G j) (G i)) (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2) (hp : ρ^p ≤ 1 / ((m+1 : ℕ) : ℝ))
    (hμ : 0 ≤ μ) (hr : μ + ρ ≤ 2*r / ((m+1 : ℕ) : ℝ)) (he : ρ * (ρ^l + 2 / ((m+1 : ℕ) : ℝ)) ≤ μ^l / 2 / ((m+1 : ℕ) : ℝ)) :
    Centres (fun c => a (σ c)) θ (fun j => cps σ (G j)) L p (l+1) r (1 / ((m+1 : ℕ) : ℝ) + ρ) (μ^l / 2) where
  nn := hθ
  one j hj := by
    have := sum_tw (θ:=θ) (σ:=σ) (G j) (fun _ => 1)
    simp only [mul_one] at this
    rw [← this, h1 j hj]
  dis i hi j hj := disjoint_left.2 fun c h2 h3 => disjoint_left.1 (hd i hi j hj) (mem_filter.1 h2).2 (mem_filter.1 h3).2
  pt j hj v := by
    have h2 := sum_tw (θ:=θ) (σ:=σ) (G j) (fun i => if a i = v then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h2
    rw [← h2]
    refine le_trans (le_of_eq ?_) (h.point j (mem_range.2 hj) v)
    simp [Rows.mass, lin, mul_ite]
  up i n hn hp' x y := by
    have hm : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
    rcases Nat.eq_zero_or_pos L with hL | hL
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ n = 0 := by omega
      obtain rfl : p = 0 := by omega
      rw [pow_zero] at hp
      refine le_trans (?_ : _ ≤ (1:ℝ)) (hp.trans (div_le_div_of_nonneg_right (by norm_num) hm.le))
      show dl x y ≤ 1
      unfold dl; split <;> norm_num
    have ht (i) : 0 ≤ tw θ σ i := sum_nonneg fun c _ => by split; exact hθ c; exact le_rfl
    rcases Nat.lt_or_ge i L with hi | hi
    · have h2 := flow_run (θ:=θ) (σ:=σ) (a:=a) (G:=fun j => G (i+j)) (b:=allb m) x n
      rw [h2]
      have h3 := (h.full i (mem_range.2 hi) x).upper ht (fun j hj => (h1 (i+j) (by omega)).le) h0 hρ n (by omega) y
      have h4 : ρ^n ≤ ρ^p := pow_le_pow_of_le_one h0 (by linarith) hp'
      have h5 : 3 / ((m+1 : ℕ) : ℝ) = 1 / ((m+1 : ℕ) : ℝ) + 2 / ((m+1 : ℕ) : ℝ) := by ring
      linarith
    · obtain rfl : n = 0 := by omega
      obtain rfl : p = 0 := by omega
      rw [pow_zero] at hp
      refine le_trans (?_ : _ ≤ (1:ℝ)) (hp.trans (div_le_div_of_nonneg_right (by norm_num) hm.le))
      show dl x y ≤ 1
      unfold dl; split <;> norm_num
  low i hi z hz hk s t hs ht := by
    have hL : i < L := by omega
    have htw (i) : 0 ≤ tw θ σ i := sum_nonneg fun c _ => by split; exact hθ c; exact le_rfl
    have hzm : ∀ k < l+1+1, z k < m+1 := by
      intro k hk'
      rcases Nat.eq_zero_or_pos k with rfl | h2
      · have := s.2; omega
      · rcases Nat.lt_or_ge k (l+1) with h3 | h3
        · have := (hk k h2 h3).2; omega
        · obtain rfl : k = l+1 := by omega
          have := t.2; omega
    let f : Fin (l+1+1) → Fin (m+1) := fun k => ⟨z k, hzm k k.2⟩
    have hf (k) (hk' : k < l+1+1) : ez f k = z k := dif_pos hk'
    have hb : ∀ k < l+1, bx m z (rr (l+1) r) k = bx m (ez f) (rr (l+1) r) k := fun k hk' => by
      unfold bx; rw [hf k (by omega), hf (k+1) (by omega)]
    have h2 : flow (fun c => a (σ c)) (ker θ (fun j => cps σ (G (i+j))) (fun c => a (σ c)) (bx m z (rr (l+1) r))) (dl s) (l+1) =
        run (tw θ σ) (fun j => G (i+j)) (bx m (ez f) (rr (l+1) r)) a s (l+1) := by
      rw [← flow_run]
      refine flow_congr _ fun k hk' => ?_
      unfold ker
      rw [hb k hk']
    rw [h2]
    have hs' : f 0 = s := Fin.ext hs
    have h3 := h.boxed i (mem_range.2 hL) hi f
    rw [hs'] at h3
    have h4 := h3.lower htw (fun j hj => h1 (i+j) (by omega)) h0 hρ (t:=t) (μ:=μ) (by rw [hf 0 (by omega), hs]) (by rw [hf _ (by omega), ht])
      (by omega) (by rw [rad_rr (by omega), rr, if_pos rfl]; nlinarith) (fun k hk' => by
        rw [hf _ (by omega), rad_rr (by omega)]
        have h5 := hk (k+1) (by omega) (by omega)
        have h6 : (k+1) * r ≤ (l+1) * r := Nat.mul_le_mul_right r (by omega)
        omega) hμ (fun k hk' => by
        have h5 := h.mass (i+k) (mem_range.2 (by omega))
        have h6 := hk (k+1) (by omega) (by omega)
        have h7 : r ≤ (l+1) * r := Nat.le_mul_of_pos_left r (by omega)
        have h8 := hzm k (by omega)
        have h9 := h5 ⟨z k + z (k+1), by omega⟩
        have h10 : bx m (ez f) (rr (l+1) r) k = box m (z k + z (k+1)) r := by
          unfold bx; rw [hf k (by omega), hf (k+1) (by omega), rr, if_neg (by omega)]
        rw [h10]
        refine le_trans ?_ h9
        have h11 := card_box (m:=m) (c:=z k + z (k+1)) (r:=r) (by omega) (by omega)
        have h12 : (2*r : ℝ) / ((m+1 : ℕ) : ℝ) ≤ (box m (z k + z (k+1)) r).card / ((m+1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast h11) (by positivity)
        simp only
        linarith)
    have h5 : μ^l / 2 / ((m+1 : ℕ) : ℝ) + μ^l / 2 / ((m+1 : ℕ) : ℝ) = μ^l / ((m+1 : ℕ) : ℝ) := by ring
    linarith

/-- Sharper upper bound for walks. -/
def Upp (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (L p : ℕ) : Prop :=
  ∀ i n, i + n ≤ L → p ≤ n → ∀ x y, flow u (ker θ (fun j => G (i+j)) u (allb m)) (dl x) n y ≤ 5/2 / ((m+1 : ℕ) : ℝ)

omit [Fintype I] in
theorem upp_of {θ : C → ℝ} {σ : C → I} {G : ℕ → Finset I} {a : I → Fin (m+1)} {L p l r : ℕ} {ρ : ℝ}
    (h : Tests (tw θ σ) G a L l r ρ) (hθ : ∀ c, 0 ≤ θ c) (h1 : ∀ j < L, ∑ i ∈ G j, tw θ σ i = 1)
    (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2) (hp0 : 1 ≤ p) (hp : ρ^p ≤ 1/2 / ((m+1 : ℕ) : ℝ)) :
    Upp (fun c => a (σ c)) θ (fun j => cps σ (G j)) L p := fun i n hn hp' x y => by
  have ht (i) : 0 ≤ tw θ σ i := sum_nonneg fun c _ => by split; exact hθ c; exact le_rfl
  have h2 := flow_run (θ:=θ) (σ:=σ) (a:=a) (G:=fun j => G (i+j)) (b:=allb m) x n
  rw [h2]
  have h3 := (h.full i (mem_range.2 (by omega)) x).upper ht (fun j hj => (h1 (i+j) (by omega)).le) h0 hρ n (by omega) y
  have h4 : ρ^n ≤ ρ^p := pow_le_pow_of_le_one h0 (by linarith) hp'
  have h5 : 5/2 / ((m+1 : ℕ) : ℝ) = 1/2 / ((m+1 : ℕ) : ℝ) + 2 / ((m+1 : ℕ) : ℝ) := by ring
  linarith

/-- Several conditions. -/
theorem prob_forall {A J : Type} [Fintype A] (P : Law A) (T : Finset J) (U : J → A → Prop) {ε : ℝ}
    (h : ∀ t ∈ T, prob P (fun x => ¬ U t x) ≤ ε) : prob P (fun x => ¬ ∀ t ∈ T, U t x) ≤ T.card * ε := by
  refine (Place.prob_union P _ T (fun t x => ¬ U t x) fun x hx => ?_).trans ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
  push_neg at hx
  exact hx

/-- **The tests are likely.** -/
theorem prob_tests {ω : I → ℝ} (hω : ∀ i, 0 ≤ ω i) {G : ℕ → Finset I} {L l r : ℕ} {V Λ : ℝ} (hV : 0 < V) (hΛ : 0 ≤ Λ)
    (h1 : ∀ j < L, ∑ i ∈ G j, ω i = 1) (h2 : ∀ j < L, ∑ i ∈ G j, (ω i)^2 ≤ V) (hd : ∀ i < L, ∀ j < i, Disjoint (G j) (G i)) :
    prob (product fun _ : I => unif m) (fun a => ¬ Tests ω G a L l r (√(2*V*Λ))) ≤
      (L*(m+1 : ℕ)*(L*(m+1 : ℕ)) + L*((m+1 : ℕ):ℝ)^(l+1)*(l*(m+1 : ℕ)) + L*(2*m+1 : ℕ) + L*(m+1 : ℕ)) * (2*exp (-Λ)) := by
  set E := 2*exp (-Λ)
  have hE : 0 ≤ E := by positivity
  have hL (i) (hi : i ∈ range L) := mem_range.1 hi
  have a1 := prob_forall (product fun _ : I => unif m) (range L ×ˢ (univ : Finset (Fin (m+1))))
    (fun t a => Fine ω (fun j => G (t.1+j)) (allb m) a t.2 (L-t.1) (√(2*V*Λ))) (ε:=L*(m+1 : ℕ)*E) fun t ht => by
      have ht1 := mem_range.1 (mem_product.1 ht).1
      refine (prob_fine hω (fun j hj k hk => hd _ (by omega) _ (by omega)) hV (fun j hj => h2 _ (by omega)) hΛ t.2).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)) hE
  have a2 := prob_forall (product fun _ : I => unif m) ((range L).filter (fun i => i + l ≤ L) ×ˢ (univ : Finset (Fin (l+1) → Fin (m+1))))
    (fun t a => Fine ω (fun j => G (t.1+j)) (bx m (ez t.2) (rr l r)) a (t.2 0) l (√(2*V*Λ))) (ε:=l*(m+1 : ℕ)*E) fun t ht => by
      have ht1 := (mem_filter.1 (mem_product.1 ht).1).2
      exact prob_fine hω (fun j hj k hk => hd _ (by omega) _ (by omega)) hV (fun j hj => h2 _ (by omega)) hΛ _
  have a3 := prob_forall (product fun _ : I => unif m) (range L ×ˢ (univ : Finset (Fin (2*m+1))))
    (fun t a => (box m t.2 r).card / ((m+1 : ℕ) : ℝ) - √(2*V*Λ) ≤ mass ω (G t.1) (box m t.2 r) a) (ε:=E) fun t ht => by
      have ht1 := mem_range.1 (mem_product.1 ht).1
      simp only [not_le]
      exact prob_mass hω hV (h2 _ ht1) (h1 _ ht1) hΛ _
  have a4 := prob_forall (product fun _ : I => unif m) (range L ×ˢ (univ : Finset (Fin (m+1))))
    (fun t a => mass ω (G t.1) {t.2} a ≤ 1 / ((m+1 : ℕ) : ℝ) + √(2*V*Λ)) (ε:=E) fun t ht => by
      have ht1 := mem_range.1 (mem_product.1 ht).1
      refine le_trans ?_ (conc (m:=m) (g:=fun a => if a ∈ ({t.2} : Finset (Fin (m+1))) then 1 else 0) (M:=1) hω
        (fun a => by dsimp only; split <;> norm_num) (fun a => by dsimp only; split <;> norm_num) hV (h2 _ ht1) hΛ)
      simp only [Place.prob_eq]
      refine mono _ fun u => ?_
      split
      next h =>
        rw [if_pos]
        rw [h1 _ ht1, one_mul, one_mul, sum_boole, filter_mem_eq_inter, univ_inter, card_singleton, Nat.cast_one, lt_abs]
        unfold mass at h
        exact .inl (by linarith)
      next => split <;> norm_num
  have a5 := prob_and _ (prob_and _ a1 a2) (prob_and _ a3 a4)
  refine le_trans ?_ (a5.trans ?_)
  · simp only [Place.prob_eq]
    refine mono _ fun a => ?_
    split
    next h =>
      rw [if_pos fun h' => h ⟨fun i hi x => h'.1.1 (i, x) (mem_product.2 ⟨hi, mem_univ _⟩),
        fun i hi hil f => h'.1.2 (i, f) (mem_product.2 ⟨mem_filter.2 ⟨hi, hil⟩, mem_univ _⟩),
        fun j hj c => h'.2.1 (j, c) (mem_product.2 ⟨hj, mem_univ _⟩),
        fun j hj v => h'.2.2 (j, v) (mem_product.2 ⟨hj, mem_univ _⟩)⟩]
    next => split <;> norm_num
  · have b2 : (((range L).filter (fun i => i + l ≤ L) ×ˢ (univ : Finset (Fin (l+1) → Fin (m+1)))).card : ℝ) ≤ L*((m+1 : ℕ):ℝ)^(l+1) := by
      rw [card_product, Nat.cast_mul]
      refine mul_le_mul (Nat.cast_le.2 ((card_filter_le _ _).trans_eq (card_range L))) (le_of_eq ?_) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have b3 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ l*(m+1 : ℕ)*E by positivity)
    simp only [card_product, card_range, card_univ, Fintype.card_fin, Nat.cast_mul] at b3 ⊢
    refine (add_le_add (add_le_add le_rfl b3) le_rfl).trans (le_of_eq ?_)
    ring

end LargeTrees.Rows
