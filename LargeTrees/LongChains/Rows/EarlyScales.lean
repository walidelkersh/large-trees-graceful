import LargeTrees.LongChains.Placement.SecondMoments
import LargeTrees.Round.Availability

/-!
# Classes 3/4: early scales and repairs

`early`: roundings on the scales `2^j U` succeed simultaneously outside an event of probability `η`, with `U` depending
only on the fixed constants (Class 1's `round_avail` on each scale, geometric sum over scales).
`repair_lists`: every deficit `h ≥ U` keeps a fixed share of its repair pairs. `repair_greedy`: disjoint repair pairs for
all missing deficits, when few of them lie in `[2h/3, h)`.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset Real RandomTree.Colour RandomTree.Rounding
open scoped Classical

theorem prob_mono {B : Type} [Fintype B] (p : Law B) {U V : B → Prop} (h : ∀ x, U x → V x) : prob p U ≤ prob p V := by
  unfold prob
  refine mono p fun x => ?_
  by_cases h1 : U x
  · simp [h1, h x h1]
  · simp only [h1, if_false]; split <;> norm_num

theorem prob_exists_le {B ι : Type} [Fintype B] (p : Law B) (S : Finset ι) (V : ι → B → Prop) : prob p (fun x => ∃ i ∈ S, V i x) ≤ ∑ i ∈ S, prob p (V i) := by
  refine (union_bound p (J := S) _ (fun i => V i.1) fun x ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩).trans (le_of_eq ?_)
  exact sum_coe_sort S fun i => prob p (V i)

/-- Exponential tails over distinct integers beyond `U`. -/
theorem sum_exp_le {c : ℝ} (hc : 0 < c) (H : Finset ℕ) {U : ℕ} (hU : ∀ h ∈ H, U ≤ h) : ∑ h ∈ H, exp (-(c*h)) ≤ exp (-c)^U / (1 - exp (-c)) := by
  have h1 : exp (-c) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  refine le_trans ?_ (geom_sum_Ico_le_of_lt_one (m := U) (n := H.sup id + 1) (exp_pos _).le h1)
  refine (sum_le_sum_of_subset_of_nonneg (fun h hh => mem_Ico.2 ⟨hU h hh, Nat.lt_succ_of_le (le_sup (f := id) hh)⟩) fun h _ _ => (exp_pos _).le).trans (le_of_eq (sum_congr rfl fun h _ => ?_))
  rw [← exp_nat_mul]; congr 1; ring

theorem exists_start {c a η : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hη : 0 < η) (L : ℝ) : ∃ U₀ : ℕ, 1 ≤ U₀ ∧ L ≤ U₀ ∧ ∀ U ≥ U₀, ∀ H : Finset ℕ, (∀ h ∈ H, U ≤ h) → ∑ h ∈ H, a * exp (-(c*h)) ≤ η := by
  have h1 : exp (-c) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have h2 : 0 < 1 - exp (-c) := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η*(1 - exp (-c))/(a+1) by positivity) h1
  obtain ⟨l, hl⟩ := exists_nat_ge L
  refine ⟨max (max 1 n) l, (le_max_left 1 n).trans (le_max_left _ _), hl.trans (Nat.cast_le.2 (le_max_right _ _)), fun U hU H hH => ?_⟩
  rw [← mul_sum]
  have h3 : exp (-c)^U ≤ η*(1 - exp (-c))/(a+1) := (pow_le_pow_of_le_one (exp_pos _).le h1.le ((le_max_right 1 n).trans ((le_max_left _ _).trans hU))).trans hn.le
  have h4 := (sum_exp_le hc H hH).trans (div_le_div_of_nonneg_right h3 h2.le)
  refine (mul_le_mul_of_nonneg_left h4 ha).trans ?_
  have e : a * (η*(1 - exp (-c))/(a+1)/(1 - exp (-c))) = η * (a/(a+1)) := by field_simp; ring
  rw [e]
  exact mul_le_of_le_one_right hη.le ((div_le_one (by linarith)).2 (by linarith))

/-- **Early scales.** -/
theorem early {K ε R p B : ℝ} {r n : ℕ} (hr : 1 ≤ r) (hK : 0 < K) (hε : 0 < ε) (hR : 0 < R) (hp : 1 ≤ p) (hB : 0 < B) : ∃ q : ℝ, 0 < q ∧ ∀ η : ℝ, 0 < η → ∃ U₀ : ℕ, ∀ U ≥ U₀, ∀ (m : ℕ)
    {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : I → Law A) (V E J : ℕ → Type) [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
    (s : ∀ j, E j → Finset (V j)) (w : ∀ j, E j → ℝ) (C : ∀ j, J j → E j → ℝ) (β : ∀ j, V j → Finset I) (X : ∀ j, V j → (I → A) → ℝ),
    (∀ j < m, Round.Avail (s j) (w j) P (β j) (X j) R p r ∧ (∀ u v, u ≠ v → link (s j) (w j) u v ≤ q) ∧ (∀ i e, C j i e ∈ Set.Icc 0 B) ∧
      (∀ i, ∑ e, w j e * C j i e ≤ K * (2^j*U : ℕ)) ∧ Fintype.card (J j) ≤ n) →
    prob (product P) (fun y => ∃ j < m, ¬ ∃ M : Finset (E j), Matching (s j) M ∧ (∀ e ∈ M, ∀ v ∈ s j e, X j v y ≠ 0) ∧
      ∀ i, |(∑ e ∈ M, C j i e) - ∑ e, w j e * C j i e| ≤ ε * (2^j*U : ℕ)) ≤ η := by
  obtain ⟨q, γ, c, hq, hγ, hc, h⟩ := Round.round_avail (K := K) (ε := ε) (R := R) (p := p) hr hK hε hR hp
  refine ⟨q, hq, fun η hη => ?_⟩
  obtain ⟨U₀, h1, h2, h3⟩ := exists_start (c := c/B) (a := 4*n) (by positivity) (by positivity) hη (B*(log (2*n+1)+1)/γ)
  refine ⟨U₀, fun U hU m I A _ _ _ P V E J _ _ _ _ s w C β X hj => ?_⟩
  have U1 : 1 ≤ U := h1.trans hU
  have hS (j : ℕ) : U ≤ 2^j*U := Nat.le_mul_of_pos_left _ (by positivity)
  have key : ∀ j ∈ range m, prob (product P) (fun y => ¬ ∃ M : Finset (E j), Matching (s j) M ∧ (∀ e ∈ M, ∀ v ∈ s j e, X j v y ≠ 0) ∧
      ∀ i, |(∑ e ∈ M, C j i e) - ∑ e, w j e * C j i e| ≤ ε * (2^j*U : ℕ)) ≤ 4*n * exp (-(c/B*(2^j*U : ℕ))) := fun j hjm => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hj j (mem_range.1 hjm)
    have a5 : (Fintype.card (J j) : ℝ) ≤ n := Nat.cast_le.2 a5
    have N0 : (0:ℝ) < (2^j*U : ℕ) := Nat.cast_pos.2 (by positivity)
    refine (h (V j) (E j) (J j) I A (s j) (w j) (C j) P (β j) (X j) (2^j*U : ℕ) B a1 N0 hB a2 a3 a4 ?_).trans ?_
    · have b1 : log (2*Fintype.card (J j) + 1) ≤ log (2*n+1) := log_le_log (by positivity) (by linarith)
      have b2 : ((U₀:ℕ):ℝ) ≤ (2^j*U : ℕ) := Nat.cast_le.2 (hU.trans (hS j))
      rw [div_le_iff₀ hγ] at h2
      have b3 := mul_le_mul_of_nonneg_left (add_le_add_right b1 1) hB.le
      have b4 := mul_le_mul_of_nonneg_right b2 hγ.le
      linarith only [h2, b3, b4]
    · rw [show c*((2^j*U : ℕ):ℝ)/B = c/B*((2^j*U : ℕ):ℝ) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have hset : (fun y => ∃ j < m, ¬ ∃ M : Finset (E j), Matching (s j) M ∧ (∀ e ∈ M, ∀ v ∈ s j e, X j v y ≠ 0) ∧ ∀ i, |(∑ e ∈ M, C j i e) - ∑ e, w j e * C j i e| ≤ ε * (2^j*U : ℕ)) =
      fun y => ∃ j ∈ range m, ¬ ∃ M : Finset (E j), Matching (s j) M ∧ (∀ e ∈ M, ∀ v ∈ s j e, X j v y ≠ 0) ∧ ∀ i, |(∑ e ∈ M, C j i e) - ∑ e, w j e * C j i e| ≤ ε * (2^j*U : ℕ) := by
    funext y; simp only [mem_range]
  rw [hset]
  refine ((prob_exists_le _ _ _).trans (sum_le_sum key)).trans ?_
  have hinj : Set.InjOn (fun j => 2^j*U) (range m : Set ℕ) := fun a _ b _ e => Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right U1 e)
  rw [← sum_image (f := fun x : ℕ => 4*n * exp (-(c/B*(x:ℝ)))) hinj]
  exact h3 U hU _ fun x hx => by obtain ⟨j, _, rfl⟩ := mem_image.1 hx; exact hS j

/-- **Repair lists.** Each deficit `h ≥ U` keeps at least half the expected number of repair pairs. -/
theorem repair_lists {a p₂ : ℝ} (ha : 0 < a) (hp : 0 < p₂) (R : ℕ) {η : ℝ} (hη : 0 < η) : ∃ U₀ : ℕ, ∀ U ≥ U₀, ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : I → Law A)
    (H : Finset ℕ) (S : ℕ → Finset ℕ) (ok : ℕ → ℕ → (I → A) → Prop) (β : ℕ → ℕ → Finset I),
    (∀ h ∈ H, U ≤ h) → (∀ h ∈ H, a*h ≤ (S h).card ∧ (S h).card ≤ h) → (∀ h x, Depends (β h x) fun y => ch (ok h x y)) → (∀ h x, (β h x).card ≤ R) →
    (∀ h i, ((S h).filter fun x => i ∈ β h x).card ≤ R) → (∀ h ∈ H, ∀ x ∈ S h, p₂ ≤ mean (product P) fun y => ch (ok h x y)) →
    prob (product P) (fun y => ∃ h ∈ H, (((S h).filter fun x => ok h x y).card : ℝ) < p₂*a/2*h) ≤ η := by
  obtain ⟨b, hb⟩ : ∃ b, b = p₂*a/2 := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  obtain ⟨U₀, h1, _, h3⟩ := exists_start (c := b^2/(2*((R:ℝ)^2+1))) (a := 2) (by positivity) zero_le_two hη 0
  refine ⟨U₀, fun U hU I A _ _ _ P H S ok β hH hS hD hR hR' hm => ?_⟩
  refine ((prob_exists_le _ H _).trans (sum_le_sum fun h hh => ?_)).trans (h3 U hU H hH)
  have h0 : (0:ℝ) < h := Nat.cast_pos.2 ((Nat.succ_le.1 (h1.trans hU)).trans_le (hH h hh))
  obtain ⟨F, hF⟩ : ∃ F : (I → A) → ℝ, F = fun y => ∑ x ∈ S h, ch (ok h x y) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : I → ℝ, d = fun i => (((S h).filter fun x => i ∈ β h x).card : ℝ) := ⟨_, rfl⟩
  have hF1 (y) : F y = ((S h).filter fun x => ok h x y).card := by
    rw [hF]; dsimp only; unfold ch; rw [sum_boole]
  have hch : Changes F d := fun i y u v => by
    rw [hF, hd]; dsimp only
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hi : i ∈ β h x
    · rw [if_pos hi, Nat.cast_one, abs_le]
      constructor <;> linarith [ch_nn (ok h x (Function.update y i u)), ch_le (ok h x (Function.update y i u)), ch_nn (ok h x (Function.update y i v)), ch_le (ok h x (Function.update y i v))]
    · rw [if_neg hi, Nat.cast_zero]
      have := hD h x (Function.update y i u) (Function.update y i v) fun j hj => by
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      dsimp only at this
      rw [this, sub_self, abs_zero]
  have hsq : ∑ i, (d i)^2 ≤ ((R:ℝ)^2+1)*h := by
    have e1 : ∑ i, d i = ∑ x ∈ S h, ((β h x).card : ℝ) := by
      rw [hd]; dsimp only
      simp only [card_eq_sum_ones, sum_filter, Nat.cast_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← sum_filter]; congr 2; ext i; simp
    have e2 : ∑ i, d i ≤ h * R := by
      rw [e1]
      refine (sum_le_sum fun x _ => Nat.cast_le.2 (hR h x)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hS h hh).2) (Nat.cast_nonneg R)
    have e3 (i) : (d i)^2 ≤ R * d i := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by rw [hd]; exact Nat.cast_le.2 (hR' h i)) (by rw [hd]; exact Nat.cast_nonneg _)
    refine (sum_le_sum fun i _ => e3 i).trans ?_
    rw [← mul_sum]
    have e4 := mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg R : (0:ℝ) ≤ R)
    linarith only [e4, h0]
  have hmean : p₂*(a*h) ≤ mean (product P) F := by
    rw [hF, mean_sum]
    refine le_trans ?_ (sum_le_sum fun x hx => hm h hh x hx)
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS h hh).1 hp.le
  have ht := Round.tail P hch (G := ((R:ℝ)^2+1)*h) (b := b*h) (by positivity) hsq (by positivity)
  refine (prob_mono _ fun y hy => ?_).trans (ht.trans (le_of_eq ?_))
  · rw [← hF1, ← hb] at hy
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have : p₂*(a*h) = 2*(b*h) := by rw [hb]; ring
    linarith only [hy, hmean, this]
  · congr 2; field_simp; ring

/-- **Greedy repairs.** The pair of `h` is `x, M-(h-x)`, given by its low depth `x` and high depth `h-x`. -/
theorem repair_greedy (X : Finset ℕ) (L : ℕ → Finset ℕ) (hL : ∀ h ∈ X, ∀ x ∈ L h, 2*h ≤ 5*x ∧ 5*x ≤ 3*h)
    (h1 : ∀ h ∈ X, 2*(X.filter fun h' => h' < h ∧ 2*h ≤ 3*h').card < (L h).card) :
    ∃ f : ℕ → ℕ, (∀ h ∈ X, f h ∈ L h) ∧ ∀ h ∈ X, ∀ h' ∈ X, h ≠ h' → f h ≠ f h' ∧ h - f h ≠ h' - f h' := by
  induction X using Finset.induction_on_max with
  | h0 => exact ⟨id, by simp, by simp⟩
  | step x X hX ih =>
    have hx : x ∉ X := fun h => lt_irrefl _ (hX x h)
    obtain ⟨f, h3, h4⟩ := ih (fun h hh => hL h (mem_insert_of_mem hh)) fun h hh =>
      (Nat.mul_le_mul_left 2 (card_le_card (filter_subset_filter _ (subset_insert x X)))).trans_lt (h1 h (mem_insert_of_mem hh))
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (X.filter fun h' => 2*x ≤ 3*h').biUnion fun h' => {f h', x - (h' - f h')} := ⟨_, rfl⟩
    have h5 : S.card < (L x).card := by
      rw [hS]
      refine (card_biUnion_le_card_mul _ _ 2 fun h _ => card_le_two).trans_lt ?_
      rw [mul_comm]
      refine (Nat.mul_le_mul_left 2 (card_le_card fun h hh => ?_)).trans_lt (h1 x (mem_insert_self x X))
      obtain ⟨h6, h7⟩ := mem_filter.1 hh
      exact mem_filter.2 ⟨mem_insert_of_mem h6, hX h h6, h7⟩
    obtain ⟨a, ha, ha'⟩ := exists_mem_not_mem_of_card_lt_card h5
    have hax := hL x (mem_insert_self x X) a ha
    have key (h) (hh : h ∈ X) : a ≠ f h ∧ x - a ≠ h - f h := by
      have hfh := hL h (mem_insert_of_mem hh) (f h) (h3 h hh)
      by_cases h6 : 2*x ≤ 3*h
      · have h7 : ∀ y ∈ ({f h, x - (h - f h)} : Finset ℕ), a ≠ y := fun y hy e => ha' (by rw [hS, e]; exact mem_biUnion.2 ⟨h, mem_filter.2 ⟨hh, h6⟩, hy⟩)
        have h8 := h7 _ (mem_insert_self _ _)
        have h9 := h7 _ (mem_insert_of_mem (mem_singleton_self _))
        have h10 := hX h hh
        exact ⟨h8, by omega⟩
      · constructor <;> omega
    refine ⟨Function.update f x a, fun h hh => ?_, fun h hh h' hh' hne => ?_⟩
    · rcases mem_insert.1 hh with rfl | hh
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (fun he : h = x => hx (he ▸ hh))]; exact h3 h hh
    · rcases mem_insert.1 hh with e | e <;> rcases mem_insert.1 hh' with e' | e'
      · exact absurd (e.trans e'.symm) hne
      · rw [e, Function.update_self, Function.update_of_ne (fun he : h' = x => hx (he ▸ e'))]; exact key h' e'
      · rw [e', Function.update_self, Function.update_of_ne (fun he : h = x => hx (he ▸ e))]
        exact ⟨(key h e).1.symm, (key h e).2.symm⟩
      · rw [Function.update_of_ne (fun he : h = x => hx (he ▸ e)), Function.update_of_ne (fun he : h' = x => hx (he ▸ e'))]
        exact h4 h e h' e' hne

end LargeTrees.LongChains
