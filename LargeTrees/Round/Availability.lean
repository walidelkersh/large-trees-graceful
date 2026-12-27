import LargeTrees.Round.Blocks
import LargeTrees.Round.Many

/-!
# Lemma `roundboth` with random availability

`round_avail`: tokens are available through few independent blocks each; a fractional matching whose
load at each token is at most its availability probability rounds, outside an event of probability
`4 #J exp(-cN/B)`, to a matching of available edges keeping every objective total within `εN`.
-/

noncomputable section

namespace LargeTrees.Round
open Finset Real Function RandomTree.Rounding RandomTree.Colour
open scoped Classical

variable {V E J I A : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J] [Fintype I]
  [DecidableEq I] [Fintype A] {s : E → Finset V} {w : E → ℝ} {P : I → Law A}
  {X : V → (I → A) → ℝ} {β : V → Finset I} {R p q B K N : ℝ} {r : ℕ}

omit [Fintype V] in
theorem one_sub_prod_le {m : V → ℝ} (h0 : ∀ v, 0 ≤ m v) (h1 : ∀ v, m v ≤ 1) (S : Finset V) :
    1 - ∏ v ∈ S, m v ≤ ∑ v ∈ S, (1 - m v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have h2 : ∏ v ∈ S, m v ≤ 1 := prod_le_one (fun v _ => h0 v) fun v _ => h1 v
    nlinarith only [ih, h2, h0 a, h1 a, mul_nonneg (sub_nonneg.2 (h1 a)) (sub_nonneg.2 h2)]

/-- One simultaneous reduction removes all overload; the loss of every score is controlled. -/
theorem trim (s : E → Finset V) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) :
    ∃ W' : E → ℝ, (∀ e, 0 ≤ W' e ∧ W' e ≤ W e) ∧ (∀ v, load s W' v ≤ 1) ∧
      ∀ c : E → ℝ, (∀ e, 0 ≤ c e) → ∑ e, (W e - W' e)*c e ≤
        ∑ v, load s (fun e => W e*c e) v * max 0 (load s W v - 1) := by
  let m : V → ℝ := fun v => (max 1 (load s W v))⁻¹
  have hx (v : V) : 1 ≤ max 1 (load s W v) := le_max_left _ _
  have h0 (v : V) : 0 ≤ m v := inv_nonneg.2 (zero_le_one.trans (hx v))
  have h1 (v : V) : m v ≤ 1 := inv_le_one_of_one_le₀ (hx v)
  have hp0 (e : E) : 0 ≤ ∏ v ∈ s e, m v := prod_nonneg fun v _ => h0 v
  have hp1 (e : E) : ∏ v ∈ s e, m v ≤ 1 := prod_le_one (fun v _ => h0 v) fun v _ => h1 v
  refine ⟨fun e => W e*∏ v ∈ s e, m v, fun e => ⟨mul_nonneg (hW e) (hp0 e),
    mul_le_of_le_one_right (hW e) (hp1 e)⟩, fun v => ?_, fun c hc => ?_⟩
  · have h2 : load s (fun e => W e*∏ v ∈ s e, m v) v ≤ load s W v*m v := by
      unfold load
      rw [sum_mul]
      refine sum_le_sum fun e _ => ?_
      by_cases hv : v ∈ s e
      · have h3 : ∏ u ∈ s e, m u ≤ m v := by
          rw [← mul_prod_erase _ _ hv]
          exact mul_le_of_le_one_right (h0 v) (prod_le_one (fun u _ => h0 u) fun u _ => h1 u)
        rw [inc, if_pos hv, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left h3 (hW e)
      · simp [inc, hv]
    refine h2.trans ?_
    rw [← div_eq_mul_inv, div_le_one (one_pos.trans_le (hx v))]
    exact le_max_right _ _
  · have h2 (v : V) : 1 - m v ≤ max 0 (load s W v - 1) := by
      rcases le_total (load s W v) 1 with h | h
      · simp [m, max_eq_left h]
      · have h3 : m v = (load s W v)⁻¹ := by simp only [m, max_eq_right h]
        refine le_trans ?_ (le_max_right _ _)
        rw [h3]
        have h4 := mul_inv_cancel₀ (one_pos.trans_le h).ne'
        have h5 : (0:ℝ) ≤ (load s W v)⁻¹ := inv_nonneg.2 (zero_le_one.trans h)
        nlinarith only [h4, h5, h, sq_nonneg (load s W v - 1),
          mul_nonneg h5 (sq_nonneg (load s W v - 1))]
    have h3 (e : E) (_ : e ∈ univ) : (W e - W e*∏ v ∈ s e, m v)*c e ≤
        ∑ v, W e*c e*inc s v e*max 0 (load s W v - 1) := by
      have h4 := (one_sub_prod_le h0 h1 (s e)).trans (sum_le_sum fun v _ => h2 v)
      have h5 : ∑ v, W e*c e*inc s v e*max 0 (load s W v - 1) =
          W e*c e*∑ v ∈ s e, max 0 (load s W v - 1) := by
        rw [← sum_inc s e, mul_sum]
        exact sum_congr rfl fun v _ => by ring
      rw [h5]
      linarith only [mul_le_mul_of_nonneg_left h4 (mul_nonneg (hW e) (hc e))]
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [sum_comm]
    exact sum_congr rfl fun v _ => (sum_mul _ _ _).symm

/-- A fractional matching on tokens that are available through independent blocks. -/
structure Avail (s : E → Finset V) (w : E → ℝ) (P : I → Law A) (β : V → Finset I)
    (X : V → (I → A) → ℝ) (R p : ℝ) (r : ℕ) : Prop where
  dep : ∀ v, Depends (β v) (X v)
  nn : ∀ v y, 0 ≤ X v y
  le : ∀ v y, X v y ≤ p
  mean_one : ∀ v, mean (product P) (X v) = 1
  small : ∀ v, ((β v).card : ℝ) ≤ R
  few : ∀ i, ((univ.filter fun v => i ∈ β v).card : ℝ) ≤ R
  disj : ∀ e, ∀ u ∈ s e, ∀ v ∈ s e, u ≠ v → Disjoint (β u) (β v)
  nonempty : ∀ e, (s e).Nonempty
  rank : ∀ e, (s e).card ≤ r
  wnn : ∀ e, 0 ≤ w e
  cap : ∀ v y, X v y * load s w v ≤ 1

/-- Load at `v` before testing `v` itself. -/
def others (s : E → Finset V) (w : E → ℝ) (X : V → (I → A) → ℝ) (v : V) : (I → A) → ℝ :=
  poly (fun e => w e*inc s v e) (fun e => (s e).erase v) X

/-- Weights of the other tokens in edges at `v`. -/
def side (s : E → Finset V) (w : E → ℝ) (v : V) : V → ℝ :=
  load (fun e => (s e).erase v) (fun e => w e*inc s v e)

theorem Avail.load_le (h : Avail s w P β X R p r) (v : V) : load s w v ≤ 1 := by
  have h1 := RandomTree.Colour.mono (product P) (f:=fun y => load s w v*X v y) (g:=fun _ => 1)
    fun y => (mul_comm _ _).trans_le (h.cap v y)
  rwa [RandomTree.Colour.mul, h.mean_one, mul_one, constant] at h1

theorem Avail.a_nn (h : Avail s w P β X R p r) (v : V) (e : E) : 0 ≤ w e*inc s v e :=
  mul_nonneg (h.wnn e) (inc_nn _ _ _)

theorem Avail.side_nn (h : Avail s w P β X R p r) (v u : V) : 0 ≤ side s w v u :=
  load_nn _ (h.a_nn v) u

theorem Avail.side_le (h : Avail s w P β X R p r) (v u : V) :
    side s w v u ≤ if u = v then 0 else link s w v u := by
  split
  next hu =>
    subst hu
    exact le_of_eq (sum_eq_zero fun e _ => by simp [inc])
  next hu =>
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (le_of_eq ?_) (h.a_nn v e)
    simp [inc, hu]

theorem Avail.side_le' (h : Avail s w P β X R p r) (v u : V) : side s w v u ≤ link s w v u := by
  refine (h.side_le v u).trans ?_
  split
  · exact link_nn s h.wnn v u
  · exact le_rfl

theorem Avail.side_sum (h : Avail s w P β X R p r) (v : V) : ∑ u, side s w v u ≤ r := by
  have h1 := link_row (s:=s) (k:=r) h.wnn (fun e => by exact_mod_cast h.rank e) v
  exact (sum_le_sum fun u _ => h.side_le' v u).trans
    (h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg r) (h.load_le v)))

theorem Avail.others_mean (h : Avail s w P β X R p r) (v : V) :
    mean (product P) (others s w X v) = load s w v :=
  poly_mean h.dep h.mean_one _ fun e a ha b hb =>
    h.disj e a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)

theorem Avail.others_changes (h : Avail s w P β X R p r) (hp : 1 ≤ p) (v : V) :
    Changes (others s w X v) (fun i => p^r*infl β (side s w v) i) :=
  poly_changes hp h.nn h.le h.dep (h.a_nn v) fun e => (card_erase_le).trans (h.rank e)

/-- Scores weighted deviation of the loads. -/
def spread (s : E → Finset V) (w : E → ℝ) (X : V → (I → A) → ℝ) (g : V → ℝ) (y : I → A) : ℝ :=
  ∑ v, g v*|others s w X v y - load s w v|

theorem Avail.spread_changes (h : Avail s w P β X R p r) (hp : 1 ≤ p) {g : V → ℝ}
    (hg : ∀ v, 0 ≤ g v) :
    Changes (spread s w X g) (fun i => p^r*infl β (fun u => ∑ v, g v*side s w v u) i) := by
  intro i y a b
  have h1 (v : V) (_ : v ∈ univ) :
      abs (g v*abs (others s w X v (update y i a) - load s w v) -
        g v*abs (others s w X v (update y i b) - load s w v)) ≤
      g v*(p^r*infl β (side s w v) i) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hg v)]
    refine mul_le_mul_of_nonneg_left ?_ (hg v)
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact h.others_changes hp v i y a b
  rw [spread, spread, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans (le_of_eq ?_))
  show _ = p^r*∑ u, if i ∈ β u then ∑ v, g v*side s w v u else 0
  simp only [infl, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  split
  · rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  · simp

omit [DecidableEq I] in
theorem sum_sq_mul (a : ℝ) (z : I → ℝ) : ∑ i, (a*z i)^2 = a^2*∑ i, (z i)^2 := by
  rw [mul_sum]; exact sum_congr rfl fun i _ => mul_pow _ _ _

theorem load_total (hr : ∀ e, (s e).card ≤ r) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) :
    ∑ v, load s a v ≤ r*∑ e, a e := by
  unfold load
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [sum_inc s e (fun _ => a e), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr e) (ha e)

/-- The expected weighted deviation. -/
theorem Avail.spread_mean (h : Avail s w P β X R p r) (hp : 1 ≤ p) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (hpair : ∀ u v, u ≠ v → link s w u v ≤ q) {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) {t : ℝ} (ht : 0 < t)
    (hs : t^2*((p^r)^2*((R*q)*(R*r))) ≤ 1) :
    mean (product P) (spread s w X g) ≤ (∑ v, g v)*(6/t) := by
  unfold spread
  rw [mean_sum, sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [RandomTree.Colour.mul]
  refine mul_le_mul_of_nonneg_left ?_ (hg v)
  have h1 := mean_abs_le P (h.others_changes hp v) (G:=(p^r)^2*((R*q)*(R*r))) (by
    rw [sum_sq_mul]
    refine mul_le_mul_of_nonneg_left (infl_sq hR h.small h.few (h.side_nn v) (fun u => ?_) hq
      (h.side_sum v)) (sq_nonneg _)
    refine (h.side_le v u).trans ?_
    split
    next => exact hq
    next hu => exact hpair v u (Ne.symm hu)) ht hs
  rwa [h.others_mean] at h1

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype A] in
theorem load_eq (s : E → Finset V) (w : E → ℝ) (X : V → (I → A) → ℝ) (y : I → A) (v : V) :
    load s (fun e => w e*∏ u ∈ s e, X u y) v = X v y*others s w X v y := by
  rw [load, others, poly, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases hv : v ∈ s e
  · rw [← mul_prod_erase _ _ hv]; ring
  · simp [inc, hv]

theorem Avail.excess (h : Avail s w P β X R p r) (hp : 0 ≤ p) (y : I → A) (v : V) :
    max 0 (load s (fun e => w e*∏ u ∈ s e, X u y) v - 1) ≤
      p*|others s w X v y - load s w v| := by
  refine max_le (mul_nonneg hp (abs_nonneg _)) ?_
  rw [load_eq]
  have h1 := h.cap v y
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (others s w X v y - load s w v)) (h.nn v y)
  have h3 := mul_le_mul_of_nonneg_right (h.le v y) (abs_nonneg (others s w X v y - load s w v))
  linarith only [h1, h2, h3]

/-- **Lemma `roundboth`.** -/
theorem round_avail {K ε R p : ℝ} {r : ℕ} (hr : 1 ≤ r) (hK : 0 < K) (hε : 0 < ε) (hR : 0 < R)
    (hp : 1 ≤ p) :
    ∃ q γ c : ℝ, 0 < q ∧ 0 < γ ∧ 0 < c ∧ ∀ (V E J I A : Type) [DecidableEq V] [Fintype V]
      [Fintype E] [Fintype J] [Fintype I] [DecidableEq I] [Fintype A] (s : E → Finset V)
      (w : E → ℝ) (C : J → E → ℝ) (P : I → Law A) (β : V → Finset I) (X : V → (I → A) → ℝ)
      (N B : ℝ), Avail s w P β X R p r → 0 < N → 0 < B →
      (∀ u v, u ≠ v → link s w u v ≤ q) → (∀ j e, C j e ∈ Set.Icc 0 B) →
      (∀ j, ∑ e, w e*C j e ≤ K*N) → B*(log (2*Fintype.card J + 1) + 1) ≤ γ*N →
      prob (product P) (fun y => ¬ ∃ M : Finset E, Matching s M ∧
        (∀ e ∈ M, ∀ v ∈ s e, X v y ≠ 0) ∧ ∀ j, |(∑ e ∈ M, C j e) - ∑ e, w e*C j e| ≤ ε*N) ≤
        4*Fintype.card J*exp (-(c*N/B)) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := one_pos.trans_le hr'
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = p^r := ⟨_, rfl⟩
  have hQ : 1 ≤ Q := by rw [hQd]; exact one_le_pow₀ hp
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  obtain ⟨q₀, γ, hq₀, hγ, main⟩ := round_many (k:=r) (K:=K+ε) (ε:=ε/4) hr' (by positivity)
    (by positivity)
  obtain ⟨η, hηd⟩ : ∃ η, η = ε/(8*(Q*p)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; positivity
  have hη1 : Q*p*(2*η) = ε/4 := by rw [hηd]; field_simp; ring
  have hη2 : η ≤ ε/8 := by
    have : 1 ≤ Q*p := one_le_mul_of_one_le_of_one_le hQ hp
    nlinarith only [hη1, this, hη]
  obtain ⟨t, htd⟩ : ∃ t, t = r*K*6/η := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htd]; positivity
  have ht1 : r*K*(6/t) = η := by rw [htd]; field_simp; ring
  obtain ⟨q₁, hq₁, h1⟩ := exists_pos_mul_lt one_pos (t^2*(Q^2*(R*(R*r))))
  obtain ⟨q₂, hq₂, h2⟩ := exists_pos_mul_lt hq₀ Q
  refine ⟨min q₁ q₂, γ, η^2/(2*(Q^2*(R*r*(R*(r*(r*K)))))), lt_min hq₁ hq₂, hγ, by positivity, ?_⟩
  intro V E J I A _ _ _ _ _ _ _ s w C P β X N B h hN hB hpair hC htot hsmall
  have hq : 0 ≤ min q₁ q₂ := (lt_min hq₁ hq₂).le
  let g : J → V → ℝ := fun j => load s fun e => w e*C j e
  have hwc (j : J) (e : E) : 0 ≤ w e*C j e := mul_nonneg (h.wnn e) (hC j e).1
  have hg (j : J) (v : V) : 0 ≤ g j v := load_nn s (hwc j) v
  have hgB (j : J) (v : V) : g j v ≤ B :=
    (load_dom s (w:=w) (a:=B) (fun e => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC j e).2 (h.wnn e)) v).trans
      (mul_le_of_le_one_right hB.le (h.load_le v))
  have hgs (j : J) : ∑ v, g j v ≤ r*(K*N) :=
    (load_total h.rank (hwc j)).trans (mul_le_mul_of_nonneg_left (htot j) hr0.le)
  let U : J → (I → A) → ℝ := fun j => spread s w X (g j)
  let F : J → (I → A) → ℝ := fun j => poly (fun e => w e*C j e) s X
  have hU1 (j : J) : mean (product P) (U j) ≤ η*N := by
    refine (h.spread_mean hp hR.le hq hpair (hg j) ht ?_).trans ?_
    · rw [← hQd]
      have h3 := mul_le_mul_of_nonneg_left (min_le_left q₁ q₂)
        (by positivity : 0 ≤ t^2*(Q^2*(R*(R*r))))
      linarith only [h3, h1]
    · have h3 := mul_le_mul_of_nonneg_right (hgs j) (by positivity : 0 ≤ 6/t)
      refine h3.trans (le_of_eq ?_)
      rw [← ht1]; ring
  have hF1 (j : J) : mean (product P) (F j) = ∑ e, w e*C j e := poly_mean h.dep h.mean_one _ h.disj
  obtain ⟨G, hGd⟩ : ∃ G, G = Q^2*((R*(B*r))*(R*(r*(r*(K*N))))) := ⟨_, rfl⟩
  have hG : 0 < G := by rw [hGd]; positivity
  have hexp : (η*N)^2/(2*G) = η^2/(2*(Q^2*(R*r*(R*(r*(r*K))))))*N/B := by
    rw [hGd]; field_simp; ring
  have hFt (j : J) : prob (product P) (fun y => η*N ≤ |F j y - mean (product P) (F j)|) ≤
      2*exp (-(η^2/(2*(Q^2*(R*r*(R*(r*(r*K))))))*N/B)) := by
    rw [← hexp]
    refine tail P (poly_changes hp h.nn h.le h.dep (hwc j) h.rank) hG ?_ (by positivity)
    rw [sum_sq_mul, ← hQd, hGd]
    refine mul_le_mul_of_nonneg_left ((infl_sq hR.le h.small h.few (hg j) (hgB j) hB.le
      (hgs j)).trans ?_) (sq_nonneg _)
    have h3 : B ≤ B*r := le_mul_of_one_le_right hB.le hr'
    have h4 : r*(K*N) ≤ r*(r*(K*N)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hr') hr0.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hR.le) (mul_le_mul_of_nonneg_left h4 hR.le)
      (by positivity) (by positivity)
  have hUt (j : J) : prob (product P) (fun y => η*N ≤ |U j y - mean (product P) (U j)|) ≤
      2*exp (-(η^2/(2*(Q^2*(R*r*(R*(r*(r*K))))))*N/B)) := by
    rw [← hexp]
    refine tail P (h.spread_changes hp (hg j)) hG ?_ (by positivity)
    rw [sum_sq_mul, ← hQd, hGd]
    refine mul_le_mul_of_nonneg_left (infl_sq hR.le h.small h.few
      (fun u => sum_nonneg fun v _ => mul_nonneg (hg j v) (h.side_nn v u)) (fun u => ?_)
      (by positivity) ?_) (sq_nonneg _)
    · have h3 := link_row (s:=s) (k:=r) h.wnn (fun e => by exact_mod_cast h.rank e) u
      calc ∑ v, g j v*side s w v u ≤ ∑ v, B*link s w u v := sum_le_sum fun v _ => by
            rw [link_symm s w u v]
            exact mul_le_mul (hgB j v) (h.side_le' v u) (h.side_nn v u) hB.le
        _ = B*∑ v, link s w u v := (mul_sum _ _ _).symm
        _ ≤ B*r := mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_of_le_one_right hr0.le (h.load_le u))) hB.le
    · rw [sum_comm]
      calc ∑ v, ∑ u, g j v*side s w v u = ∑ v, g j v*∑ u, side s w v u :=
            sum_congr rfl fun v _ => (mul_sum _ _ _).symm
        _ ≤ ∑ v, g j v*r := sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (h.side_sum v) (hg j v)
        _ = r*∑ v, g j v := by rw [← sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hgs j) hr0.le
  refine (union_bound (J:=J ⊕ J) (product P) _ (Sum.elim
    (fun j y => η*N ≤ |F j y - mean (product P) (F j)|)
    (fun j y => η*N ≤ |U j y - mean (product P) (U j)|)) ?_).trans ?_
  · intro y hy
    refine Classical.byContradiction fun hno => hy ?_
    have hFy (j : J) : |F j y - ∑ e, w e*C j e| < η*N := by
      rw [← hF1]; exact not_le.1 fun hi => hno ⟨.inl j, hi⟩
    have hUy (j : J) : U j y ≤ 2*η*N := by
      have h3 : |U j y - mean (product P) (U j)| < η*N :=
        not_le.1 fun hi => hno ⟨.inr j, hi⟩
      linarith only [(abs_lt.1 h3).2, hU1 j]
    let W : E → ℝ := fun e => w e*∏ v ∈ s e, X v y
    have hpr (e : E) := prod_mem hp h.nn h.le (h.rank e) y
    have hW (e : E) : 0 ≤ W e := mul_nonneg (h.wnn e) (hpr e).1
    have hWl (e : E) : W e ≤ Q*w e := by
      rw [mul_comm, hQd]; exact mul_le_mul_of_nonneg_left (hpr e).2 (h.wnn e)
    have hWF (j : J) : ∑ e, W e*C j e = F j y := sum_congr rfl fun e _ => by
      simp only [W]; ring
    obtain ⟨W', hW1, hW2, hW3⟩ := trim s hW
    have hz (e : E) (he : ¬ ∀ v ∈ s e, X v y ≠ 0) : W' e = 0 := by
      push_neg at he
      obtain ⟨v, hv, hv0⟩ := he
      have h3 : ∏ v ∈ s e, X v y = 0 := prod_eq_zero (f:=fun v => X v y) hv hv0
      have : W e = 0 := by simp only [W, h3, mul_zero]
      exact le_antisymm (this ▸ (hW1 e).2) (hW1 e).1
    let C' : J → E → ℝ := fun j e => if ∀ v ∈ s e, X v y ≠ 0 then C j e else 0
    have hCC (j : J) : ∑ e, W' e*C' j e = ∑ e, W' e*C j e := sum_congr rfl fun e _ => by
      by_cases he : ∀ v ∈ s e, X v y ≠ 0
      · simp only [C', if_pos he]
      · rw [hz e he, zero_mul, zero_mul]
    have hle (j : J) : ∑ e, W' e*C j e ≤ F j y := by
      rw [← hWF]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hW1 e).2 (hC j e).1
    obtain ⟨M, hM, hMj⟩ := main V E J s W' C' N B hN hB h.nonempty
      (fun e => by exact_mod_cast h.rank e) (fun e => (hW1 e).1) hW2 (fun u v huv => by
        have h3 : link s W' u v ≤ Q*link s w u v := by
          refine load_dom s (fun e => ?_) v
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((hW1 e).2.trans (hWl e)) (inc_nn _ _ _)
        have h4 := mul_le_mul_of_nonneg_left ((hpair u v huv).trans (min_le_right _ _)) hQ0.le
        linarith only [h3, h4, h2])
      (fun j e => by
        simp only [C']
        split
        · exact hC j e
        · exact ⟨le_rfl, hB.le⟩)
      (fun j => by
        rw [hCC]
        have h3 := mul_le_mul_of_nonneg_right hη2 hN.le
        have h4 := mul_pos hε hN
        linarith only [hle j, (abs_lt.1 (hFy j)).2, htot j, h3, h4])
      hsmall
    refine ⟨M.filter fun e => ∀ v ∈ s e, X v y ≠ 0, fun e he f hf =>
      hM e (mem_filter.1 he).1 f (mem_filter.1 hf).1, fun e he => (mem_filter.1 he).2, fun j => ?_⟩
    have h3 := hMj j
    rw [hCC] at h3
    rw [sum_filter]
    have h4 : (∑ e, W e*C j e) - ∑ e, W' e*C j e ≤ ε/4*N := by
      have h5 := hW3 (C j) fun e => (hC j e).1
      have h6 : ∑ v, load s (fun e => W e*C j e) v*max 0 (load s W v - 1) ≤ Q*p*U j y := by
        show _ ≤ Q*p*∑ v, g j v*|others s w X v y - load s w v|
        rw [mul_sum]
        refine sum_le_sum fun v _ => ?_
        have h7 : load s (fun e => W e*C j e) v ≤ Q*g j v := load_dom s (fun e => by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hWl e) (hC j e).1) v
        have h8 := mul_le_mul h7 (h.excess hp0.le y v) (le_max_left _ _)
          (mul_nonneg hQ0.le (hg j v))
        linarith only [h8]
      have h9 := mul_le_mul_of_nonneg_left (hUy j) (mul_pos hQ0 hp0).le
      have h10 : Q*p*(2*η*N) = ε/4*N := by rw [← hη1]; ring
      simp only [sub_mul, sum_sub_distrib] at h5
      linarith only [h5, h6, h9, h10]
    rw [hWF] at h4
    have h5 := abs_le.1 h3
    have h6 := abs_lt.1 (hFy j)
    have h7 := mul_le_mul_of_nonneg_right hη2 hN.le
    have h8 := mul_pos hε hN
    have h9 := hle j
    rw [abs_le]
    constructor <;> linarith only [h4, h5.1, h5.2, h6.1, h6.2, h7, h8, h9]
  · rw [Fintype.sum_sum_type]
    refine (add_le_add (sum_le_sum fun j _ => hFt j) (sum_le_sum fun j _ => hUt j)).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring

end LargeTrees.Round
