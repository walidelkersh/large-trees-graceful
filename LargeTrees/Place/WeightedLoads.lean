import LargeTrees.Place.SlidingLoads

/-!
# Weighted loads of sliding components

The weight `wgt` of the time `U` grows logarithmically with the distance from the ends (`prof`) and vanishes when an
inner edge could be short (`Bad`). Up to `O(1/l)` the weight depends only on the length `d` that an edge gets
(`inner_le`, `inner_ge`, `cont_le`, `cont_ge`) or on the label of a vertex (`lab_le`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function RandomTree.Colour LargeTrees.Rows
open scoped Classical

/-- Slowly growing weight. -/
def prof (b l t : ℕ) : ℝ := min 1 ((Nat.log 2 (t/b) : ℝ)/l)

section prof
variable {b l t t' : ℕ}

theorem prof_nn (b l t : ℕ) : 0 ≤ prof b l t := le_min zero_le_one (by positivity)
theorem prof_le_one (b l t : ℕ) : prof b l t ≤ 1 := min_le_left _ _
theorem prof_mono (h : t ≤ t') : prof b l t ≤ prof b l t' := by
  unfold prof
  refine min_le_min_left _ (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast Nat.log_mono_right (Nat.div_le_div_right h)

theorem prof_zero (h : t < 2*b) : prof b l t = 0 := by
  have h1 : t/b < 2 := Nat.div_lt_of_lt_mul (by omega)
  unfold prof
  rw [Nat.log_of_lt h1, Nat.cast_zero, zero_div]
  exact min_eq_right zero_le_one

theorem prof_one (hl : 0 < l) (hb : 0 < b) (h : 2^l*b ≤ t) : prof b l t = 1 := by
  have h1 : 2^l ≤ t/b := (Nat.le_div_iff_mul_le hb).2 h
  have h2 : l ≤ Nat.log 2 (t/b) := by
    have := Nat.log_mono_right (b:=2) h1
    rwa [Nat.log_pow (by norm_num)] at this
  unfold prof
  refine min_eq_left ((one_le_div (by exact_mod_cast hl)).2 (by exact_mod_cast h2))

/-- A bounded factor changes the weight little. -/
theorem prof_close (hl : 0 < l) (hb : 0 < b) (k : ℕ) (h : t' ≤ 2^k*t + b) : prof b l t' ≤ prof b l t + (k+1)/l := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have h1 : Nat.log 2 (t'/b) ≤ Nat.log 2 (t/b) + (k+1) := by
    have h2 := Nat.div_add_mod t b
    have h3 := Nat.mod_lt t hb
    have h4 : t'/b ≤ 2^k*(t/b + 1) := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb]
      have h5 : 2^k*t < 2^k*(b*(t/b) + b) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      calc t' ≤ 2^k*t + b := h
        _ < 2^k*(b*(t/b) + b) + b := by omega
        _ = _ := by rw [Nat.succ_eq_add_one]; ring
    rcases Nat.eq_zero_or_pos (t/b) with h5 | h5
    · rw [h5, zero_add, mul_one] at h4
      have h6 := Nat.log_mono_right (b:=2) h4
      rw [Nat.log_pow (by norm_num)] at h6
      omega
    · have h6 : t'/b ≤ t/b*2^(k+1) := h4.trans (by
        calc 2^k*(t/b+1) ≤ 2^k*(t/b*2) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by rw [pow_succ]; ring)
      rcases Nat.eq_zero_or_pos (t'/b) with h7 | h7
      · rw [h7, Nat.log_zero_right]; exact Nat.zero_le _
      · have h8 : t'/b < 2^(Nat.log 2 (t/b) + 1 + (k+1)) := by
          rw [pow_add]
          exact h6.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by norm_num) _) (by positivity))
        have h9 := Nat.log_lt_of_lt_pow h7.ne' h8
        omega
  unfold prof
  have h2 : ((Nat.log 2 (t'/b) : ℕ) : ℝ)/l ≤ (Nat.log 2 (t/b) : ℝ)/l + (k+1)/l := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hl'.le
    exact_mod_cast h1
  have h3 : (0:ℝ) ≤ (k+1)/l := by positivity
  rcases min_cases (1:ℝ) ((Nat.log 2 (t/b) : ℝ)/l) with h4 | h4
  · rw [h4.1]; exact (min_le_left _ _).trans (le_add_of_nonneg_right h3)
  · rw [h4.1]; exact (min_le_right _ _).trans h2
end prof

variable {n w : ℕ}

/-- Positions stay close to times, relative to both ends. -/
theorem Slope.pos_rel {T : Tilt n} {ε : ℕ → ℝ} {l : ℝ} (h : Slope T ε l) (hl : l ≤ 1/100) {U : ℕ} (hU : U < n) :
    T.pos U ≤ 2*U + 4 ∧ U ≤ 2*T.pos U + 4 ∧ 2*U ≤ n + T.pos U + 3 ∧ 2*T.pos U ≤ n + U + 3 ∧ T.pos U + 1 ≤ n := by
  obtain ⟨p, hp⟩ : ∃ p, p = T.pos U := ⟨_, rfl⟩
  have h1 := T.pos_lt hU
  have h2 := T.near hU
  rw [← hp] at h1 h2 ⊢
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hU
  have hl0 : 0 ≤ l := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have h3 := h.inc 0 p (Nat.zero_le _) h1.le
  have h4 := h.inc p n h1.le le_rfl
  rw [T.zero, Nat.cast_zero, sub_zero, sub_zero] at h3
  rw [T.top] at h4
  have b1 := h.bound 0 (Nat.zero_le _)
  have b2 := h.bound p h1.le
  have r1 : (p:ℝ) < n := by exact_mod_cast h1
  have r2 : (T.g p : ℝ) ≤ U := by exact_mod_cast h2.1
  have r3 : (U:ℝ) ≤ T.g p + 1 := by exact_mod_cast h2.2
  have r4 : (U:ℝ) + 1 ≤ n := by exact_mod_cast hU
  have r5 : (p:ℝ) + 1 ≤ n := by exact_mod_cast h1
  have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have q1 : 8*l*(p:ℝ)^2/n ≤ 8/100*p := by
    rw [div_le_iff₀ hn]
    have : l*(p*p) ≤ 1/100*(p*n) := mul_le_mul hl (mul_le_mul_of_nonneg_left r1.le p0) (by positivity) (by norm_num)
    linarith only [this]
  have q2 : 8*l*((n:ℝ)-p)^2/n ≤ 8/100*(n-p) := by
    rw [div_le_iff₀ hn]
    have s1 : (0:ℝ) ≤ n - p := by linarith only [r1]
    have : l*((n-p)*(n-p)) ≤ 1/100*((n-p)*n) :=
      mul_le_mul hl (mul_le_mul_of_nonneg_left (by linarith only [p0]) s1) (by positivity) (by norm_num)
    linarith only [this]
  have q3 : |(p:ℝ)*ε 0| ≤ 1/100*p := by
    rw [abs_mul, abs_of_nonneg p0, mul_comm]
    exact mul_le_mul_of_nonneg_right (b1.trans hl) p0
  have q4 : |((n:ℝ)-p)*ε p| ≤ 1/100*(n-p) := by
    have s1 : (0:ℝ) ≤ n - p := by linarith only [r1]
    rw [abs_mul, abs_of_nonneg s1, mul_comm]
    exact mul_le_mul_of_nonneg_right (b2.trans hl) s1
  rw [abs_le] at h3 h4 q3 q4
  refine ⟨?_, ?_, ?_, ?_, h1⟩ <;> rw [← Nat.cast_le (α:=ℝ)] <;> push_cast <;>
    linarith only [h3.1, h3.2, h4.1, h4.2, q1, q2, q3.1, q3.2, q4.1, q4.2, r2, r3, r4, r5, p0]

/-- An inner edge could be short at the time `U`. -/
def Bad (𝒯 : Finset (Tilt n)) (s U : ℕ) : Prop := ∃ T ∈ 𝒯, ∃ T' ∈ 𝒯, dst (T.pos U + T'.pos U) (n-1) ≤ s

/-- Weight of the time `U`. -/
def wgt (𝒯 : Finset (Tilt n)) (s b l U : ℕ) : ℝ := if Bad 𝒯 s U then 0 else prof b l (min U (n-1-U))

variable {𝒯 : Finset (Tilt n)} {s b l : ℕ}

theorem wgt_nn (U : ℕ) : 0 ≤ wgt 𝒯 s b l U := by
  unfold wgt; split
  exacts [le_rfl, prof_nn _ _ _]
theorem wgt_le (U : ℕ) : wgt 𝒯 s b l U ≤ prof b l (min U (n-1-U)) := by
  unfold wgt; split
  exacts [prof_nn _ _ _, le_rfl]
theorem wgt_le_one (U : ℕ) : wgt 𝒯 s b l U ≤ 1 := (wgt_le U).trans (prof_le_one _ _ _)

/-- Few bad times. -/
theorem bad_card (h𝒯 : 𝒯.card ≤ 5) : ((range n).filter (Bad 𝒯 s)).card ≤ 25*(4*s+4) := by
  have h1 : (range n).filter (Bad 𝒯 s) ⊆ (𝒯 ×ˢ 𝒯).biUnion fun z =>
      (range n).filter fun U => dst (z.1.pos U + z.2.pos U) (n-1) ≤ s := by
    intro U hU
    obtain ⟨hU, T, hT, T', hT', h2⟩ := mem_filter.1 hU
    exact mem_biUnion.2 ⟨(T, T'), mem_product.2 ⟨hT, hT'⟩, mem_filter.2 ⟨hU, h2⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (4*s+4) fun z _ => ?_).trans ?_)
  · let S := (range n).filter fun U => dst (z.1.pos U + z.2.pos U) (n-1) ≤ s
    show S.card ≤ _
    rcases S.eq_empty_or_nonempty with h2 | h2
    · rw [h2]; exact Nat.zero_le _
    have h3 := mem_filter.1 (S.min'_mem h2)
    have h4 := mem_filter.1 (S.max'_mem h2)
    have h5 := S.min'_le _ (S.max'_mem h2)
    have h6 : S ⊆ Icc (S.min' h2) (S.max' h2) := fun U hU => mem_Icc.2 ⟨S.min'_le _ hU, S.le_max' _ hU⟩
    refine (card_le_card h6).trans ?_
    rw [Nat.card_Icc]
    have m1 := z.1.pos_mono h5
    have m2 := z.2.pos_mono h5
    have n1 := z.1.near (mem_range.1 h3.1)
    have n2 := z.1.near (mem_range.1 h4.1)
    have n3 := z.1.fast m1
    have e3 := h3.2
    have e4 := h4.2
    unfold dst at e3 e4
    omega
  · rw [card_product]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h𝒯 h𝒯)

theorem weigh_le {f φ : ℕ → ℝ} {M : ℝ} (S : Finset ℕ) (hf : ∀ U ∈ S, 0 ≤ f U)
    (h : ∀ U ∈ S, f U ≠ 0 → φ U ≤ M) : ∑ U ∈ S, φ U * f U ≤ M * ∑ U ∈ S, f U := by
  rw [mul_sum]
  refine sum_le_sum fun U hU => ?_
  by_cases h1 : f U = 0
  · rw [h1, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h U hU h1) (hf U hU)

theorem weigh_ge {f φ : ℕ → ℝ} {M : ℝ} (S : Finset ℕ) (Q : ℕ → Prop) (hf : ∀ U ∈ S, 0 ≤ f U) (hφ : ∀ U, 0 ≤ φ U)
    (hM : M ≤ 1) (h : ∀ U ∈ S, f U ≠ 0 → ¬ Q U → M ≤ φ U) :
    M * ∑ U ∈ S, f U - ∑ U ∈ S.filter Q, f U ≤ ∑ U ∈ S, φ U * f U := by
  rw [mul_sum, sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun U hU => ?_
  have h0 := hf U hU
  by_cases h1 : f U = 0
  · simp [h1]
  · by_cases h2 : Q U
    · rw [if_pos h2]
      have h3 := mul_nonneg (hφ U) h0
      have h4 := mul_le_mul_of_nonneg_right hM h0
      linarith only [h3, h4]
    · rw [if_neg h2, sub_zero]
      exact mul_le_mul_of_nonneg_right (h U hU h1 h2) h0

theorem prob_ne {B : Type} [Fintype B] {p : Law B} {Q : B → Prop} (h : prob p Q ≠ 0) : ∃ x, Q x := by
  by_contra h1
  push_neg at h1
  exact h (prob_zero p h1)

variable {V : Type} [Fintype V] [DecidableEq V] (hw : 0 < w) {T T' : Tilt n} {ε ε' : ℕ → ℝ} {e : ℝ}

/-- Length `d` of an inner edge at the time `U`. -/
def inner (T T' : Tilt n) (u v : V) (d U : ℕ) : ℝ :=
  prob (offs V w hw) fun X => dst (T.pos U + (X u).val) (n - 1 - T'.pos U + (X v).val) = d

/-- Length `d` of a contact with the label `a`: left (`true`) or right class. -/
def cont (T : Tilt n) (o : Bool) (a : ℕ) (v : V) (d U : ℕ) : ℝ :=
  prob (offs V w hw) fun X => dst ((if o then T.pos U else n - 1 - T.pos U) + (X v).val) a = d

/-- Slope of an inner edge. -/
def slI (n : ℕ) (ε ε' : ℕ → ℝ) (d : ℕ) : ℝ := (ε ((n-d)/2) + ε' ((n-d)/2) + ε (n-(n-d)/2) + ε' (n-(n-d)/2))/4

/-- Slope of a contact. -/
def slC (n w : ℕ) (ε : ℕ → ℝ) (o : Bool) (a d : ℕ) : ℝ := if o then ε (a+d+1-w) else ε (n-1-(a+d))

section bounds
variable (h : Slope T ε e) (h' : Slope T' ε' e) (he : e ≤ 1/100) (hw3 : 100 ≤ w) (hn : 1000*w^2 ≤ n)
  (hl : 0 < l) {m d a x : ℕ} (hb : 2*a + 4*w + 20 ≤ b) (hbn : 4*b ≤ n) (hm : m + 2 = n + w)

theorem slI_abs (h : Slope T ε e) (h' : Slope T' ε' e) (d : ℕ) : |slI n ε ε' d| ≤ e := by
  have a1 := abs_le.1 (h.bound ((n-d)/2) (by omega))
  have a2 := abs_le.1 (h'.bound ((n-d)/2) (by omega))
  have a3 := abs_le.1 (h.bound (n-(n-d)/2) (by omega))
  have a4 := abs_le.1 (h'.bound (n-(n-d)/2) (by omega))
  unfold slI
  rw [abs_le]
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem slC_abs (h : Slope T ε e) (o : Bool) (had : a + d < n) : |slC n w ε o a d| ≤ e := by
  unfold slC; split
  · refine h.bound _ ?_; omega
  · exact h.bound _ (by omega)

theorem err_nn : (0:ℝ) ≤ 40/w + 200*e^2 := by positivity

theorem err_le (he0 : 0 ≤ e) (he : e ≤ 1/100) (hw3 : 100 ≤ w) : 40/(w:ℝ) + 200*e^2 ≤ 1/2 := by
  have h1 : 40/(w:ℝ) ≤ 40/100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hw3)
  have h2 : e^2 ≤ (1/100)^2 := pow_le_pow_left₀ he0 he 2
  linarith only [h1, h2]

theorem prof_add (hl : 0 < l) (hb : 0 < b) {t t' : ℕ} (h : t' ≤ 4*t + b) : prof b l t' ≤ prof b l t + 3/l := by
  refine (prof_close (k:=2) hl hb h).trans (le_of_eq ?_)
  norm_num

include h h' he hn hb hbn hl hm in
/-- **Inner edges, upper bound.** -/
theorem inner_le (hw3 : 100 ≤ w) {u v : V} (huv : u ≠ v) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∑ U ∈ range n, wgt 𝒯 s b l U * inner hw T T' u v d U ≤
      (prof b l (m-d) + 3/l) * (1 + slI n ε ε' d + (40/w + 200*e^2)) := by
  have hsl := abs_le.1 (slI_abs h h' d)
  have h0 : 0 ≤ 1 + slI n ε ε' d + (40/w + 200*e^2) := by
    linarith only [err_nn (w:=w) (e:=e), hsl.1, he]
  have hM : 0 ≤ prof b l (m-d) + 3/l := add_nonneg (prof_nn _ _ _) (by positivity)
  have rel {U : ℕ} (hU : U ∈ range n) (h1 : inner hw T T' u v d U ≠ 0) : min U (n-1-U) ≤ 2*(m-d) + 8 := by
    obtain ⟨X, hX⟩ := prob_ne h1
    have g1 := h.pos_rel he (mem_range.1 hU)
    have g2 := h'.pos_rel he (mem_range.1 hU)
    have := (X u).isLt; have := (X v).isLt
    unfold dst at hX; omega
  by_cases h1 : d + 2*w + 12 ≤ n
  · refine (weigh_le _ (fun U _ => prob_nn _ _) fun U hU h1 => (wgt_le U).trans
      (prof_add (t:=m-d) hl (by omega) (by have := rel hU h1; omega))).trans (mul_le_mul_of_nonneg_left ?_ hM)
    have h2 := (abs_le.1 (inner_count hw h h' he (by omega) hn hd h1 (c:=(n-d)/2) (by omega) rfl huv)).2
    have h3 : ∑ U ∈ range n, inner hw T T' u v d U ≤ 1 + slI n ε ε' d + (40/w + 200*e^2) := by
      unfold slI inner; linarith only [h2]
    exact h3
  · refine le_trans (le_of_eq (sum_eq_zero fun U hU => ?_)) (mul_nonneg hM h0)
    by_cases h2 : inner hw T T' u v d U = 0
    · rw [h2, mul_zero]
    · have h3 := rel hU h2
      have h4 := wgt_le (𝒯:=𝒯) (s:=s) (b:=b) (l:=l) U
      rw [prof_zero (by omega)] at h4
      rw [le_antisymm h4 (wgt_nn U), zero_mul]

include h h' he hn hb hl hm in
/-- **Inner edges, lower bound.** -/
theorem inner_ge (hw3 : 100 ≤ w) {u v : V} (huv : u ≠ v) (hd : 1 ≤ d) (hdm : d ≤ m) :
    (prof b l (m-d) - 3/l) * (1 + slI n ε ε' d - (40/w + 200*e^2)) -
      ∑ U ∈ (range n).filter (Bad 𝒯 s), inner hw T T' u v d U ≤
      ∑ U ∈ range n, wgt 𝒯 s b l U * inner hw T T' u v d U := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have hsl := abs_le.1 (slI_abs h h' d)
  have h0 : 0 ≤ 1 + slI n ε ε' d - (40/w + 200*e^2) := by
    linarith only [err_le he0 he hw3, hsl.1, he]
  have pn (S : Finset ℕ) : 0 ≤ ∑ U ∈ S, inner hw T T' u v d U := sum_nonneg fun U _ => prob_nn _ _
  have pw : 0 ≤ ∑ U ∈ range n, wgt 𝒯 s b l U * inner hw T T' u v d U :=
    sum_nonneg fun U _ => mul_nonneg (wgt_nn U) (prob_nn _ _)
  by_cases hM : prof b l (m-d) - 3/l ≤ 0
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hM h0, pn ((range n).filter (Bad 𝒯 s)), pw]
  push_neg at hM
  have h1 : d + 2*w + 12 ≤ n := by
    by_contra h1
    rw [prof_zero (by omega)] at hM
    have : (0:ℝ) ≤ 3/l := by positivity
    linarith only [hM, this]
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hM.le) _)
    (weigh_ge (M:=prof b l (m-d) - 3/l) (range n) (Bad 𝒯 s) (fun U _ => prob_nn _ _) wgt_nn ?_ fun U hU h2 h3 => ?_)
  · have h2 := (abs_le.1 (inner_count hw h h' he (by omega) hn hd h1 (c:=(n-d)/2) (by omega) rfl huv)).1
    have h3 : 1 + slI n ε ε' d - (40/w + 200*e^2) ≤ ∑ U ∈ range n, inner hw T T' u v d U := by
      unfold slI inner; linarith only [h2]
    exact h3
  · have : (0:ℝ) ≤ 3/l := by positivity
    linarith only [prof_le_one b l (m-d), this]
  · obtain ⟨X, hX⟩ := prob_ne h2
    have g1 := h.pos_rel he (mem_range.1 hU)
    have g2 := h'.pos_rel he (mem_range.1 hU)
    have := (X u).isLt; have := (X v).isLt
    unfold wgt; rw [if_neg h3]
    have h4 : m - d ≤ 4*min U (n-1-U) + b := by unfold dst at hX; omega
    linarith only [prof_add hl (by omega) h4]

include h he hb hbn hm in
theorem cont_rel {o : Bool} {v : V} (hdm : d ≤ m) {U : ℕ} (hU : U ∈ range n) (h1 : cont hw T o a v d U ≠ 0) :
    min U (n-1-U) ≤ 2*(m-d) + 8 ∧ min U (n-1-U) ≤ 2*(a+d) + 8 ∧
      (m - d ≤ 4*min U (n-1-U) + b ∨ a + d ≤ 2*min U (n-1-U) + w + 8 ∨ d ≤ a) := by
  obtain ⟨X, hX⟩ := prob_ne h1
  have g1 := h.pos_rel he (mem_range.1 hU)
  have := (X v).isLt
  have := mem_range.1 hU
  cases o
  · simp only [Bool.false_eq_true, if_false, dst] at hX; omega
  · simp only [if_true, dst] at hX; omega

include h he hn hb hbn hl hm in
/-- **Contacts, upper bound.** -/
theorem cont_le (hw3 : 100 ≤ w) (o : Bool) (v : V) (hdm : d ≤ m) :
    ∑ U ∈ range n, wgt 𝒯 s b l U * cont hw T o a v d U ≤
      if a + d < n ∧ a < d ∧ w ≤ d then (prof b l (m-d) + 3/l) * (1 + slC n w ε o a d + (40/w + 200*e^2)) else 0 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  split
  next h1 =>
    have hM : 0 ≤ prof b l (m-d) + 3/l := add_nonneg (prof_nn _ _ _) (by positivity)
    refine (weigh_le _ (fun U _ => prob_nn _ _) fun U hU h2 => (wgt_le U).trans
      (prof_add (t:=m-d) hl (by omega) (by
        have := cont_rel hw h he hb hbn hm hdm hU h2; omega))).trans (mul_le_mul_of_nonneg_left ?_ hM)
    have h3 : (2:ℝ)/w ≤ 40/w + 200*e^2 := by
      have : (2:ℝ)/w ≤ 40/w := div_le_div_of_nonneg_right (by norm_num) hw'.le
      linarith only [this, sq_nonneg e]
    cases o
    · have h2 := (abs_le.1 (contact_right hw h he (by omega) hn (a:=a) (d:=d) h1.2.1 (by omega) (by omega) v)).2
      have h4 : ∑ U ∈ range n, cont hw T false a v d U ≤ 1 + slC n w ε false a d + (40/w + 200*e^2) := by
        unfold cont slC
        simp only [Bool.false_eq_true, if_false]
        linarith only [h2, h3]
      exact h4
    · have h2 := (abs_le.1 (contact_left hw h he (by omega) hn (a:=a) (d:=d) h1.2.1 h1.2.2 (by omega) v)).2
      have h4 : ∑ U ∈ range n, cont hw T true a v d U ≤ 1 + slC n w ε true a d + (40/w + 200*e^2) := by
        unfold cont slC
        simp only [if_true]
        linarith only [h2, h3]
      exact h4
  next h1 =>
    refine le_of_eq (sum_eq_zero fun U hU => ?_)
    by_cases h2 : cont hw T o a v d U = 0
    · rw [h2, mul_zero]
    · have h3 := cont_rel hw h he hb hbn hm hdm hU h2
      have h4 := wgt_le (𝒯:=𝒯) (s:=s) (b:=b) (l:=l) U
      rw [prof_zero (by omega)] at h4
      rw [le_antisymm h4 (wgt_nn U), zero_mul]

include h he hn hb hbn hl hm in
/-- **Contacts, lower bound.** -/
theorem cont_ge (hw3 : 100 ≤ w) (o : Bool) (v : V) (hdm : d ≤ m) (hd : 2^(l+2)*b ≤ d) :
    (prof b l (m-d) - 3/l) * (1 + (if a + d < n then slC n w ε o a d else 0) - (40/w + 200*e^2)) -
      ∑ U ∈ (range n).filter (Bad 𝒯 s), cont hw T o a v d U ≤
      ∑ U ∈ range n, wgt 𝒯 s b l U * cont hw T o a v d U := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have he0 : 0 ≤ e := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have hp : 4*b ≤ 2^(l+2)*b := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  have h0 : 0 ≤ 1 + (if a + d < n then slC n w ε o a d else 0) - (40/w + 200*e^2) := by
    split
    next h1 =>
      have hsl := abs_le.1 (slC_abs (w:=w) h o h1)
      linarith only [err_le he0 he hw3, hsl.1, he]
    · linarith only [err_le he0 he hw3]
  have pn (S : Finset ℕ) : 0 ≤ ∑ U ∈ S, cont hw T o a v d U := sum_nonneg fun U _ => prob_nn _ _
  have pw : 0 ≤ ∑ U ∈ range n, wgt 𝒯 s b l U * cont hw T o a v d U :=
    sum_nonneg fun U _ => mul_nonneg (wgt_nn U) (prob_nn _ _)
  by_cases hM : prof b l (m-d) - 3/l ≤ 0
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hM h0, pn ((range n).filter (Bad 𝒯 s)), pw]
  push_neg at hM
  have h1 : a + d < n := by
    by_contra h1
    rw [prof_zero (by omega)] at hM
    have : (0:ℝ) ≤ 3/l := by positivity
    linarith only [hM, this]
  rw [if_pos h1]
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hM.le) _)
    (weigh_ge (M:=prof b l (m-d) - 3/l) (range n) (Bad 𝒯 s) (fun U _ => prob_nn _ _) wgt_nn ?_ fun U hU h2 h3 => ?_)
  · have h3 : (2:ℝ)/w ≤ 40/w + 200*e^2 := by
      have : (2:ℝ)/w ≤ 40/w := div_le_div_of_nonneg_right (by norm_num) hw'.le
      linarith only [this, sq_nonneg e]
    cases o
    · have h2 := (abs_le.1 (contact_right hw h he (by omega) hn (a:=a) (d:=d) (by omega) (by omega) (by omega) v)).1
      have h4 : 1 + slC n w ε false a d - (40/w + 200*e^2) ≤ ∑ U ∈ range n, cont hw T false a v d U := by
        unfold cont slC
        simp only [Bool.false_eq_true, if_false]
        linarith only [h2, h3]
      exact h4
    · have h2 := (abs_le.1 (contact_left hw h he (by omega) hn (a:=a) (d:=d) (by omega) (by omega) (by omega) v)).1
      have h4 : 1 + slC n w ε true a d - (40/w + 200*e^2) ≤ ∑ U ∈ range n, cont hw T true a v d U := by
        unfold cont slC
        simp only [if_true]
        linarith only [h2, h3]
      exact h4
  · have : (0:ℝ) ≤ 3/l := by positivity
    linarith only [prof_le_one b l (m-d), this]
  · unfold wgt; rw [if_neg h3]
    rcases (cont_rel hw h he hb hbn hm hdm hU h2).2.2 with h4 | h4 | h4
    · linarith only [prof_add hl (by omega) h4]
    · have h5 : 2^l*b ≤ min U (n-1-U) := by
        have : 2^(l+2)*b = 4*(2^l*b) := by rw [pow_add]; ring
        have : b ≤ 2^l*b := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      rw [prof_one hl (by omega) h5]
      have : (0:ℝ) ≤ 3/l := by positivity
      linarith only [prof_le_one b l (m-d), this]
    · omega

/-- Load of the label `x` by one vertex. -/
def lab (n w : ℕ) (φ : ℕ → ℝ) (T : Tilt n) (o : Bool) (x : ℕ) : ℝ :=
  ∑ U ∈ range n, φ U * win 1 w (if o then T.pos U else n - 1 - T.pos U) x

include h he hb hbn hl hm in
/-- **Labels.** -/
theorem lab_le (hw : 0 < w) (o : Bool) (hx : x ≤ m) : lab n w (wgt 𝒯 s b l) T o x ≤
    if w ≤ x + 1 ∧ x < n then (prof b l (min x (m-x)) + 3/l) *
      ∑ U ∈ range n, win 1 w (if o then T.pos U else n - 1 - T.pos U) x else 0 := by
  have rel {U : ℕ} (hU : U ∈ range n) (h1 : win 1 w (if o then T.pos U else n - 1 - T.pos U) x ≠ 0) :
      min U (n-1-U) ≤ 2*min x (m-x) + 8 := by
    have g1 := h.pos_rel he (mem_range.1 hU)
    rw [win_one] at h1
    have h2 := Classical.byContradiction fun h2 => h1 (if_neg h2)
    have := mem_range.1 hU
    cases o
    · simp only [Bool.false_eq_true, if_false] at h2; omega
    · simp only [if_true] at h2; omega
  unfold lab
  by_cases h1 : w ≤ x + 1 ∧ x < n
  · rw [if_pos h1]
    exact weigh_le _ (fun U _ => win_nn _ _ _ _) fun U hU h2 => (wgt_le U).trans
      (prof_add hl (by omega) (by have := rel hU h2; omega))
  · rw [if_neg h1]
    refine le_of_eq (sum_eq_zero fun U hU => ?_)
    by_cases h2 : win 1 w (if o then T.pos U else n - 1 - T.pos U) x = 0
    · rw [h2, mul_zero]
    · have h3 := rel hU h2
      have h4 := wgt_le (𝒯:=𝒯) (s:=s) (b:=b) (l:=l) U
      rw [prof_zero (by omega)] at h4
      rw [le_antisymm h4 (wgt_nn U), zero_mul]

end bounds
end LargeTrees.Place
