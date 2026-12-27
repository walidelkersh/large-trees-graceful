import LargeTrees.LongChains.Shapes.VertexEdgeLoads

/-!
# Classes 3/4: weights of the boundary rows on all scales

Base `t` of a boundary row of scale `b = 2^j U` has weight `hat b t` (rises on `[b/2, b]`, falls on `[b, 2b]`); on the first scale the weight is `1` for all `t ≤ U` (`wt`). The weights of all scales add up to `1` (`sum_wt`),
and each is Lipschitz with constant `2/b`, so offsets up to `Q j ≤ ϑ b` change the loads only by `O(ϑ)`, with at most three scales involved. **`scales_lab`**, **`scales_len`**, **`scales_len_ge`**.
Block sizes `Q j` and numbers of rows `η j` may depend on the scale; bounds are needed only on the scales `Rel U j s` that reach `s`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset

def hat (b t : ℝ) : ℝ := max 0 (min ((2*t-b)/b) ((2*b-t)/b))

theorem hat_nn (b t : ℝ) : 0 ≤ hat b t := le_max_left _ _
theorem hat_le {b : ℝ} (hb : 0 < b) (t : ℝ) : hat b t ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total t b with h | h
  · exact (min_le_left _ _).trans ((div_le_one hb).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one hb).2 (by linarith))

theorem hat_low {b t : ℝ} (hb : 0 < b) (h : 2*t ≤ b) : hat b t = 0 := max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le))
theorem hat_high {b t : ℝ} (hb : 0 < b) (h : 2*b ≤ t) : hat b t = 0 := max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le))
theorem hat_up {b t : ℝ} (hb : 0 < b) (h : b ≤ 2*t) (h' : t ≤ b) : hat b t = (2*t-b)/b := by
  unfold hat
  rw [min_eq_left (div_le_div_of_nonneg_right (by linarith) hb.le), max_eq_right (div_nonneg (by linarith) hb.le)]
theorem hat_down {b t : ℝ} (hb : 0 < b) (h : b ≤ t) (h' : t ≤ 2*b) : hat b t = (2*b-t)/b := by
  unfold hat
  rw [min_eq_right (div_le_div_of_nonneg_right (by linarith) hb.le), max_eq_right (div_nonneg (by linarith) hb.le)]

theorem hat_lip {b : ℝ} (hb : 0 < b) (t t' : ℝ) : hat b t ≤ hat b t' + 2*|t-t'|/b := by
  have h0 : 0 ≤ 2*|t-t'|/b := by positivity
  have h1 : t - t' ≤ |t-t'| := le_abs_self _
  have h2 : -(t-t') ≤ |t-t'| := neg_le_abs _
  refine max_le (add_nonneg (hat_nn _ _) h0) ?_
  have h3 : min ((2*t'-b)/b) ((2*b-t')/b) ≤ hat b t' := le_max_right _ _
  refine le_trans ?_ (add_le_add_right h3 _)
  rw [← min_add_add_right]
  refine min_le_min ?_ ?_
  · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hb.le
  · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (t-t')]) hb.le

/-! ### All scales -/
variable {U m s : ℕ}

theorem two_hats {b t : ℝ} (hb : 0 < b) (h : b ≤ t) (h' : t ≤ 2*b) : hat b t + hat (2*b) t = 1 := by
  rw [hat_down hb h h', hat_up (by linarith) (by linarith) h', show 2*t - 2*b = 2*(t-b) by ring, mul_div_mul_left _ _ two_ne_zero, ← add_div, div_eq_one_iff_eq hb.ne']
  ring

/-- **The hats of all scales add up to one.** -/
theorem sum_hat (hU : 0 < U) (h1 : U ≤ s) (h2 : s ≤ 2^(m-1)*U) (hm : 1 ≤ m) : ∑ j ∈ range m, hat ((2^j*U : ℕ) : ℝ) s = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  have pos (j : ℕ) : (0:ℝ) < ((2^j*U : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos _) hU)
  have key : ∀ k, U ≤ s → s ≤ 2^k*U → ∑ j ∈ range (k+1), hat ((2^j*U : ℕ) : ℝ) s = 1 := by
    intro k
    induction k with
    | zero => intro h1 h2
              have : s = U := by rw [pow_zero, one_mul] at h2; omega
              rw [this, zero_add, sum_range_one, pow_zero, one_mul]
              have u0 : (0:ℝ) < U := by exact_mod_cast hU
              rw [hat_up u0 (by linarith) le_rfl, div_eq_one_iff_eq u0.ne']; ring
    | succ k ih =>
      intro h1 h2
      rw [sum_range_succ]
      by_cases h : s ≤ 2^k*U
      · rw [ih h1 h, hat_low (pos _) (by exact_mod_cast (by rw [pow_succ]; nlinarith : 2*s ≤ 2^(k+1)*U)), add_zero]
      · push_neg at h
        rw [sum_range_succ, sum_eq_zero fun j hj => hat_high (pos j) ?_, zero_add]
        · have e : ((2^(k+1)*U : ℕ) : ℝ) = 2*((2^k*U : ℕ) : ℝ) := by push_cast; ring
          rw [e]
          exact two_hats (pos k) (by exact_mod_cast h.le) (by rw [← e]; exact_mod_cast h2)
        · have : 2^(j+1) ≤ 2^k := Nat.pow_le_pow_right two_pos (mem_range.1 hj)
          have h3 : 2*(2^j*U) ≤ s := by
            calc 2*(2^j*U) = 2^(j+1)*U := by ring
              _ ≤ 2^k*U := Nat.mul_le_mul_right _ this
              _ ≤ s := h.le
          exact_mod_cast h3
  exact key k h1 h2

theorem sum_hat_le (hU : 0 < U) (m s : ℕ) : ∑ j ∈ range m, hat ((2^j*U : ℕ) : ℝ) s ≤ 1 := by
  have pos (j : ℕ) : (0:ℝ) < ((2^j*U : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos _) hU)
  by_cases h : U ≤ s
  · -- enlarge the range
    obtain ⟨k, hk⟩ : ∃ k, s ≤ 2^k := ⟨s, Nat.lt_two_pow_self.le⟩
    have h2 : s ≤ 2^(m+k+1-1)*U := by
      calc s ≤ 2^k := hk
        _ ≤ 2^(m+k+1-1) := Nat.pow_le_pow_right two_pos (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ hU
    rw [← sum_hat hU h h2 (by omega)]
    exact sum_le_sum_of_subset_of_nonneg (range_subset.2 (by omega)) fun j _ _ => hat_nn _ _
  · push_neg at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [← add_sum_erase _ _ (mem_range.2 hm), sum_eq_zero fun j hj => hat_low (pos j) ?_, add_zero]
    · exact hat_le (pos 0) _
    · have hj0 : 1 ≤ j := by have := ne_of_mem_erase hj; omega
      have : 2 ≤ 2^j := by calc 2 = 2^1 := rfl
                           _ ≤ 2^j := Nat.pow_le_pow_right two_pos hj0
      exact_mod_cast (by nlinarith : 2*s ≤ 2^j*U)

/-! ### Weights -/

/-- Weight of the base `t` on the scale `j`. -/
def wt (U j : ℕ) (t : ℝ) : ℝ := if j = 0 ∧ t ≤ U then 1 else hat ((2^j*U : ℕ) : ℝ) t

theorem pow_pos' (hU : 0 < U) (j : ℕ) : (0:ℝ) < ((2^j*U : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.two_pow_pos _) hU)

theorem wt_nn (U j : ℕ) (t : ℝ) : 0 ≤ wt U j t := by unfold wt; split_ifs; exacts [zero_le_one, hat_nn _ _]
theorem wt_le (hU : 0 < U) (j : ℕ) (t : ℝ) : wt U j t ≤ 1 := by unfold wt; split_ifs; exacts [le_rfl, hat_le (pow_pos' hU j) _]
theorem wt_hat (hU : 0 < U) {j : ℕ} {t : ℝ} (h : U ≤ t ∨ j ≠ 0) : wt U j t = hat ((2^j*U : ℕ) : ℝ) t := by
  unfold wt
  split_ifs with h1
  · obtain ⟨rfl, h2⟩ := h1
    have h3 : (U:ℝ) = t := by rcases h with h | h; exacts [le_antisymm h h2, absurd rfl h]
    have u0 : (0:ℝ) < U := by exact_mod_cast hU
    rw [pow_zero, one_mul, ← h3, hat_up u0 (by linarith) le_rfl, eq_div_iff u0.ne']; ring
  · rfl
theorem wt_low (hU : 0 < U) {j : ℕ} (hj : j ≠ 0) {t : ℝ} (h : 2*t ≤ ((2^j*U : ℕ) : ℝ)) : wt U j t = 0 := by rw [wt_hat hU (.inr hj)]; exact hat_low (pow_pos' hU j) h
theorem wt_high (hU : 0 < U) {j : ℕ} {t : ℝ} (h : 2*((2^j*U : ℕ) : ℝ) ≤ t) : wt U j t = 0 := by
  have h1 : (U:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left U (Nat.two_pow_pos j)
  have h2 := pow_pos' hU j
  rw [wt_hat hU (.inl (by linarith))]; exact hat_high h2 h

theorem wt_lip (hU : 0 < U) (j : ℕ) (t t' : ℝ) : wt U j t ≤ wt U j t' + 2*|t-t'|/((2^j*U : ℕ) : ℝ) := by
  have b0 := pow_pos' hU j
  by_cases h' : j = 0 ∧ t' ≤ U
  · have h1 : wt U j t' = 1 := if_pos h'
    have h2 : 0 ≤ 2*|t-t'|/((2^j*U : ℕ) : ℝ) := by positivity
    linarith [wt_le hU j t]
  have e : wt U j t' = hat ((2^j*U : ℕ) : ℝ) t' := if_neg h'
  rw [e]
  by_cases h : j = 0 ∧ t ≤ U
  · obtain ⟨rfl, h1⟩ := h
    have h2 : (U:ℝ) < t' := lt_of_not_ge fun h3 => h' ⟨rfl, h3⟩
    have h3 : wt U 0 t = wt U 0 U := by unfold wt; rw [if_pos ⟨rfl, h1⟩, if_pos ⟨rfl, le_rfl⟩]
    rw [h3, wt_hat hU (.inl le_rfl)]
    refine (hat_lip b0 _ t').trans (add_le_add_left (div_le_div_of_nonneg_right ?_ b0.le) _)
    rw [abs_sub_comm, abs_of_pos (by linarith : (0:ℝ) < t' - U), abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ t' - t)]; linarith
  · rw [show wt U j t = _ from if_neg h]; exact hat_lip b0 _ _

/-! ### One scale -/
variable {a a' x h : ℕ}

theorem wt_near (hU : 0 < U) (j : ℕ) {Q t s : ℕ} (h1 : t ≤ s) (h2 : s < t + Q) : wt U j t ≤ wt U j s + 2*Q/((2^j*U : ℕ) : ℝ) ∧ wt U j s ≤ wt U j t + 2*Q/((2^j*U : ℕ) : ℝ) := by
  have b0 := pow_pos' hU j
  have h3 : |(t:ℝ) - s| ≤ Q := by
    have a1 : (t:ℝ) ≤ s := by exact_mod_cast h1
    have a2 : (s:ℝ) < t + Q := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  have h4 : 2*|(t:ℝ)-s|/((2^j*U : ℕ) : ℝ) ≤ 2*Q/((2^j*U : ℕ) : ℝ) := div_le_div_of_nonneg_right (by linarith) b0.le
  exact ⟨(wt_lip hU j _ _).trans (add_le_add_left h4 _), (wt_lip hU j s t).trans (by rw [abs_sub_comm]; exact add_le_add_left h4 _)⟩

/-- The scale `j` is close to `s`. -/
def Nea (U j Q s : ℕ) : Prop := (j = 0 ∨ 2^j*U < 2*s) ∧ s < 2*(2^j*U) + Q
/-- The scale `j` reaches `s`. -/
def Rel (U j s : ℕ) : Prop := (j = 0 ∨ 2^j*U < 2*s) ∧ s < 3*(2^j*U)

instance (U j Q s : ℕ) : Decidable (Nea U j Q s) := by unfold Nea; infer_instance

/-- Upper weight near `s`. -/
def hup (U j Q s : ℕ) : ℝ := if Nea U j Q s then wt U j s + 2*Q/((2^j*U : ℕ) : ℝ) else 0

theorem hup_nn (U j Q s : ℕ) : 0 ≤ hup U j Q s := by unfold hup; split_ifs; exacts [add_nonneg (wt_nn _ _ _) (by positivity), le_rfl]

theorem hup_ge (hU : 0 < U) (j : ℕ) {Q t s : ℕ} (h1 : t ≤ s) (h2 : s < t + Q) : wt U j t ≤ hup U j Q s := by
  unfold hup
  split_ifs with h
  · exact (wt_near hU j h1 h2).1
  · by_cases h3 : j = 0 ∨ 2^j*U < 2*s
    · exact (wt_high hU (by exact_mod_cast (by have := not_lt.1 fun h4 => h ⟨h3, h4⟩; omega : 2*(2^j*U) ≤ t))).le
    · push_neg at h3
      exact (wt_low hU h3.1 (by exact_mod_cast (by omega : 2*t ≤ 2^j*U))).le

theorem hat_lab (ha : 1 ≤ a) {Q : ℕ} (hQ : 1 ≤ Q) (hU : 0 < U) (j : ℕ) (T : Finset ℕ) : labW a Q T (fun t => wt U j t) x ≤ hup U j Q (x/a) / a :=
  labW_le ha hQ (hup_nn _ _ _ _) fun _ _ h1 h2 => hup_ge hU j h1 h2

theorem lin_div (ha : 1 ≤ a) {t Q : ℕ} (h1 : a*t ≤ h) (h2 : h < a*(t+Q)) : t ≤ h/a ∧ h/a < t+Q :=
  ⟨(Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm]), (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm])⟩

theorem hat_len (ha : 1 ≤ a) (ha' : 1 ≤ a') {Q : ℕ} (hQ : 1 ≤ Q) (hU : 0 < U) (j : ℕ) (T : Finset ℕ) : lenW a a' Q T (fun t => wt U j t) h ≤ hup U j Q (h/(a+a')) * (1/((a:ℝ)+a') + 1/Q) :=
  lenW_le ha ha' hQ (hup_nn _ _ _ _) fun _ _ h1 h2 => by have := lin_div (by omega) h1 h2; exact hup_ge hU j this.1 this.2

theorem hat_len_ge (ha : 1 ≤ a) (ha' : 1 ≤ a') {Q : ℕ} (hQ : a + a' ≤ Q) (hU : 0 < U) (j : ℕ) (hs' : Q + 1 ≤ h/(a+a')) :
    (wt U j (h/(a+a') : ℕ) - 2*Q/((2^j*U : ℕ) : ℝ)) * (1/((a:ℝ)+a') - 1/Q) ≤ lenW a a' Q (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h := by
  have b0 := pow_pos' hU j
  have k0 : 0 ≤ 1/((a:ℝ)+a') - 1/Q := sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hQ))
  obtain ⟨s, hs⟩ : ∃ s, s = h/(a+a') := ⟨_, rfl⟩
  rw [← hs] at hs' ⊢
  have pos : 0 ≤ lenW a a' Q (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h := sum_nonneg fun t _ => mul_nonneg (wt_nn _ _ _) (by positivity)
  by_cases hp : wt U j s - 2*Q/((2^j*U : ℕ) : ℝ) ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hp k0).trans pos
  push_neg at hp
  have hq0 : 0 ≤ 2*(Q:ℝ)/((2^j*U : ℕ) : ℝ) := by positivity
  have s2 : s < 2*(2^j*U) := by
    by_contra h1
    rw [wt_high hU (by exact_mod_cast (by omega : 2*(2^j*U) ≤ s))] at hp; linarith
  have hh : (a+a')*Q ≤ h := by
    have h1 : (a+a')*s ≤ h := by rw [hs]; exact Nat.mul_div_le _ _
    exact (Nat.mul_le_mul_left _ (by omega)).trans h1
  exact lenW_ge ha ha' (by omega) hp.le (fun t h1 h2 => by have := lin_div (by omega) h1 h2; exact mem_Ico.2 ⟨by omega, by omega⟩) hh
    fun t h1 h2 => by have := lin_div (by omega) h1 h2; rw [← hs] at this; linarith [(wt_near hU j this.1 this.2).2]

/-! ### All weights together -/

theorem wt_sum_eq (hU : 0 < U) (hm : 1 ≤ m) (s : ℕ) : ∑ j ∈ range m, wt U j s = if U ≤ s then ∑ j ∈ range m, hat ((2^j*U : ℕ) : ℝ) s else 1 := by
  split_ifs with h
  · exact sum_congr rfl fun j _ => wt_hat hU (.inl (by exact_mod_cast h))
  · push_neg at h
    rw [← add_sum_erase _ _ (mem_range.2 hm), sum_eq_zero fun j hj => wt_low hU (ne_of_mem_erase hj) ?_, add_zero]
    · exact if_pos ⟨rfl, by exact_mod_cast h.le⟩
    · have hj0 : 1 ≤ j := by have := ne_of_mem_erase hj; omega
      have : 2 ≤ 2^j := by calc 2 = 2^1 := rfl
                           _ ≤ 2^j := Nat.pow_le_pow_right two_pos hj0
      exact_mod_cast (by nlinarith : 2*s ≤ 2^j*U)

/-- **The weights of all scales add up to one.** -/
theorem sum_wt (hU : 0 < U) (h2 : s ≤ 2^(m-1)*U) (hm : 1 ≤ m) : ∑ j ∈ range m, wt U j s = 1 := by
  rw [wt_sum_eq hU hm]; split_ifs with h; exacts [sum_hat hU h h2 hm, rfl]

theorem sum_wt_le (hU : 0 < U) (m s : ℕ) : ∑ j ∈ range m, wt U j s ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [wt_sum_eq hU hm]; split_ifs; exacts [sum_hat_le hU m s, le_rfl]

variable {Q : ℕ → ℕ}

/-- At most three scales are close to `s`. -/
theorem near_scales (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) : ((range m).filter fun j => Nea U j (Q j) s).card ≤ 3 := by
  by_contra hc
  push_neg at hc
  obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < ((range m).filter fun j => Nea U j (Q j) s).card)
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ id ⟨j, hj⟩
  have : ((range m).filter fun j => Nea U j (Q j) s) ⊆ Ico i (i+3) := fun k hk => by
    refine mem_Ico.2 ⟨hmin k hk, ?_⟩
    by_contra h3
    have h4 : 2^(i+3) ≤ 2^k := Nat.pow_le_pow_right two_pos (by omega)
    have h5 := (mem_filter.1 hk).2.1.resolve_left (by omega); have h6 := (mem_filter.1 hi).2.2
    have h7 : 2^(i+3)*U ≤ 2^k*U := Nat.mul_le_mul_right _ h4
    have h8 := hQ i
    have h9 := Nat.mul_pos (Nat.two_pow_pos i) hU
    rw [show 2^(i+3)*U = 8*(2^i*U) by ring] at h7
    omega
  have := card_le_card this
  rw [Nat.card_Ico] at this; omega

theorem Nea.rel (hQ : ∀ j, Q j ≤ 2^j*U) {j : ℕ} (h : Nea U j (Q j) s) : Rel U j s := ⟨h.1, by have := h.2; have := hQ j; omega⟩

theorem th_le (hU : 0 < U) {j q : ℕ} {ϑ : ℝ} (h : (q:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) : 2*(q:ℝ)/((2^j*U : ℕ) : ℝ) ≤ 2*ϑ := by
  rw [div_le_iff₀ (pow_pos' hU j)]; linarith

/-- Total upper weight near `s`. `y` bounds the numbers of rows, `ϑ` the relative block size, on the scales that reach `s`. -/
theorem sum_hup (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) {η : ℕ → ℝ} {y ϑ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (h : ∀ j < m, Rel U j s → η j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
    ∑ j ∈ range m, η j * hup U j (Q j) s ≤ y*(1 + 6*ϑ) := by
  have h1 (j : ℕ) (hj : j ∈ range m) : η j * hup U j (Q j) s ≤ y * (wt U j s + if Nea U j (Q j) s then 2*ϑ else 0) := by
    unfold hup
    split_ifs with h2
    · obtain ⟨h3, h4⟩ := h j (mem_range.1 hj) (h2.rel hQ)
      exact mul_le_mul h3 (add_le_add_left (th_le hU h4) _) (add_nonneg (wt_nn _ _ _) (by positivity)) hy
    · rw [mul_zero, add_zero]; exact mul_nonneg hy (wt_nn _ _ _)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ hy
  have h3 : (((range m).filter fun j => Nea U j (Q j) s).card : ℝ) ≤ 3 := by exact_mod_cast near_scales hU hQ
  have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2*ϑ)
  linarith [sum_wt_le hU m s]

/-- **Label load of all scales.** -/
theorem scales_lab (ha : 1 ≤ a) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) {η : ℕ → ℝ} (η0 : ∀ j, 0 ≤ η j) {y ϑ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (h : ∀ j < m, Rel U j (x/a) → η j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ))
    (T : ℕ → Finset ℕ) : ∑ j ∈ range m, η j * labW a (Q j) (T j) (fun t => wt U j t) x ≤ y*(1 + 6*ϑ)/a := by
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hat_lab ha (hQ0 j) hU j (T j)) (η0 j)).trans ?_
  rw [sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm, ← sum_div]
  exact div_le_div_of_nonneg_right (sum_hup hU hQ hy hϑ h) (Nat.cast_nonneg _)

/-- **Length load of all scales, from above.** -/
theorem scales_len (ha : 1 ≤ a) (ha' : 1 ≤ a') (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) {η : ℕ → ℝ} (η0 : ∀ j, 0 ≤ η j) {y ϑ ι : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hι : 0 ≤ ι)
    (hη : ∀ j < m, Rel U j (h/(a+a')) → (η j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι) (T : ℕ → Finset ℕ) :
    ∑ j ∈ range m, η j * lenW a a' (Q j) (T j) (fun t => wt U j t) h ≤ y*(1 + 6*ϑ) * (1/((a:ℝ)+a') + ι) := by
  have h1 (j : ℕ) (hj : j ∈ range m) : η j * lenW a a' (Q j) (T j) (fun t => wt U j t) h ≤ η j * hup U j (Q j) (h/(a+a')) * (1/((a:ℝ)+a') + ι) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hat_len ha ha' (hQ0 j) hU j (T j)).trans ?_) (η0 j)
    by_cases hn : Nea U j (Q j) (h/(a+a'))
    · exact mul_le_mul_of_nonneg_left (add_le_add_left (hη j (mem_range.1 hj) (hn.rel hQ)).2 _) (hup_nn _ _ _ _)
    · rw [show hup U j (Q j) (h/(a+a')) = 0 from if_neg hn, zero_mul, zero_mul]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_hup hU hQ hy hϑ fun j hj hr => (hη j hj hr).1) (by positivity)

/-- **Length load of all scales, from below.** `z` bounds the numbers of rows on the scales near `h/(a+a')` from below. -/
theorem scales_len_ge (ha : 1 ≤ a) (ha' : 1 ≤ a') (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hm : 1 ≤ m) {η : ℕ → ℝ} (η0 : ∀ j, 0 ≤ η j) {z ϑ ι : ℝ} (hz : 0 ≤ z) (hϑ : 0 ≤ ϑ) (hι : ι ≤ 1/((a:ℝ)+a')) (h2 : h/(a+a') ≤ 2^(m-1)*U)
    (hη : ∀ j < m, Rel U j (h/(a+a')) → (z ≤ η j ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι ∧ a + a' ≤ Q j ∧ Q j + 1 ≤ h/(a+a')) :
    z*(1 - 6*ϑ) * (1/((a:ℝ)+a') - ι) ≤ ∑ j ∈ range m, η j * lenW a a' (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h := by
  have k0 : 0 ≤ 1/((a:ℝ)+a') - ι := sub_nonneg.2 hι
  obtain ⟨s, hs⟩ : ∃ s, s = h/(a+a') := ⟨_, rfl⟩
  rw [← hs] at h2
  have h3 (j : ℕ) (hj : j ∈ range m) : z*(wt U j s - if Nea U j (Q j) s then 2*ϑ else 0) * (1/((a:ℝ)+a') - ι) ≤ η j * lenW a a' (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h := by
    have pos : 0 ≤ lenW a a' (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) h := sum_nonneg fun t _ => mul_nonneg (wt_nn _ _ _) (by positivity)
    by_cases hc : Nea U j (Q j) s
    · rw [if_pos hc]
      obtain ⟨⟨h5, h6⟩, h7, h8, h9⟩ := hη j (mem_range.1 hj) (hs ▸ hc.rel hQ)
      have h4 := hat_len_ge ha ha' h8 hU j h9
      rw [← hs] at h4
      by_cases hp : wt U j s - 2*ϑ ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz hp) k0).trans (mul_nonneg (η0 j) pos)
      push_neg at hp
      rw [mul_assoc]
      refine mul_le_mul h5 (le_trans (mul_le_mul (sub_le_sub_left (th_le hU h6) _) (sub_le_sub_left h7 _) k0 ?_) h4) (mul_nonneg hp.le k0) (η0 j)
      linarith [th_le hU h6]
    · have hz0 : wt U j s = 0 := by
        by_cases h5 : j = 0 ∨ 2^j*U < 2*s
        · exact wt_high hU (by exact_mod_cast (by have := not_lt.1 fun h4 => hc ⟨h5, h4⟩; omega : 2*(2^j*U) ≤ s))
        · push_neg at h5; exact wt_low hU h5.1 (by exact_mod_cast h5.2)
      rw [hz0, if_neg hc, sub_zero, mul_zero, zero_mul]; exact mul_nonneg (η0 j) pos
  refine le_trans ?_ (sum_le_sum h3)
  rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_wt hU h2 hm, ← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hz) k0
  have h5 : (((range m).filter fun j => Nea U j (Q j) s).card : ℝ) ≤ 3 := by exact_mod_cast near_scales hU hQ
  exact (mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2*ϑ)).trans_eq (by ring)

end LargeTrees.LongChains
