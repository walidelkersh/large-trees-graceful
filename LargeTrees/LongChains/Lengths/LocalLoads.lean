import LargeTrees.LongChains.Lengths.MainRows

/-!
# Classes 3/4: local form of the main length loads

Near the ends the error of `leaf_group` has to be proportional to the weight there. The load at the block difference `D` uses only bases `k` with `|k - (N-1-D)|` small (`tdef_near`), where
`w k ≤ w (N-1-D) + ω`; so `w` can be cut at this height (`lq_cut`). **`leaf_loc`**, **`nodes_loc`**: the error is `(w (N-1-D) + ω) * small + 160 ω`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {c : Bool} {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ}

theorem dsp_min (hN : 0 < N) {q : ℕ} (hq : q ≤ N) : |dsk c N q| ≤ min (q:ℝ) (N - q) := by
  have hd := dsk_disp (c := c) (show (0 : ℝ) < N by exact_mod_cast hN)
  have hq' : (q:ℝ) ≤ N := by exact_mod_cast hq
  refine le_min ?_ ?_
  · have h := hd.lip q 0
    rwa [hd.zlo, sub_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)] at h
  · have h := hd.lip q N
    rwa [hd.zhi, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ N - q)] at h

theorem tdef_near (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {s : ℝ} (hs : |s| = 1) {h k : ℕ} (hh : h ≤ 1) (hk : k ≤ 2*N-2) {e : ℤ} (he : |e| ≤ m) {K : ℤ}
    (h2 : tpos c N θ s ((k+h)/2) e + ((k+1-h)/2 : ℕ) = K) : |(k:ℝ) - K| ≤ 2*m + 4 + θ*min (k:ℝ) (2*N-k) := by
  obtain ⟨q, hq⟩ : ∃ q, q = (k+h)/2 := ⟨_, rfl⟩
  rw [← hq] at h2
  have h3 : q + (k+1-h)/2 = k := by omega
  have h4 : q ≤ N := by omega
  have h5 : (K:ℝ) = k + ⌊s*θ*dsk c N q⌋ + e := by
    have h6 : K = k + ⌊s*θ*dsk c N q⌋ + e := by unfold tpos at h2; omega
    exact_mod_cast h6
  have h6 : |s*θ*dsk c N q| ≤ θ*min (q:ℝ) (N-q) := by rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left (dsp_min hN h4) h0
  have h7 : min (q:ℝ) (N-q) ≤ (min (k:ℝ) (2*N-k) + 1)/2 := by
    have a1 : (2*q:ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 2*q ≤ k+1)
    have a2 : (k:ℝ) ≤ 2*q + 1 := by exact_mod_cast (by omega : k ≤ 2*q+1)
    rcases le_total (k:ℝ) (2*N-k) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  have h8 : 0 ≤ min (k:ℝ) (2*N-k) := le_min (Nat.cast_nonneg _) (by have : (k:ℝ) ≤ 2*N := (by exact_mod_cast (by omega : k ≤ 2*N)); linarith)
  have h9 := mul_le_mul_of_nonneg_left h7 h0
  have h10 := abs_le.1 h6
  have f1 := Int.floor_le (s*θ*dsk c N q); have f2 := Int.lt_floor_add_one (s*θ*dsk c N q)
  have e1 : |(e:ℝ)| ≤ m := by exact_mod_cast he
  have e2 := abs_le.1 e1
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have t0 := mul_nonneg h0 h8
  rw [h5, abs_le]
  constructor <;> nlinarith

/-- `tdef` uses only bases near `K`. -/
theorem tdef_cut (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω) {s : ℝ} (hs : |s| = 1) {i : ℕ} (hi : i ≤ 1) {K : ℕ} (hK : K ≤ 2*N-2) {β : ℝ} (hβ : w K + ω ≤ β) :
    tdef c N m θ s i (fun k => min (w k) β) K = tdef c N m θ s i w K := by
  unfold tdef
  refine congrArg (· / _) (sum_congr rfl fun k hk => ?_)
  rcases ((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+i)/2) e + ((k+1-i)/2 : ℕ) = (K:ℤ)).eq_empty_or_nonempty with he | ⟨e, he⟩
  · rw [he, card_empty, Nat.cast_zero, mul_zero, mul_zero]
  · have hk' : k ≤ 2*N-2 := by have := mem_range.1 hk; omega
    obtain ⟨h2, h3⟩ := mem_filter.1 he
    have h4 := tdef_near hN h0 h1 hs hi hk' (abs_le.2 (mem_Icc.1 h2)) h3
    have h5 := (abs_le.1 (h.slow k K hk' hK (by exact_mod_cast h4))).2
    beta_reduce; rw [min_eq_left (by linarith)]

theorem lq_cut (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (h : Slow N m θ w B ω) (κ : ℕ) {D : ℕ} (hD : D < N) : lq N m θ (fun k => min (w k) (w (N-1-D) + ω)) κ D = lq N m θ w κ D := by
  have e : w (N-1+D) = w (N-1-D) := by rw [← hw.sym (N-1-D) (by omega)]; congr 1; omega
  have om0 : 0 ≤ ω := h.om0 h0
  unfold lq
  split_ifs
  · beta_reduce; rw [min_eq_left (by linarith)]
  · rw [tdef_cut hN h0 h1 h (abs_sgn κ _) zero_le_one (by omega) le_rfl, tdef_cut hN h0 h1 h (abs_sgn κ _) le_rfl (by omega) le_rfl,
      tdef_cut hN h0 h1 h (abs_sgn κ _) zero_le_one (by omega) (by rw [e]), tdef_cut hN h0 h1 h (abs_sgn κ _) le_rfl (by omega) (by rw [e])]

theorem tdef_mul (s : ℝ) (i : ℕ) (a : ℝ) (K : ℤ) : tdef c N m θ s i (fun k => a * w k) K = a * tdef c N m θ s i w K := by
  unfold tdef; rw [← mul_div_assoc, mul_sum]; exact congrArg (· / _) (sum_congr rfl fun k _ => mul_assoc _ _ _)

theorem lq_mul (κ : ℕ) (a : ℝ) (w : ℕ → ℝ) (D : ℕ) : lq N m θ (fun k => a * w k) κ D = a * lq N m θ w κ D := by
  unfold lq; split_ifs
  · ring
  · simp only [tdef_mul]; ring

/-- **From the global to the local error.** A linear functional of the weights that only sees bases near `N-1-D` has the error of the weight there. -/
theorem loc_of (hw : BaseW N w) (h0 : 0 ≤ θ) (hs : Slow N m θ w B ω) {D : ℕ} {Φ : (ℕ → ℝ) → ℝ} (hm : ∀ a v, Φ (fun k => a * v k) = a * Φ v)
    (hc : Φ (fun k => min (w k) (w (N-1-D) + ω)) = Φ w) {P Q : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (law : ∀ v B ω, BaseW N v → Slow N m θ v B ω → |Φ v| ≤ B*P + Q*ω) : |Φ w| ≤ (w (N-1-D) + ω)*P + Q*ω := by
  have om0 : 0 ≤ ω := hs.om0 h0
  have β0 : 0 ≤ w (N-1-D) + ω := add_nonneg (hs.nn _) om0
  rw [← hc]
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = fun k => min (w k) (w (N-1-D) + ω) := ⟨_, rfl⟩
  have h2 : Slow N m θ y (w (N-1-D) + ω) ω := by
    rw [hy]
    exact ⟨fun k => le_min (hs.nn k) β0, fun k => min_le_right _ _, fun k hk => hs.supp k fun h => hk (by show min (w k) _ = 0; rw [h, min_eq_left β0]),
      fun k k' a b h => (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hs.slow k k' a b h) (by rw [sub_self, abs_zero]; exact om0))⟩
  have sym : ∀ k ≤ 2*N-2, y (2*N-2-k) = y k := fun k hk => by rw [hy]; dsimp only; rw [hw.sym k hk]
  rw [← hy]
  obtain ⟨s, hs'⟩ : ∃ s, s = ∑ k ∈ range (2*N-1), y k := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs' ▸ sum_nonneg fun k _ => h2.nn k
  rcases s0.eq_or_lt with hz | hp
  · have z : ∀ k ∈ range (2*N-1), y k = 0 := (sum_eq_zero_iff_of_nonneg fun k _ => h2.nn k).1 (hs'.symm.trans hz.symm)
    have z' : (fun k => 0 * y k) = y := funext fun k => by
      by_cases hk : k < 2*N-1
      · rw [z k (mem_range.2 hk), mul_zero]
      · rw [zero_mul]; exact (by_contra fun h => by have := (h2.supp k (Ne.symm h)).2; omega)
    have e := hm 0 y
    rw [z', zero_mul] at e
    rw [e, abs_zero]; positivity
  · obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun k => s⁻¹ * y k := ⟨_, rfl⟩
    have i0 : 0 < s⁻¹ := inv_pos.2 hp
    have bv : BaseW N v := ⟨fun k => by rw [hv]; exact mul_nonneg i0.le (h2.nn k), by rw [hv, ← mul_sum, ← hs', inv_mul_cancel₀ hp.ne'], fun k hk => by rw [hv]; exact congrArg _ (sym k hk), by rw [hv]; exact mul_eq_zero_of_right _ (by_contra fun h => by have := (h2.supp _ h).2; omega)⟩
    have sv : Slow N m θ v (s⁻¹*(w (N-1-D) + ω)) (s⁻¹*ω) := ⟨bv.nn, fun k => by rw [hv]; exact mul_le_mul_of_nonneg_left (h2.le k) i0.le, fun k hk => h2.supp k fun h => hk (by rw [hv]; exact mul_eq_zero_of_right _ h),
      fun k k' a b h => by rw [hv]; show |s⁻¹ * y k - s⁻¹ * y k'| ≤ _; rw [← mul_sub, abs_mul, abs_of_pos i0]; exact mul_le_mul_of_nonneg_left (h2.slow k k' a b h) i0.le⟩
    have h7 := law v _ _ bv sv
    rw [hv, hm, abs_mul, abs_of_pos i0] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 hp.le
    have c1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    calc |Φ y| = s * (s⁻¹ * |Φ y|) := by rw [← mul_assoc, c1, one_mul]
      _ ≤ _ := h8
      _ = _ := by linear_combination ((w (N-1-D) + ω)*P + Q*ω) * c1

/-- **Leaf groups, local form.** -/
theorem leaf_loc (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {D : ℕ} (hD : D < N) :
    |5*lq N m θ w 1 D + 6*lq N m θ w 2 D - w (N-1-D)*(22 + θ*(2*D/N - 1))| ≤ (w (N-1-D) + ω)*(66*θ^2 + 34*θ*(2*m+1)/N + 400/(2*m+1)) + 160*ω := by
  have om0 : 0 ≤ ω := hs.om0 h0
  refine loc_of (Φ := fun w => 5*lq N m θ w 1 D + 6*lq N m θ w 2 D - w (N-1-D)*(22 + θ*(2*D/N - 1))) hw h0 hs (fun a v => by simp only [lq_mul]; ring) ?_ (by positivity) (by norm_num) fun v B ω bv sv => ?_
  · dsimp only; rw [lq_cut hw hN h0 h1 hs 1 hD, lq_cut hw hN h0 h1 hs 2 hD, min_eq_left (by linarith : w (N-1-D) ≤ w (N-1-D) + ω)]
  · have h7 := leaf_group hN bv h0 h1 sv () () (h₀ := 0) (h₀' := 0) zero_le_one zero_le_one hD
    rwa [lenP_eq bv hN h0 h1 sv () zero_le_one (by decide) hD, lenP_eq bv hN h0 h1 sv () zero_le_one (by decide) hD] at h7

/-- Direction in which an edge tilts the lengths. -/
def tsg (κ : ℕ) : ℝ := if κ = 2 then 1 else if κ = 1 then -1 else 0

/-- **One edge, local form.** -/
theorem lq_loc (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ : ℕ} (hκ : κ ≠ 3) (h5 : κ ≤ 5) {D : ℕ} (hD : D < N) :
    |lq N m θ w κ D - w (N-1-D)*(2 + tsg κ*(θ*(2*D/N - 1)))| ≤ if κ = 0 then 0 else (w (N-1-D) + ω)*(42*θ^2 + 34*θ*(2*m+1)/N + 240/(2*m+1)) + 96*ω := by
  have om0 : 0 ≤ ω := hs.om0 h0
  split_ifs with hz
  · subst hz; unfold tsg; rw [show lq N m θ w 0 D = 2*w (N-1-D) from if_pos rfl]; norm_num; rw [mul_comm, sub_self]
  refine loc_of (Φ := fun w => lq N m θ w κ D - w (N-1-D)*(2 + tsg κ*(θ*(2*D/N - 1)))) hw h0 hs (fun a v => by simp only [lq_mul]; ring) ?_ (by positivity) (by norm_num) fun v B ω bv sv => ?_
  · dsimp only; rw [lq_cut hw hN h0 h1 hs κ hD, min_eq_left (by linarith : w (N-1-D) ≤ w (N-1-D) + ω)]
  have o0 := sv.om0 h0
  have B0 : 0 ≤ B := (sv.nn 0).trans (sv.le 0)
  have t1 : 0 ≤ B*θ^2 := by positivity
  have t2 : 0 ≤ B*(34*θ*(2*m+1)/N) := by positivity
  have t3 : 0 ≤ B*(1/(2*m+1)) := by positivity
  have e1 : B*(42*θ^2 + 34*θ*(2*m+1)/N + 240/(2*m+1)) + 96*ω = 42*(B*θ^2) + B*(34*θ*(2*m+1)/N) + 240*(B*(1/(2*m+1))) + 96*ω := by ring
  have e2 : B*(30*θ^2 + 34*θ*(2*m+1)/N + 160/(2*m+1)) + 64*ω = 30*(B*θ^2) + B*(34*θ*(2*m+1)/N) + 160*(B*(1/(2*m+1))) + 64*ω := by ring
  have e3 : B*(6*θ^2 + 40/(2*m+1)) + 16*ω = 6*(B*θ^2) + 40*(B*(1/(2*m+1))) + 16*ω := by ring
  have a := lenT_two hN bv h0 h1 sv () (h₀ := 0) zero_le_one hD
  rw [lenP_eq bv hN h0 h1 sv () zero_le_one (by decide) hD, e2] at a
  dsimp only; rw [e1]
  rcases (by omega : κ = 1 ∨ κ = 2 ∨ κ = 4 ∨ κ = 5) with rfl | rfl | hk
  · have b := lenT_pair hN bv h0 h1 sv () () (h₀ := 0) (h₀' := 0) zero_le_one zero_le_one hD
    rw [lenP_eq bv hN h0 h1 sv () zero_le_one (by decide) hD, lenP_eq bv hN h0 h1 sv () zero_le_one (by decide) hD, e3] at b
    rw [show tsg 1 = -1 from by unfold tsg; norm_num]
    rw [abs_le] at a b ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, t1, t2, t3, o0]
  · rw [show tsg 2 = 1 from if_pos rfl]
    rw [abs_le] at a ⊢; constructor <;> linarith only [a.1, a.2, t1, t2, t3, o0]
  · have b := lenT_even hN bv h0 h1 sv () hk (h₀ := 0) zero_le_one hD
    rw [lenP_eq bv hN h0 h1 sv () zero_le_one hκ hD, e3] at b
    rw [show tsg κ = 0 from by unfold tsg; rw [if_neg (by omega), if_neg (by omega)]]
    rw [abs_le] at b ⊢; constructor <;> linarith only [b.1, b.2, t1, t2, t3, o0]

/-- **Nodes for any kinds.** `n₂ - n₁ = g`: surplus of edges tilted outwards; `t`: number of tilted edges. -/
theorem nodes_gen (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {E : Type} [Fintype E] (κ : E → ℕ) (hκ : ∀ e, κ e ≠ 3) (h5 : ∀ e, κ e ≤ 5) {D : ℕ} (hD : D < N) :
    |∑ e, lq N m θ w (κ e) D - w (N-1-D) * (2*Fintype.card E + (((univ.filter fun e => κ e = 2).card : ℝ) - (univ.filter fun e => κ e = 1).card)*(θ*(2*D/N - 1)))| ≤
      (univ.filter fun e => κ e ≠ 0).card * ((w (N-1-D) + ω)*(42*θ^2 + 34*θ*(2*m+1)/N + 240/(2*m+1)) + 96*ω) := by
  have e1 : ∑ e, tsg (κ e) = ((univ.filter fun e => κ e = 2).card : ℝ) - (univ.filter fun e => κ e = 1).card := by
    have h (e : E) : tsg (κ e) = (if κ e = 2 then 1 else 0) - if κ e = 1 then 1 else 0 := by unfold tsg; split_ifs <;> first | omega | norm_num
    rw [sum_congr rfl fun e _ => h e, sum_sub_distrib, sum_boole, sum_boole]
  have e2 : ∑ e, lq N m θ w (κ e) D - w (N-1-D) * (2*Fintype.card E + (((univ.filter fun e => κ e = 2).card : ℝ) - (univ.filter fun e => κ e = 1).card)*(θ*(2*D/N - 1))) = ∑ e, (lq N m θ w (κ e) D - w (N-1-D)*(2 + tsg (κ e)*(θ*(2*D/N - 1)))) := by
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_mul, e1, sum_const, card_univ, nsmul_eq_mul]; ring
  rw [e2]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => lq_loc hw hN h0 h1 hs (hκ e) (h5 e) hD).trans_eq ?_)
  rw [← sum_filter_add_sum_filter_not univ fun e => κ e ≠ 0, sum_congr rfl fun e he => if_neg (mem_filter.1 he).2, sum_const, nsmul_eq_mul, add_eq_left]
  exact sum_eq_zero fun e he => if_pos (not_not.1 (mem_filter.1 he).2)

/-- **Main nodes, local form.** -/
theorem nodes_loc (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {E : Type} [Fintype E] (κ : E → ℕ) (hκ : ∀ e, κ e ≤ 2) {g : ℕ}
    (k1 : (univ.filter fun e => κ e = 1).card = 5*g) (k2 : (univ.filter fun e => κ e = 2).card = 6*g) {D : ℕ} (hD : D < N) :
    |∑ e, lq N m θ w (κ e) D - w (N-1-D) * (2*Fintype.card E + g*θ*(2*D/N - 1))| ≤ g*((w (N-1-D) + ω)*(66*θ^2 + 34*θ*(2*m+1)/N + 400/(2*m+1)) + 160*ω) := by
  have h3 : ∑ e, lq N m θ w (κ e) D = (univ.filter fun e => κ e = 0).card * lq N m θ w 0 D + (5*g*lq N m θ w 1 D + 6*g*lq N m θ w 2 D) := by
    have h4 (e : E) : lq N m θ w (κ e) D = (if κ e = 0 then lq N m θ w 0 D else 0) + ((if κ e = 1 then lq N m θ w 1 D else 0) + if κ e = 2 then lq N m θ w 2 D else 0) := by
      have := hκ e; interval_cases κ e <;> simp
    rw [sum_congr rfl fun e _ => h4 e, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter, sum_const, sum_const, sum_const, k1, k2]
    simp only [nsmul_eq_mul]; push_cast; ring
  have h5 : ((univ.filter fun e => κ e = 0).card : ℝ) = Fintype.card E - 11*g := by
    have h6 : (univ.filter fun e => κ e = 0).card + ((univ.filter fun e => κ e = 1).card + (univ.filter fun e => κ e = 2).card) = Fintype.card E := by
      rw [← card_univ, ← card_union_of_disjoint (disjoint_filter.2 fun e _ h h' => by omega), ← card_union_of_disjoint (by
        rw [disjoint_union_right]; exact ⟨disjoint_filter.2 fun e _ h h' => by omega, disjoint_filter.2 fun e _ h h' => by omega⟩)]
      congr 1; ext e; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := hκ e; omega
    rw [k1, k2] at h6
    have : ((univ.filter fun e => κ e = 0).card : ℝ) + (5*g + 6*g) = Fintype.card E := by exact_mod_cast h6
    linarith
  have h8 := mul_le_mul_of_nonneg_left (leaf_loc hw hN h0 h1 hs hD) (Nat.cast_nonneg g : (0:ℝ) ≤ g)
  rw [← abs_of_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g)] at h8
  rw [h3, h5, show lq N m θ w 0 D = 2*w (N-1-D) from if_pos rfl]
  refine le_of_eq_of_le (congrArg _ ?_) h8
  ring

end LargeTrees.LongChains
