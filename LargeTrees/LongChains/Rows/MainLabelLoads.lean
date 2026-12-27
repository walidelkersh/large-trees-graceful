import LargeTrees.LongChains.Rows.MainCluster

/-!
# Classes 3/4: label loads of all main rows together

`lb κ j`: probability that a main variable of kind `κ` has depth block `j` (independent of the side and of the variable). `lb_shift`: neighbouring blocks have almost equal probabilities.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {c : Bool} {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ}

/-- At most two bases are sent to the same block. -/
theorem tpos_fiber (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {s : ℝ} (hs : |s| = 1) {q q' : ℕ} (h : tpos c N θ s q 0 = tpos c N θ s q' 0) : q' ≤ q + 1 := by
  by_contra hc
  have hq : (q:ℝ) + 2 ≤ q' := by exact_mod_cast (by omega : q + 2 ≤ q')
  have hd := (dsk_disp (c := c) (show (0:ℝ) < N by exact_mod_cast hN)).mono h0 (show (q:ℝ) ≤ q' by linarith) s hs
  unfold tpos at h
  have h2 : ((q:ℝ) + ⌊s*θ*dsk c N q⌋) = q' + ⌊s*θ*dsk c N q'⌋ := by exact_mod_cast (by linarith : (q:ℤ) + ⌊s*θ*dsk c N q⌋ = q' + ⌊s*θ*dsk c N q'⌋)
  have h3 := Int.floor_le (s*θ*dsk c N q'); have h4 := Int.lt_floor_add_one (s*θ*dsk c N q')
  have h5 := Int.floor_le (s*θ*dsk c N q); have h6 := Int.lt_floor_add_one (s*θ*dsk c N q)
  nlinarith [hd.1]

theorem tpos_count (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {s : ℝ} (hs : |s| = 1) (h : ℕ) (K : ℕ) (a : ℤ) : ((range K).filter fun k => tpos c N θ s ((k+h)/2) 0 = a).card ≤ 4 := by
  obtain ⟨S, hS⟩ : ∃ S, S = (range K).filter fun k => tpos c N θ s ((k+h)/2) 0 = a := ⟨_, rfl⟩
  rw [← hS]
  rcases S.eq_empty_or_nonempty with e | hne
  · rw [e]; exact Nat.zero_le _
  · obtain ⟨k₀, h2⟩ : ∃ k₀, k₀ = S.min' hne := ⟨_, rfl⟩
    have hk : k₀ ∈ S := h2 ▸ S.min'_mem hne
    have hsub : S ⊆ Ico k₀ (k₀+4) := fun k hk' => by
      have h3 : k₀ ≤ k := h2 ▸ S.min'_le k hk'
      rw [hS] at hk hk'
      have := tpos_fiber hN h0 h1 hs ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm)
      exact mem_Ico.2 ⟨h3, by omega⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

theorem tcnt_shift (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ B) {s : ℝ} (hs : |s| = 1) (h : ℕ) (j : ℤ) :
    |tcnt c N m θ s h w j - tcnt c N m θ s h w (j+1)| ≤ 8*B/(2*m+1) := by
  have B0 : 0 ≤ B := (hw 0).1.trans (hw 0).2
  have m0 : (0:ℝ) < 2*m+1 := by positivity
  have key (k : ℕ) : |(((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h)/2) e = j).card : ℝ) - ((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h)/2) e = j+1).card| ≤
      (if tpos c N θ s ((k+h)/2) 0 = j-m then 1 else 0) + if tpos c N θ s ((k+h)/2) 0 = j+m+1 then (1:ℝ) else 0 := by
    have e1 (i : ℤ) : (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h)/2) e = i).card : ℝ) = if i - m ≤ tpos c N θ s ((k+h)/2) 0 ∧ tpos c N θ s ((k+h)/2) 0 ≤ i + m then 1 else 0 := by
      split_ifs with h2
      · rw [show (Icc (-(m:ℤ)) m).filter (fun e => tpos c N θ s ((k+h)/2) e = i) = {i - tpos c N θ s ((k+h)/2) 0} from ext fun e => by
          rw [mem_filter, mem_Icc, mem_singleton]; unfold tpos at h2 ⊢; omega, card_singleton, Nat.cast_one]
      · rw [show (Icc (-(m:ℤ)) m).filter (fun e => tpos c N θ s ((k+h)/2) e = i) = ∅ from filter_eq_empty_iff.2 fun e he h3 => h2 (by
          rw [mem_Icc] at he; unfold tpos at h3 ⊢; omega), card_empty, Nat.cast_zero]
    rw [e1 j, e1 (j+1)]
    split_ifs <;> first | (exfalso; omega) | norm_num
  unfold tcnt
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos m0]
  refine div_le_div_of_nonneg_right ?_ m0.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ k ∈ range (2*N-1), |w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h)/2) e = j).card : ℝ) - w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos c N θ s ((k+h)/2) e = j+1).card : ℝ)| ≤
      B * ((if tpos c N θ s ((k+h)/2) 0 = j-m then 1 else 0) + if tpos c N θ s ((k+h)/2) 0 = j+m+1 then (1:ℝ) else 0) := fun k _ => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw k).1]
    exact mul_le_mul (hw k).2 (key k) (abs_nonneg _) B0
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have c1 (a : ℤ) : ∑ k ∈ range (2*N-1), (if tpos c N θ s ((k+h)/2) 0 = a then (1:ℝ) else 0) ≤ 4 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast tpos_count hN h0 h1 hs h (2*N-1) a
  nlinarith [c1 (j-m), c1 (j+m+1)]

/-- Block law of a main variable of kind `0`, `1` (`+`) or `2` (`-`). -/
def lb (N m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (κ j : ℕ) : ℝ := if κ = 0 then w (2*j) + w (2*j+1) else (tcnt (kc κ) N m θ (sgn κ 0) 0 w j + tcnt (kc κ) N m θ (sgn κ 1) 1 w ((N-1-j : ℕ)))/2

theorem labP_eq (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {V : Type} [Fintype V] [DecidableEq V] (v : V) {h₀ κ : ℕ} (hh : h₀ ≤ 1) (hκ : κ ≠ 3) {j : ℕ} (hj : j < N) :
    labP hw hN m θ κ h₀ v j = lb N m θ w κ j := by
  unfold lb labP
  split_ifs with h
  · subst h; exact lab0 hw hN v hh hj
  · exact labT hw hN h0 h1 hs v hh (by omega) hj

theorem lb_nn (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ j : ℕ} (hκ : κ ≠ 3) (hj : j < N) : 0 ≤ lb N m θ w κ j := by
  rw [← labP_eq hw hN h0 h1 hs () (h₀ := 0) zero_le_one hκ hj]
  have := mono (mlaw hw hN m Unit) (f := fun _ => 0) (g := fun z => ch (mblk N m θ κ ((0 + z.1.2) % 2) z.1.1 (z.2.1 ()) (z.2.2 ()) = j)) fun z => ch_nn _
  rwa [constant] at this

theorem lb_shift (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ j : ℕ} (hj : j+1 < N) : |lb N m θ w κ j - lb N m θ w κ (j+1)| ≤ 8*B/(2*m+1) + 2*ω := by
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 : 0 ≤ ω := hs.om0 h0
  unfold lb
  split_ifs with h
  · have hd (i : ℕ) (hi : i + 2 ≤ 2*N-1) : |w i - w (i+2)| ≤ ω := by
      by_cases h3 : i + 2 ≤ 2*N-2
      · refine hs.slow i (i+2) (by omega) h3 ?_
        have h4 : |((i:ℕ):ℝ) - ((i+2 : ℕ):ℝ)| = 2 := by push_cast; rw [show (i:ℝ) - (i+2) = -2 by ring, abs_neg]; norm_num
        have h5 : 0 ≤ min (i:ℝ) (2*N-i) := le_min (Nat.cast_nonneg _) (by have : ((i:ℕ):ℝ) ≤ ((2*N : ℕ):ℝ) := Nat.cast_le.2 (by omega); push_cast at this; linarith)
        rw [h4]; nlinarith [mul_nonneg h0 h5, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      · have z (k : ℕ) (hk : 2*N-3 ≤ k) : w k = 0 := by by_contra h6; have := hs.supp k h6; omega
        rw [z i (by omega), z (i+2) (by omega), sub_zero, abs_zero]; exact o0
    have a1 := abs_le.1 (hd (2*j) (by omega)); have a2 := abs_le.1 (hd (2*j+1) (by omega))
    rw [show 2*(j+1) = 2*j+2 by ring, show 2*j+2+1 = 2*j+1+2 by ring]
    have : 0 ≤ 8*B/(2*m+1) := by positivity
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · have hw' : ∀ k, 0 ≤ w k ∧ w k ≤ B := fun k => ⟨hs.nn k, hs.le k⟩
    have a1 := abs_le.1 (tcnt_shift (c := kc κ) (m := m) hN h0 h1 hw' (abs_sgn κ 0) 0 j)
    have a2 := abs_le.1 (tcnt_shift (c := kc κ) (m := m) hN h0 h1 hw' (abs_sgn κ 1) 1 ((N-1-(j+1) : ℕ):ℤ))
    rw [show (((N-1-(j+1) : ℕ):ℤ)) + 1 = ((N-1-j : ℕ):ℤ) by omega] at a2
    push_cast at a1 ⊢
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Reflection for untilted variables. -/
theorem lb_refl (hw : BaseW N w) (h0 : 0 ≤ θ) (hs : Slow N m θ w B ω) {j : ℕ} (hj : j < N) : |lb N m θ w 0 (N-1-j) - lb N m θ w 0 j| ≤ ω := by
  have o0 : 0 ≤ ω := hs.om0 h0
  unfold lb
  rw [if_pos rfl, if_pos rfl]
  have e1 : w (2*(N-1-j)) = w (2*j) := by rw [← hw.sym (2*j) (by omega)]; congr 1; omega
  rw [e1]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have z : w (2*0+1) = 0 := by by_contra h6; have := hs.supp _ h6; omega
    have z' : w (2*(N-1-0)+1) = 0 := by rw [show 2*(N-1-0)+1 = 2*N-1 by omega]; exact hw.top
    rw [z, z', sub_self, abs_zero]; exact o0
  · have e2 : w (2*(N-1-j)+1) = w (2*j-1) := by rw [← hw.sym (2*j-1) (by omega)]; congr 1; omega
    rw [e2, add_sub_add_left_eq_sub]
    by_cases h7 : 2*j+1 ≤ 2*N-2
    swap
    · have z : w (2*j-1) = 0 := by by_contra h6; have := hs.supp _ h6; omega
      have z' : w (2*j+1) = 0 := by rw [show 2*j+1 = 2*N-1 by omega]; exact hw.top
      rw [z, z', sub_self, abs_zero]; exact o0
    refine hs.slow _ _ (by omega) h7 ?_
    have h4 : |((2*j-1 : ℕ):ℝ) - ((2*j+1 : ℕ):ℝ)| = 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rw [show (2*(j:ℝ) - 1 - (2*j+1)) = -2 by ring, abs_neg]; norm_num
    have h5 : 0 ≤ min ((2*j-1 : ℕ):ℝ) (2*N-(2*j-1 : ℕ)) := le_min (Nat.cast_nonneg _) (by have : ((2*j-1 : ℕ):ℝ) ≤ ((2*N : ℕ):ℝ) := Nat.cast_le.2 (by omega); push_cast at this ⊢; linarith)
    rw [h4]; nlinarith [mul_nonneg h0 h5, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- Two opposite tilts. -/
theorem lb_pair (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ κ' : ℕ} (o : Opp κ κ') {j : ℕ} (hj : j < N) :
    |lb N m θ w κ j + lb N m θ w κ' j - 2*lb N m θ w 0 j| ≤ B*(12*θ^2 + 4/(2*m+1)) + 17*ω := by
  have h := labT_sum hw hN h0 h1 hs () () o (h₀ := 0) (h₀' := 0) zero_le_one zero_le_one hj
  rwa [labP_eq hw hN h0 h1 hs () zero_le_one (by unfold Opp at o; omega) hj, labP_eq hw hN h0 h1 hs () zero_le_one (by unfold Opp at o; omega) hj] at h

/-- Every variable has one block. -/
theorem lb_total (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ : ℕ} (hκ : κ ≠ 3) : ∑ j ∈ range N, lb N m θ w κ j ≤ 1 := by
  rw [sum_congr rfl fun j hj => (labP_eq hw hN h0 h1 hs () (h₀ := 0) zero_le_one hκ (mem_range.1 hj)).symm]
  unfold labP
  rw [← mean_sum]
  refine (mono _ (g := fun _ => 1) fun z => ?_).trans_eq (constant _ _)
  dsimp only
  generalize mblk N m θ κ ((0 + z.1.2) % 2) z.1.1 (z.2.1 ()) (z.2.2 ()) = x
  by_cases hx : x < N
  · rw [sum_eq_single x (fun j _ h => ch_not fun h2 => h h2.symm) fun h => absurd (mem_range.2 hx) h, ch_of rfl]
  · rw [sum_eq_zero fun j hj => ch_not (p := x = j) fun h2 => hx (h2.trans_lt (mem_range.1 hj))]; exact zero_le_one

/-- **Density of a tilted hub child.** -/
theorem lb_even (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ : ℕ} (hκ : κ = 4 ∨ κ = 5) {j : ℕ} (hj : j < N) :
    |lb N m θ w κ j - w (2*j)*(2 - sgn κ 0*(θ*(1 - 2*j/N)))| ≤ w (2*j)*(18*θ^2 + 37*(θ*(2*m+1)/N) + 6/(2*m+1)) + 11*ω := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have w0 := hs.nn (2*j)
  have o : sgn κ 0 = 1 ∧ sgn κ 1 = -1 ∨ sgn κ 0 = -1 ∧ sgn κ 1 = 1 := by
    rcases hκ with rfl | rfl
    · exact .inl ⟨if_pos (.inr ⟨by omega, by omega⟩), if_neg (by omega)⟩
    · exact .inr ⟨if_neg (by omega), if_pos (.inr ⟨by omega, by omega⟩)⟩
  have ek : kc κ = true := by rcases hκ with rfl | rfl <;> rfl
  have a := tcnt_one (c := true) (j := j) hN h0 h1 hs (s := sgn κ 0) (by rcases o with o | o; exacts [.inl o.1, .inr o.1]) zero_le_one
  have b := tcnt_one (c := true) (j := N-1-j) hN h0 h1 hs (s := sgn κ 1) (by rcases o with o | o; exacts [.inr o.2, .inl o.2]) le_rfl
  have sl (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ N) : slk true N x = (1 - 2*x/N)/2 := by
    show slope (2*N) x/2 = _
    rw [slope_left (by linarith) (by linarith) x0]; congr 1; field_simp; ring
  rw [sl _ (Nat.cast_nonneg _) (by exact_mod_cast hj.le)] at a
  rw [sl _ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : N-1-j ≤ N)), show w (2*(N-1-j)) = w (2*j) by rw [← hw.sym (2*j) (by omega)]; congr 1; omega,
    show (1 - 2*((N-1-j : ℕ):ℝ)/N)/2 = -((1 - 2*j/N)/2) + 1/N by rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; field_simp; ring] at b
  have e0 : θ/N ≤ θ*(2*m+1)/N := div_le_div_of_nonneg_right (le_mul_of_one_le_right h0 (by linarith)) N0.le
  have e1 := mul_le_mul_of_nonneg_left e0 w0
  have e2 : 0 ≤ w (2*j)*(θ/N) := by positivity
  unfold lb; rw [if_neg (by omega), ek]
  generalize tcnt true N m θ (sgn κ 0) 0 w j = p at *
  generalize tcnt true N m θ (sgn κ 1) 1 w ((N-1-j : ℕ)) = q at *
  generalize 1 - 2*(j:ℝ)/N = z at *
  rw [show θ*(-(z/2) + 1/N) = -(θ*z/2) + θ/N by ring] at b
  rw [show θ*(z/2) = θ*z/2 by ring] at a
  rw [abs_le] at a b ⊢
  rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩ <;> rw [o1] at a ⊢ <;> rw [o2] at b <;> constructor <;> linarith only [a.1, a.2, b.1, b.2, e1, e2]

section cover
variable {b T H : ℕ}

/-- Label probability of a main variable of kind `κ` and type `β` (`clus_lab`). -/
def den (N m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (b T κ : ℕ) (β : Bool) (x : ℕ) : ℝ := if T ≤ x ∧ x < T + N*b then lb N m θ w κ (tb N β ((x - T)/b)) / b else 0

theorem tb_lt (β : Bool) {j : ℕ} (hj : j < N) : tb N β j < N := by unfold tb; split_ifs <;> omega

theorem den_nn (hw : BaseW N w) (hN : 0 < N) (hb : 0 < b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ : ℕ} (hκ : κ ≠ 3) (β : Bool) (x : ℕ) : 0 ≤ den N m θ w b T κ β x := by
  unfold den; split_ifs with h
  · exact div_nonneg (lb_nn hw hN h0 h1 hs hκ (tb_lt β ((Nat.div_lt_iff_lt_mul hb).2 (by omega)))) (Nat.cast_nonneg _)
  · exact le_rfl

/-- The block of a label. -/
theorem den_at (hb : 0 < b) (κ : ℕ) (β : Bool) {j r : ℕ} (hj : j < N) (hr : r < b) : den N m θ w b T κ β (T+(j*b+r)) = lb N m θ w κ (tb N β j) / b := by
  have e0 : j*b + r < N*b := by
    calc j*b + r < j*b + b := by omega
      _ = (j+1)*b := by ring
      _ ≤ N*b := Nat.mul_le_mul_right b hj
  unfold den
  rw [if_pos (by omega), show T+(j*b+r) - T = b*j + r by rw [mul_comm b]; omega, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, add_zero]

/-- **Mirror images.** The labels `H-1-x` and `H-x` of the sides of a gadget have the reflected block law, up to one block. -/
theorem den_mirror (hN : 0 < N) (hb : 0 < b) (hH : N*b + 2*T = H) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) (κ : ℕ) (β : Bool) {j r : ℕ} (hj : j < N) (hr : r < b) :
    den N m θ w b T κ β (H-1-(T+(j*b+r))) = lb N m θ w κ (tb N (!β) j) / b ∧
    ((0 < j ∨ 0 < r) → |den N m θ w b T κ β (H-(T+(j*b+r))) - lb N m θ w κ (tb N (!β) j) / b| ≤ (8*B/(2*m+1) + 2*ω)/b) ∧ (j = 0 ∧ r = 0 → den N m θ w b T κ β (H-(T+(j*b+r))) = 0) := by
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 : 0 ≤ ω := hs.om0 h0
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have e0 (i r' : ℕ) (hi : i < N) (hr' : r' < b) : N*b = (N-1-i)*b + i*b + b := by
    calc N*b = ((N-1-i) + i + 1)*b := by congr 1; omega
      _ = _ := by ring
  have tt (i : ℕ) (hi : i < N) : tb N β (N-1-i) = tb N (!β) i := by unfold tb; cases β <;> simp; omega
  have q1 (i r' : ℕ) (hi : i < N) (hr' : r' < b) : den N m θ w b T κ β (H-1-(T+(i*b+r'))) = lb N m θ w κ (tb N (!β) i) / b := by
    have h2 := e0 i r' hi hr'
    rw [show H-1-(T+(i*b+r')) = T+((N-1-i)*b+(b-1-r')) by omega, den_at hb κ β (by omega) (by omega), tt i hi]
  refine ⟨q1 j r hj hr, fun hp => ?_, fun hp => ?_⟩
  · by_cases hr0 : 0 < r
    · rw [show H-(T+(j*b+r)) = H-1-(T+(j*b+(r-1))) by have := e0 j r hj hr; omega, q1 j (r-1) hj (by omega), sub_self, abs_zero]; positivity
    · have hj0 : 0 < j := by omega
      have e3 : j*b = (j-1)*b + b := by
        calc j*b = ((j-1)+1)*b := by congr 1; omega
          _ = _ := by ring
      rw [show H-(T+(j*b+r)) = H-1-(T+((j-1)*b+(b-1))) by have := e0 j r hj hr; omega, q1 (j-1) (b-1) (by omega) (by omega), ← sub_div, abs_div, abs_of_pos b0]
      refine div_le_div_of_nonneg_right ?_ b0.le
      unfold tb
      cases β
      · simp only [Bool.not_false, if_true]
        have := lb_shift (κ := κ) hN h0 h1 hs (j := N-1-j) (by omega)
        rw [show N-1-(j-1) = N-1-j+1 by omega, abs_sub_comm]; exact this
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        have := lb_shift (κ := κ) hN h0 h1 hs (j := j-1) (by omega)
        rwa [show j-1+1 = j by omega] at this
  · obtain ⟨rfl, rfl⟩ := hp
    unfold den; rw [if_neg (by omega)]
/-- Number of labels of kind `κ` and type `β`; the sides of a centre have the other type. -/
def lcnt {O G : Type} [Fintype O] [Fintype G] (κo : O → ℕ) (βo : O → Bool) (κg : G → ℕ) (βg : G → Bool) (κ : ℕ) (β : Bool) : ℕ :=
  (univ.filter fun o => κo o = κ ∧ βo o = β).card + ((univ.filter fun g => κg g = κ ∧ βg g = β).card + 2*(univ.filter fun g => κg g = κ ∧ βg g = !β).card)

theorem lcnt_sum {O G : Type} [Fintype O] [Fintype G] {κo : O → ℕ} {βo : O → Bool} {κg : G → ℕ} {βg : G → Bool} (ko : ∀ o, κo o ≠ 3 ∧ κo o ≤ 5) (kg : ∀ g, κg g ≠ 3 ∧ κg g ≤ 5) (F : ℕ → Bool → ℝ) :
    ∑ o, F (κo o) (βo o) + ∑ g, (F (κg g) (βg g) + 2*F (κg g) (!βg g)) = ∑ κ ∈ ({0,1,2,4,5} : Finset ℕ), (lcnt κo βo κg βg κ false * F κ false + lcnt κo βo κg βg κ true * F κ true) := by
  have one (k : ℕ) (hk : k ≠ 3 ∧ k ≤ 5) (b : Bool) : F k b = ∑ κ ∈ ({0,1,2,4,5} : Finset ℕ), ((if k = κ ∧ b = false then 1 else 0) * F κ false + (if k = κ ∧ b = true then 1 else 0) * F κ true) := by
    have : k ∈ ({0,1,2,4,5} : Finset ℕ) := by simp; omega
    rw [sum_eq_single k (fun κ _ h => by rw [if_neg fun h2 => h h2.1.symm, if_neg fun h2 => h h2.1.symm]; ring) fun h => absurd this h]
    cases b <;> simp
  have nb (b : Bool) : ((!b) = false ↔ b = !false) ∧ ((!b) = true ↔ b = !true) := by cases b <;> decide
  have s1 {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] : ∑ x, (if P x then (1:ℝ) else 0) = (univ.filter P).card := sum_boole _ _
  have so {X : Type} [Fintype X] (k : X → ℕ) (b : X → Bool) (hk : ∀ x, k x ≠ 3 ∧ k x ≤ 5) : ∑ x, F (k x) (b x) = ∑ κ ∈ ({0,1,2,4,5} : Finset ℕ), (((univ.filter fun x => k x = κ ∧ b x = false).card : ℝ) * F κ false + ((univ.filter fun x => k x = κ ∧ b x = true).card : ℝ) * F κ true) := by
    rw [sum_congr rfl fun x _ => one _ (hk x) (b x), sum_comm]
    refine sum_congr rfl fun κ _ => ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_mul]
    exact congrArg₂ (· + ·) (congrArg (· * _) ((s1 _).trans (by congr))) (congrArg (· * _) ((s1 _).trans (by congr)))
  rw [sum_add_distrib, ← mul_sum, so κo βo ko, so κg βg kg, so κg (fun g => !βg g) kg, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun κ _ => ?_
  simp only [(nb _).1, (nb _).2]
  unfold lcnt; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **Coverage of the labels by all main rows.** `O`: ordinary variables, `G`: centres of gadgets, whose sides are counted too. The tilts are balanced for each type; `P`: bound of the number of balanced pairs. -/
theorem main_cover (hw : BaseW N w) (hN : 0 < N) (hb : 0 < b) (hH : N*b + 2*T = H) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {O G : Type} [Fintype O] [Fintype G]
    (κo : O → ℕ) (βo : O → Bool) (κg : G → ℕ) (βg : G → Bool) (ko : ∀ o, κo o ≠ 3 ∧ κo o ≤ 5) (kg : ∀ g, κg g ≠ 3 ∧ κg g ≤ 5)
    (b1 : ∀ β, lcnt κo βo κg βg 1 β = lcnt κo βo κg βg 2 β) (b4 : ∀ β, lcnt κo βo κg βg 4 β = lcnt κo βo κg βg 5 β)
    {P : ℝ} (hP : (lcnt κo βo κg βg 1 false + lcnt κo βo κg βg 1 true + (lcnt κo βo κg βg 4 false + lcnt κo βo κg βg 4 true) : ℝ) ≤ P)
    {j r : ℕ} (hj : j < N) (hr : r < b) :
    let x := T + (j*b+r); let n : ℝ := Fintype.card O + 3*Fintype.card G
    let cov := ∑ o, den N m θ w b T (κo o) (βo o) x + ∑ g, (den N m θ w b T (κg g) (βg g) x + den N m θ w b T (κg g) (βg g) (H-x) + den N m θ w b T (κg g) (βg g) (H-1-x))
    let err := (3*n*ω + P*(B*(12*θ^2 + 4/(2*m+1)) + 19*ω) + Fintype.card G * (8*B/(2*m+1)))/b
    cov ≤ n * lb N m θ w 0 j / b + err ∧ (0 < j ∨ 0 < r → n * lb N m θ w 0 j / b - err ≤ cov) := by
  intro x n cov err
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 : 0 ≤ ω := hs.om0 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → Bool → ℝ, ℓ = fun κ β => lb N m θ w κ (tb N β j) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = B*(12*θ^2 + 4/(2*m+1)) + 17*ω := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 8*B/(2*m+1) := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by rw [hF]; positivity
  have z0 (β) : |ℓ 0 β - lb N m θ w 0 j| ≤ ω := by
    rw [hℓ]; dsimp only; unfold tb
    cases β
    · simpa using o0
    · simpa using lb_refl hw h0 hs hj
  have z1 (β) {κ κ' : ℕ} (o : Opp κ κ') : |ℓ κ β + ℓ κ' β - 2*lb N m θ w 0 j| ≤ E + 2*ω := by
    have a1 : |ℓ κ β + ℓ κ' β - 2*ℓ 0 β| ≤ E := by rw [hℓ, hE]; exact lb_pair hw hN h0 h1 hs o (tb_lt β hj)
    have a2 := z0 β
    rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  -- replace the mirror images
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ o, ℓ (κo o) (βo o) + ∑ g, (ℓ (κg g) (βg g) + 2*ℓ (κg g) (!βg g)) := ⟨_, rfl⟩
  have up : cov ≤ (S + Fintype.card G * (F + 2*ω))/b := by
    have h2 : ∀ g ∈ (univ : Finset G), den N m θ w b T (κg g) (βg g) x + den N m θ w b T (κg g) (βg g) (H-x) + den N m θ w b T (κg g) (βg g) (H-1-x) ≤ (ℓ (κg g) (βg g) + 2*ℓ (κg g) (!βg g))/b + (F + 2*ω)/b := fun g _ => by
      obtain ⟨m1, m2, m3⟩ := den_mirror hN hb hH h0 h1 hs (κg g) (βg g) hj hr
      have e1 : den N m θ w b T (κg g) (βg g) x = ℓ (κg g) (βg g) / b := by rw [hℓ]; exact den_at hb _ _ hj hr
      have e2 : den N m θ w b T (κg g) (βg g) (H-1-x) = ℓ (κg g) (!βg g) / b := by rw [hℓ]; exact m1
      have e3 : den N m θ w b T (κg g) (βg g) (H-x) ≤ ℓ (κg g) (!βg g) / b + (F + 2*ω)/b := by
        rw [hF, hℓ]
        by_cases hp : 0 < j ∨ 0 < r
        · linarith [(abs_le.1 (m2 hp)).2]
        · rw [show den N m θ w b T (κg g) (βg g) (H-x) = 0 from m3 (by omega)]
          exact add_nonneg (div_nonneg (lb_nn hw hN h0 h1 hs (kg g).1 (tb_lt _ hj)) b0.le) (by positivity)
      rw [e1, e2, add_div]; linarith [show 2*ℓ (κg g) (!βg g)/b = ℓ (κg g) (!βg g)/b + ℓ (κg g) (!βg g)/b by ring]
    have h3 : ∑ o, den N m θ w b T (κo o) (βo o) x = (∑ o, ℓ (κo o) (βo o))/b := by rw [sum_div, hℓ]; exact sum_congr rfl fun o _ => den_at hb _ _ hj hr
    show ∑ o, den N m θ w b T (κo o) (βo o) x + _ ≤ _
    rw [h3, hS]
    refine (_root_.add_le_add_left (sum_le_sum h2) _).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div]; ring
  have lo (hp : 0 < j ∨ 0 < r) : (S - Fintype.card G * (F + 2*ω))/b ≤ cov := by
    have h2 : ∀ g ∈ (univ : Finset G), (ℓ (κg g) (βg g) + 2*ℓ (κg g) (!βg g))/b - (F + 2*ω)/b ≤ den N m θ w b T (κg g) (βg g) x + den N m θ w b T (κg g) (βg g) (H-x) + den N m θ w b T (κg g) (βg g) (H-1-x) := fun g _ => by
      obtain ⟨m1, m2, m3⟩ := den_mirror hN hb hH h0 h1 hs (κg g) (βg g) hj hr
      have e1 : den N m θ w b T (κg g) (βg g) x = ℓ (κg g) (βg g) / b := by rw [hℓ]; exact den_at hb _ _ hj hr
      have e2 : den N m θ w b T (κg g) (βg g) (H-1-x) = ℓ (κg g) (!βg g) / b := by rw [hℓ]; exact m1
      have e3 : ℓ (κg g) (!βg g) / b - (F + 2*ω)/b ≤ den N m θ w b T (κg g) (βg g) (H-x) := by rw [hF, hℓ]; linarith [(abs_le.1 (m2 hp)).1]
      rw [e1, e2, add_div]; linarith [show 2*ℓ (κg g) (!βg g)/b = ℓ (κg g) (!βg g)/b + ℓ (κg g) (!βg g)/b by ring]
    have h3 : ∑ o, den N m θ w b T (κo o) (βo o) x = (∑ o, ℓ (κo o) (βo o))/b := by rw [sum_div, hℓ]; exact sum_congr rfl fun o _ => den_at hb _ _ hj hr
    show _ ≤ ∑ o, den N m θ w b T (κo o) (βo o) x + _
    rw [h3, hS]
    refine le_trans (le_of_eq ?_) (_root_.add_le_add_left (sum_le_sum h2) _)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div]; ring
  -- evaluate `S`
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = lb N m θ w 0 j := ⟨_, rfl⟩
  rw [← hZ] at z0 z1 ⊢
  obtain ⟨k, hk⟩ : ∃ k : ℕ → Bool → ℝ, k = fun κ β => (lcnt κo βo κg βg κ β : ℝ) := ⟨_, rfl⟩
  have k0 (κ β) : 0 ≤ k κ β := by rw [hk]; exact Nat.cast_nonneg _
  have B1 (β) : k 2 β = k 1 β := by rw [hk]; dsimp only; rw [b1]
  have B4 (β) : k 5 β = k 4 β := by rw [hk]; dsimp only; rw [b4]
  have PP : k 1 false + k 1 true + (k 4 false + k 4 true) ≤ P := by rw [hk]; exact hP
  have sS : S = ∑ κ ∈ ({0,1,2,4,5} : Finset ℕ), (k κ false * ℓ κ false + k κ true * ℓ κ true) := by rw [hS, hk]; exact lcnt_sum ko kg ℓ
  have sn : n = ∑ κ ∈ ({0,1,2,4,5} : Finset ℕ), (k κ false * 1 + k κ true * 1) := by
    rw [hk]; refine Eq.trans ?_ (lcnt_sum ko kg fun _ _ => 1)
    show (Fintype.card O : ℝ) + 3*Fintype.card G = _
    simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  have five (f : ℕ → ℝ) : ∑ κ ∈ ({0,1,2,4,5} : Finset ℕ), f κ = f 0 + (f 1 + (f 2 + (f 4 + f 5))) := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [five] at sS sn
  simp only [B1, B4, mul_one] at sS sn
  have E0 : 0 ≤ E + 2*ω := (abs_nonneg _).trans (z1 false (.inl ⟨rfl, rfl⟩))
  have n0 : 0 ≤ n := by rw [sn]; linarith only [k0 0 false, k0 0 true, k0 1 false, k0 1 true, k0 4 false, k0 4 true]
  have nG : 3*(Fintype.card G : ℝ) ≤ n := by show _ ≤ (Fintype.card O : ℝ) + 3*Fintype.card G; linarith only [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card O)]
  have main : |S - n*Z| ≤ n*ω + P*(E+2*ω) := by
    have y0 (β) := mul_le_mul_of_nonneg_left (z0 β) (k0 0 β)
    have y1 (β) := mul_le_mul_of_nonneg_left (z1 β (.inl ⟨rfl, rfl⟩ : Opp 1 2)) (k0 1 β)
    have y4 (β) := mul_le_mul_of_nonneg_left (z1 β (.inr ⟨rfl, rfl⟩ : Opp 4 5)) (k0 4 β)
    have ab (β) (κ) (x : ℝ) : k κ β * |x| = |k κ β * x| := by rw [abs_mul, abs_of_nonneg (k0 κ β)]
    simp only [ab] at y0 y1 y4
    have p1 := mul_le_mul_of_nonneg_right PP E0
    have p2 : (k 0 false + k 0 true)*ω ≤ n*ω := mul_le_mul_of_nonneg_right (by rw [sn]; linarith only [k0 1 false, k0 1 true, k0 4 false, k0 4 true]) o0
    have e : S - n*Z = k 0 false * (ℓ 0 false - Z) + k 0 true * (ℓ 0 true - Z) + (k 1 false * (ℓ 1 false + ℓ 2 false - 2*Z) + k 1 true * (ℓ 1 true + ℓ 2 true - 2*Z)) + (k 4 false * (ℓ 4 false + ℓ 5 false - 2*Z) + k 4 true * (ℓ 4 true + ℓ 5 true - 2*Z)) := by rw [sS, sn]; ring
    rw [e]
    have a1 := abs_le.1 (y0 false); have a2 := abs_le.1 (y0 true); have a3 := abs_le.1 (y1 false); have a4 := abs_le.1 (y1 true); have a5 := abs_le.1 (y4 false); have a6 := abs_le.1 (y4 true)
    rw [abs_le]; constructor
    · linarith only [p1, p2, a1.1, a2.1, a3.1, a4.1, a5.1, a6.1]
    · linarith only [p1, p2, a1.2, a2.2, a3.2, a4.2, a5.2, a6.2]
  have fin : n*ω + P*(E+2*ω) + Fintype.card G * (F + 2*ω) ≤ 3*n*ω + P*(B*(12*θ^2 + 4/(2*m+1)) + 19*ω) + Fintype.card G * (8*B/(2*m+1)) := by
    rw [hE, ← hF]
    generalize B*(12*θ^2 + 4/(2*m+1)) = Q
    have v1 := mul_nonneg n0 o0; have v2 := mul_le_mul_of_nonneg_right nG o0
    clear * - v1 v2
    linarith
  obtain ⟨m1, m2⟩ := abs_le.1 main
  have r1 : S + Fintype.card G * (F + 2*ω) ≤ n*Z + (3*n*ω + P*(B*(12*θ^2 + 4/(2*m+1)) + 19*ω) + Fintype.card G * (8*B/(2*m+1))) := by
    refine le_trans ?_ (_root_.add_le_add_left fin _); clear_value n; clear * - m2; linarith
  have r2 : n*Z - (3*n*ω + P*(B*(12*θ^2 + 4/(2*m+1)) + 19*ω) + Fintype.card G * (8*B/(2*m+1))) ≤ S - Fintype.card G * (F + 2*ω) := by
    refine (sub_le_sub_left fin _).trans ?_; clear_value n; clear * - m1; linarith
  constructor
  · refine up.trans ?_
    show _ ≤ n * Z / b + (3*n*ω + P*(B*(12*θ^2 + 4/(2*m+1)) + 19*ω) + Fintype.card G * (8*B/(2*m+1))) / b
    rw [← add_div]; exact div_le_div_of_nonneg_right r1 b0.le
  · intro hp
    refine le_trans ?_ (lo hp)
    show n * Z / b - (3*n*ω + P*(B*(12*θ^2 + 4/(2*m+1)) + 19*ω) + Fintype.card G * (8*B/(2*m+1))) / b ≤ _
    rw [← sub_div]; exact div_le_div_of_nonneg_right r2 b0.le
end cover

end LargeTrees.LongChains
