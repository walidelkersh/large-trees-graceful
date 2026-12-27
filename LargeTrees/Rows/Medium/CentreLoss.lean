import LargeTrees.Rows.Loss

/-!
# Good centres after the loss of a few copies

Rejected sites lose all their copies. The other copies, with the weights of every group scaled back to one, are still good centres.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C C' : Type} [Fintype C] [Fintype C'] {m : ℕ} {u : C → Fin (m+1)} {Uc : C → Prop} {ι : C' → C}

/-- `ι` lists the copies that are not rejected. -/
structure Kept (ι : C' → C) (Uc : C → Prop) : Prop where
  inj : Injective ι
  mem : ∀ c, (∃ c', ι c' = c) ↔ ¬ Uc c

theorem Kept.sum (h : Kept ι Uc) (f : C → ℝ) : ∑ c, f (ι c) = ∑ c, if ¬ Uc c then f c else 0 := by
  rw [← sum_filter, ← sum_image (f:=f) (g:=ι) (s:=univ) fun c _ c' _ he => h.inj he]
  refine sum_congr ?_ fun _ _ => rfl
  ext c
  rw [mem_filter, mem_image, ← h.mem c]
  simp

/-- Extend a kernel by zero. -/
def xk (ι : C' → C) (K : ℕ → Fin (m+1) → C' → ℝ) (j : ℕ) (x : Fin (m+1)) (c : C) : ℝ := if h : ∃ c', ι c' = c then K j x h.choose else 0

omit [Fintype C] in
theorem Kept.xk (h : Kept ι Uc) (K : ℕ → Fin (m+1) → C' → ℝ) (j : ℕ) (x : Fin (m+1)) (c : C') : Rows.xk ι K j x (ι c) = K j x c := by
  have h1 : ∃ c', ι c' = ι c := ⟨c, rfl⟩
  unfold Rows.xk
  rw [dif_pos h1, h.inj h1.choose_spec]

omit [Fintype C] in
theorem Kept.xk0 (h : Kept ι Uc) (K : ℕ → Fin (m+1) → C' → ℝ) (j : ℕ) (x : Fin (m+1)) {c : C} (hc : Uc c) : Rows.xk ι K j x c = 0 :=
  dif_neg fun h1 => (h.mem c).1 h1 hc

theorem Kept.flow (hk : Kept ι Uc) (K : ℕ → Fin (m+1) → C' → ℝ) (F : Fin (m+1) → ℝ) (n : ℕ) :
    Rows.flow (fun c => u (ι c)) K F n = Rows.flow u (Rows.xk ι K) F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    show adv _ _ _ y = adv _ _ _ y
    rw [ih]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    have h := hk.sum fun c => if x.val + y.val = 2 * (u c).val then Rows.xk ι K n x c else 0
    refine Eq.trans (sum_congr rfl fun c _ => ?_) (h.trans (sum_congr rfl fun c _ => ?_))
    · dsimp only
      rw [hk.xk]
    · by_cases h1 : Uc c
      · rw [if_neg (not_not.2 h1), hk.xk0 _ _ _ h1, ite_self]
      · rw [if_pos h1]

theorem flow_scale (a : ℝ) (K : ℕ → Fin (m+1) → C → ℝ) (F : Fin (m+1) → ℝ) (n : ℕ) (y : Fin (m+1)) :
    flow u (fun j x c => a * K j x c) F n y = a^n * flow u K F n y := by
  induction n generalizing y with
  | zero => simp [flow]
  | succ n ih =>
    show adv _ _ _ y = _ * adv _ _ _ y
    unfold adv
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ih, pow_succ, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    split <;> ring

variable {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ ν : ℝ}

/-- Rejected share of a group. -/
def rj (θ : C → ℝ) (G : ℕ → Finset C) (Uc : C → Prop) (j : ℕ) : ℝ := ∑ c ∈ G j, if Uc c then θ c else 0

/-- Rescaled weights. -/
def rs (θ : C → ℝ) (G : ℕ → Finset C) (Uc : C → Prop) (L : ℕ) (c : C) : ℝ := ∑ j ∈ range L, if c ∈ G j then θ c / (1 - rj θ G Uc j) else 0

/-- The other copies of a group. -/
def kg (G : ℕ → Finset C) (ι : C' → C) (j : ℕ) : Finset C' := univ.filter fun c => ι c ∈ G j

omit [Fintype C] in
theorem rs_eq (hd : ∀ i < L, ∀ j < i, Disjoint (G j) (G i)) {j : ℕ} (hj : j < L) {c : C} (hc : c ∈ G j) :
    rs θ G Uc L c = θ c / (1 - rj θ G Uc j) := by
  unfold rs
  rw [sum_eq_single j (fun i hi hij => if_neg fun h => ?_) (fun h => absurd (mem_range.2 hj) h), if_pos hc]
  rcases Nat.lt_or_ge i j with h1 | h1
  · exact disjoint_left.1 (hd j hj i h1) h hc
  · exact disjoint_left.1 (hd i (mem_range.1 hi) j (by omega)) hc h

omit [Fintype C] in
theorem rs_le (h0 : ∀ c, 0 ≤ θ c) (hd : ∀ i < L, ∀ j < i, Disjoint (G j) (G i)) (hs : ∀ j < L, rj θ G Uc j ≤ ν) (hν1 : ν < 1) (c : C) :
    0 ≤ rs θ G Uc L c ∧ rs θ G Uc L c ≤ (1 - ν)⁻¹ * θ c := by
  have h1 : 0 < 1 - ν := by linarith
  by_cases h : ∃ j < L, c ∈ G j
  · obtain ⟨j, hj, hc⟩ := h
    have h2 := hs j hj
    have h3 : 0 < 1 - rj θ G Uc j := by linarith
    rw [rs_eq hd hj hc, div_eq_inv_mul]
    exact ⟨mul_nonneg (inv_nonneg.2 h3.le) (h0 c), mul_le_mul_of_nonneg_right (inv_anti₀ h1 (by linarith)) (h0 c)⟩
  · push_neg at h
    have h2 : rs θ G Uc L c = 0 := sum_eq_zero fun j hj => if_neg (h j (mem_range.1 hj))
    rw [h2]
    exact ⟨le_rfl, mul_nonneg (inv_nonneg.2 h1.le) (h0 c)⟩

/-- **Good centres after rejections.** -/
theorem Centres.drop (hk₀ : Kept ι Uc) (h : Centres u θ G L p l r ε c₀) (hu : Upp u θ G L p) (hl : 2*p ≤ l) (hν : 0 ≤ ν) (hs : ∀ j < L, rj θ G Uc j ≤ ν)
    (hν1 : ν < 1) (hν2 : 5/6 ≤ (1 - ν)^L) :
    Centres (fun c => u (ι c)) (fun c => rs θ G Uc L (ι c)) (kg G ι) L p l r ((1 - ν)⁻¹ * ε) (c₀ - l * (6*ν)) := by
  have h1 : 0 < 1 - ν := by linarith
  have hrs := rs_le (Uc:=Uc) h.nn h.dis hs hν1
  have ha : 1 ≤ (1 - ν)⁻¹ := (one_le_inv₀ h1).2 (by linarith)
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hsum (j : ℕ) (g : C → ℝ) : ∑ c ∈ kg G ι j, g (ι c) = ∑ c ∈ G j, if Uc c then 0 else g c := by
    unfold kg
    rw [sum_filter]
    refine (hk₀.sum fun c => if c ∈ G j then g c else 0).trans ?_
    rw [← sum_subset (subset_univ (G j)) fun c _ hc => by rw [if_neg hc, ite_self]]
    refine sum_congr rfl fun c hc => ?_
    rw [if_pos hc]
    by_cases h2 : Uc c <;> simp [h2]
  -- kernels
  have hk {i j : ℕ} (hij : i + j < L) (b : ℕ → Finset (Fin (m+1))) (x : Fin (m+1)) (c : C) :
      xk ι (ker (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) (fun c => u (ι c)) b) j x c =
        if Uc c then 0 else if c ∈ G (i+j) ∧ u c ∈ b j then rs θ G Uc L c else 0 := by
    by_cases h2 : Uc c
    · rw [hk₀.xk0 _ _ _ h2, if_pos h2]
    · obtain ⟨c', rfl⟩ := (hk₀.mem c).2 h2
      rw [hk₀.xk, if_neg h2]
      unfold ker kg
      simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun c => (hrs (ι c)).1, fun j hj => ?_, fun i hi j hj => ?_, fun j hj a => ?_, fun i n hn hp x y => ?_, fun i hi z hz hk' s t hs' ht' => ?_⟩
  · rw [hsum j fun c => rs θ G Uc L c]
    have h2 := hs j hj
    have h3 : 0 < 1 - rj θ G Uc j := by linarith
    have h4 : ∑ c ∈ G j, (if Uc c then 0 else rs θ G Uc L c) = (∑ c ∈ G j, θ c - ∑ c ∈ G j, if Uc c then θ c else 0) / (1 - rj θ G Uc j) := by
      rw [← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun c hc => ?_
      rw [rs_eq h.dis hj hc]
      split <;> simp
    rw [h4, h.one j hj]
    exact div_self h3.ne'
  · exact disjoint_left.2 fun c h2 h3 => disjoint_left.1 (h.dis i hi j hj) (mem_filter.1 h2).2 (mem_filter.1 h3).2
  · rw [hsum j fun c => if u c = a then rs θ G Uc L c else 0]
    refine le_trans (sum_le_sum fun c _ => ?_) ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (h.pt j hj a) (inv_nonneg.2 h1.le)))
    have h3 := mul_nonneg (inv_nonneg.2 h1.le) (h.nn c)
    by_cases h2 : Uc c <;> by_cases h4 : u c = a <;> simp only [h2, h4, if_true, if_false, mul_zero, le_refl]
    · exact h3
    · exact (hrs c).2
  · rw [hk₀.flow]
    let K : ℕ → Fin (m+1) → C → ℝ := ker θ (fun j => G (i+j)) u (allb m)
    have hK (j x c) : 0 ≤ K j x c := ker_nonneg h.nn j x c
    let K' : ℕ → Fin (m+1) → C → ℝ := fun j x c => if j < n then xk ι (ker (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) (fun c => u (ι c)) (allb m)) j x c else 0
    have h2 : flow u (xk ι (ker (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) (fun c => u (ι c)) (allb m))) (dl x) n =
        flow u K' (dl x) n := flow_congr _ fun j hj => by
      funext x c
      simp only [K', hj, if_true]
    rw [h2]
    refine (flow_mono (K':=fun j x c => (1 - ν)⁻¹ * K j x c) (fun j x c => ?_) (fun j x c => ?_) (dl_nonneg x) (fun _ => le_rfl) n y).trans ?_
    · simp only [K']
      split
      · next hj =>
          rw [hk (by omega)]
          split; exact le_rfl
          split; exact (hrs c).1; exact le_rfl
      · exact le_rfl
    · simp only [K']
      split
      · next hj =>
          rw [hk (by omega)]
          split; exact mul_nonneg (by linarith) (hK j x c)
          dsimp only [K, ker]
          split; exact (hrs c).2; rw [mul_zero]
      · exact mul_nonneg (by linarith) (hK j x c)
    · rw [flow_scale]
      have h3 := hu i n hn hp x y
      have h4 : (1 - ν)⁻¹^n ≤ 6/5 := by
        refine (pow_le_pow_right₀ ha (show n ≤ L by omega)).trans ?_
        rw [inv_pow, inv_le_comm₀ (pow_pos h1 _) (by norm_num)]
        linarith
      calc (1 - ν)⁻¹^n * flow u K (dl x) n y ≤ 6/5 * (5/2 / ((m+1 : ℕ) : ℝ)) :=
            mul_le_mul h4 h3 (flow_nonneg hK (dl_nonneg x) n y) (by norm_num)
        _ = 3 / ((m+1 : ℕ) : ℝ) := by ring
  · rw [hk₀.flow]
    let K : ℕ → Fin (m+1) → C → ℝ := ker θ (fun j => G (i+j)) u (bx m z (rr l r))
    have hK (j x c) : 0 ≤ K j x c := ker_nonneg h.nn j x c
    have h2 := h.low i hi z hz hk' s t hs' ht'
    have h3 := h.loss (i:=i) (l:=l) (K:=K) (Av:=fun _ => True) (Al:=fun _ => True) (Uc:=Uc) (Dm:=fun _ => True) hK
      (fun j x c => ker_le h.nn j x c) hi hl hν (fun x _ j hj => by
        refine le_trans ?_ (hs (i+j) (by omega))
        unfold rj
        rw [← sum_subset (subset_univ (G (i+j))) fun c _ hc => if_neg fun h4 => hc h4.1]
        refine sum_le_sum fun c hc => ?_
        by_cases h4 : Uc c
        · rw [if_pos h4]; split; exact le_rfl; exact h.nn c
        · rw [if_neg h4, if_neg fun h5 => ?_]
          rcases h5.2.2 with h6 | h6 | h6
          · exact h6 trivial
          · exact h6 trivial
          · exact h4 h6) (s:=s) (t:=t) trivial trivial trivial trivial
    let K' : ℕ → Fin (m+1) → C → ℝ := fun j x c => if j < l then (if Uc c then 0 else K j x c) else 0
    have hK' (j x c) : 0 ≤ K' j x c := by
      simp only [K']; split; split; exact le_rfl; exact hK j x c; exact le_rfl
    have h5 : flow u K' (dl s) l t ≤ flow u (xk ι (ker (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) (fun c => u (ι c)) (bx m z (rr l r)))) (dl s) l t := by
      refine flow_mono hK' (fun j x c => ?_) (dl_nonneg s) (fun _ => le_rfl) l t
      have h0 : 0 ≤ xk ι (ker (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) (fun c => u (ι c)) (bx m z (rr l r))) j x c := by
        unfold xk; split; exact ker_nonneg (fun c => (hrs (ι c)).1) _ _ _; exact le_rfl
      simp only [K']
      split
      · next hj =>
          rw [hk (by omega)]
          split; exact le_rfl
          dsimp only [K, ker]
          split
          · next h6 =>
              rw [rs_eq h.dis (show i + j < L by omega) h6.1]
              have h7 := hs (i+j) (by omega)
              have h8 : 0 ≤ rj θ G Uc (i+j) := sum_nonneg fun c _ => by split; exact h.nn c; exact le_rfl
              exact le_div_self (h.nn c) (by linarith) (by linarith)
          · exact le_rfl
      · exact h0
    refine le_trans ?_ h5
    rw [div_le_iff₀ hN, mul_comm (flow u K' (dl s) l t)]
    have h6 := mul_le_mul_of_nonneg_left h2 hN.le
    rw [mul_div_cancel₀ _ hN.ne', ← sum_pw] at h6
    rw [← sum_pw]
    have h7 : ∑ e : Fin l → C, pw u K s t e ≤ ∑ e : Fin l → C, (pw u K' s t e + if (∀ j, 1 ≤ j → j < l → True → True) ∧
        ¬ Free u (fun _ => True) (fun _ => True) Uc s e then pw u K s t e else 0) := by
      refine sum_le_sum fun e _ => ?_
      by_cases h8 : Free u (fun _ => True) (fun _ => True) Uc s e
      · rw [if_neg fun h9 => h9.2 h8, add_zero]
        refine le_of_eq ?_
        unfold pw wtp
        congr 2
        refine prod_congr rfl fun j _ => ?_
        simp only [K', j.2, h8.copy j, if_true, if_false]
      · rw [if_pos ⟨fun _ _ _ _ => trivial, h8⟩]
        exact le_add_of_nonneg_left (pw_nonneg hK' s t e)
    rw [sum_add_distrib] at h7
    have h9 := h7.trans (add_le_add_left ((le_of_eq (sum_congr rfl fun e _ => by congr)).trans h3) _)
    linarith only [h6, h9]

end LargeTrees.Rows
