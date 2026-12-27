import LargeTrees.Rows.Medium.Concentration

/-!
# Loads of labels and lengths over copies
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open scoped Classical

variable {m J : ℕ} {q τ Z ξ K : ℝ} {pd : ℕ → ℝ}

/-- Rows through `s`, without `s` and the copy. -/
def Sm (s : Nm m) (e : Nm m × Nm m × Nm m) : Finset (Nm m) := ((tri e).erase s).erase e.1

/-- Load at `s` when the position `a` carries `o a` copies and the other object lies in `G`. -/
def TM (w : Nm m × Nm m × Nm m → ℝ) (o : Fin (m+1) → ℝ) (s : Nm m) (G : Finset (Nm m)) : ℝ :=
  val (Sm s) (fun e => o e.1.2 * (if s ∈ tri e ∧ nc e then w e else 0)) G

/-- Rows through two objects have little weight. -/
theorem pair_sum {w : Nm m × Nm m × Nm m → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ e, w e ≤ B)
    (hr : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) {s v : Nm m} (hvs : v ≠ s) :
    ∑ e, (if v ∈ tri e then (if s ∈ tri e ∧ nc e then w e else 0) else 0) ≤ 2 * B := by
  obtain ⟨R, hR⟩ : ∃ R : Finset (Nm m × Nm m × Nm m), ∀ e, e ∈ R ↔ ((num m).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e) :=
    ⟨univ.filter _, fun e => mem_filter.trans (and_iff_right (mem_univ _))⟩
  have h4 (e : Nm m × Nm m × Nm m) : (if v ∈ tri e then (if s ∈ tri e ∧ nc e then w e else 0) else 0) ≤ if e ∈ R then B else 0 := by
    have h0 : 0 ≤ if e ∈ R then B else 0 := by split; exact hB; exact le_rfl
    split
    · split
      · next h5 h6 =>
          by_cases h7 : w e = 0
          · rw [h7]; exact h0
          · rw [if_pos ((hR e).2 ⟨hr e h7, h6.1, h5⟩)]; exact hw e
      · exact h0
    · exact h0
  refine (sum_le_sum fun e _ => h4 e).trans ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast two_rows hvs.symm fun e he => (hR e).1 he) hB

theorem Sm_card {s : Nm m} (hs : s.1 ≠ 0) {e : Nm m × Nm m × Nm m} (hr : (num m).IsRow e.1 e.2.1 e.2.2) (hse : s ∈ tri e) :
    (Sm s e).card = 1 := by
  have h1 : (tri e).card = 3 := (Obj.IsRow.val hr).2
  have h2 : e.1 ∈ (tri e).erase s := mem_erase.2 ⟨fun h => hs (h ▸ hr.1), by simp [tri]⟩
  unfold Sm
  rw [card_erase_of_mem h2, card_erase_of_mem hse, h1]

/-- Averages over copies and over labels of part `0` agree. -/
theorem avg_med {w : Nm m × Nm m × Nm m → ℝ} {p : Nm m → ℝ} (hw : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2 ∧ p e.1 = q)
    {s : Nm m} (hs : s.1 ≠ 0) : q * avg (Sm s) (fun e => if s ∈ tri e ∧ nc e then w e else 0) p = EL w p s := by
  unfold EL avg
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  by_cases h : s ∈ tri e ∧ nc e
  · rw [if_pos h]
    by_cases h0 : w e = 0
    · rw [h0]; simp
    · obtain ⟨hr, hp⟩ := hw e h0
      have h2 : e.1 ∈ (tri e).erase s := mem_erase.2 ⟨fun h => hs (h ▸ hr.1), by simp [tri]⟩
      rw [← mul_prod_erase _ _ h2, hp]
      unfold Sm
      ring
  · rw [if_neg h]; simp

/-- Typical loads over copies. -/
structure MLoad (m J : ℕ) (q τ Z : ℝ) (pd : ℕ → ℝ) (p : Nm m → ℝ) (ε O : ℝ) (o : Fin (m+1) → ℝ) (G : Finset (Nm m)) : Prop where
  occ : ∀ w, o w ≤ O
  up : ∀ s, s.1 ≠ 0 → TM (wt m J q τ Z pd) o s G ≤ 1 - 2*τ^2
  lo : ∀ d, 1 ≤ d → d + J ≤ m → 1 - ε ≤ TM (wt m J q τ Z pd) o (ob 2 d) G
  mean : ∀ s, s.1 ≠ 0 → EL (wt m J q τ Z pd) p s - 2*τ^2 ≤ TM (wt m J q τ Z pd) o s G

theorem med_loads {κ ε₀ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (ht : 0 < τ) (hs : 100*(K+1)^2*τ^2 ≤ 1)
    (hξ : 0 < ξ) (hε : 0 < ε₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ J : ℕ, ξ*m ≤ J → 2/(τ^3)^2 ≤ (J:ℝ) → ∀ (pd : ℕ → ℝ) (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜)
      (sel : 𝒜 → Fin 3 → Prop), Marks m J q τ K pd P sel → ∀ (I : Type) [Fintype I] [DecidableEq I] (k : I → ℝ), (∀ i, 0 ≤ k i) →
      (∀ i, k i ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) → ∑ i, k i ≤ q * ((m+1 : ℕ) : ℝ) → (1 - τ^2) * (q * ((m+1 : ℕ) : ℝ)) ≤ ∑ i, k i →
      prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ MLoad m J q τ (1 + (2*K+5)*τ^2) pd (pr P sel) ((10*K+24)*τ^2)
        ((q+1) * ((m+1 : ℕ) : ℝ)^(1-κ/3)) (occ k z.1) (drawn sel z.2)) ≤ ε₀ := by
  obtain ⟨t1, t2, t3⟩ := small_tau hK hs
  set B := 2/q^2 + 2/(q^2*τ^3*ξ) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨m₁, h₁⟩ := typical_med (κ:=κ) (D:=4*B) (Q:=q) (η:=τ^2/2) (ε₀:=ε₀) hκ hκ1 (by positivity) hq (by positivity) hε
  obtain ⟨m₂, h₂⟩ := exists_nat_ge (4*B/τ^2 + 100)
  refine ⟨max m₁ m₂, fun m hm J hJ hJ' pd 𝒜 _ P sel hM I _ _ k hk hk1 hkq hkq' => ?_⟩
  have hm2 : 4*B/τ^2 + 100 ≤ m := h₂.trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have e2 : 0 ≤ 4*B/τ^2 := by positivity
  have hm100 : (100:ℝ) ≤ m := by linarith only [hm2, e2]
  have hm0 : (0:ℝ) < m := by linarith only [hm100]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith only [hm100])
  have hBm : 2*(B/m) ≤ τ^2/2 := half_small hm0 ((div_le_iff₀ (by positivity)).1 (show 4*B/τ^2 ≤ m by linarith only [hm2]))
  have hC := hM.cfg hq hq1 hK ht hs hm1 hJ'
  have hL := hM.loads hq hq1 hK ht hs hm1 hJ' hξ hJ
  set Z := 1 + (2*K+5)*τ^2
  have hwt (e) := hC.wt_bd hξ hJ e
  have hrow (e) (he : wt m J q τ Z pd e ≠ 0) := (lift_row he).1
  have hBN : 2 * (B/m) ≤ 4*B/((m+1 : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ hm0 (by positivity)]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ m by linarith only [hm100]) hB0.le]
  have h0D : 0 ≤ 4*B/((m+1 : ℕ) : ℝ) := by positivity
  have hg (s : Nm m) (e) : 0 ≤ if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0 := by split; exacts [(hwt e).1, le_rfl]
  have key := h₁ m ((le_max_left _ _).trans hm) 𝒜 P sel I {s : Nm m // s.1 ≠ 0} (Nm m × Nm m × Nm m) k hk hk1 hkq (by
      have h1 : Fintype.card {s : Nm m // s.1 ≠ 0} ≤ 3 * (m+1) := (Fintype.card_subtype_le _).trans (by simp)
      have h2 : (Fintype.card {s : Nm m // s.1 ≠ 0} : ℝ) ≤ 3 * ((m+1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : (1:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h4 := pow_le_pow_right₀ h3 (show 1 ≤ 4 by norm_num)
      rw [pow_one] at h4
      linarith only [h2, h4, h3])
    (fun _ e => e.1.2) (fun s e => if s.1 ∈ tri e ∧ nc e ∧ wt m J q τ Z pd e ≠ 0 then Sm s.1 e else ∅)
    (fun s e => if s.1 ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0) (fun s e => hg s.1 e)
    (fun s e he => by
      dsimp only
      by_cases h4 : s.1 ∈ tri e ∧ nc e ∧ wt m J q τ Z pd e ≠ 0
      · rw [if_pos h4]
        obtain ⟨x, hx⟩ := card_eq_one.1 (Sm_card s.2 (hrow e h4.2.2) h4.1)
        rw [hx]
        intro u hu v hv huv
        exact absurd ((mem_singleton.1 hu).trans (mem_singleton.1 hv).symm) huv
      · rw [if_neg h4]; exact fun u hu => absurd hu (not_mem_empty u))
    (fun s e => by
      dsimp only
      split
      · next h4 => rw [Sm_card s.2 (hrow e h4.2.2) h4.1]; norm_num
      · simp)
    (fun s w => by
      refine (sum_le_sum fun e _ => ?_).trans ((pair_sum (w:=wt m J q τ Z pd) (B:=B/m) (by positivity) (fun e => (hwt e).2) hrow
        (s:=s.1) (v:=(0, w)) fun h => s.2 (by rw [← h])).trans hBN)
      by_cases h5 : e.1.2 = w
      · rw [if_pos h5]
        by_cases h6 : wt m J q τ Z pd e = 0
        · simp [h6]
        · rw [if_pos (show ((0, w) : Nm m) ∈ tri e by
            have : e.1 = (0, w) := Prod.ext (hrow e h6).1 h5
            rw [← this]; simp [tri])]
      · rw [if_neg h5]; split; exact hg _ e; exact le_rfl)
    (fun s v => by
      by_cases hvs : v = s.1
      · refine (le_of_eq (sum_eq_zero fun e _ => if_neg fun h => ?_)).trans h0D
        dsimp only at h
        split at h
        · exact (mem_erase.1 (mem_erase.1 h).2).1 hvs
        · exact absurd h (not_mem_empty _)
      · refine (sum_le_sum fun e _ => ?_).trans ((pair_sum (w:=wt m J q τ Z pd) (B:=B/m) (by positivity) (fun e => (hwt e).2) hrow hvs).trans hBN)
        dsimp only
        by_cases h : v ∈ (if s.1 ∈ tri e ∧ nc e ∧ wt m J q τ Z pd e ≠ 0 then Sm s.1 e else ∅)
        · have h2 : v ∈ tri e := by
            split at h
            · exact (mem_erase.1 (mem_erase.1 h).2).2
            · exact absurd h (not_mem_empty _)
          rw [if_pos h, if_pos h2]
        · rw [if_neg h]; split; exact hg s.1 e; exact le_rfl)
  refine le_trans ?_ key
  simp only [Place.prob_eq]
  refine RandomTree.Colour.mono _ fun z => ?_
  split
  next h1 =>
    rw [if_pos]
    intro h2
    refine h1 ?_
    obtain ⟨o1, o2⟩ := h2
    have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
    have hr1 : (∑ j, k j) / ((m+1 : ℕ) : ℝ) / q ≤ 1 := by
      rw [div_div, div_le_one (by positivity), mul_comm _ q]; exact hkq
    have hr2 : 1 - τ^2 ≤ (∑ j, k j) / ((m+1 : ℕ) : ℝ) / q := by
      rw [div_div, le_div_iff₀ (by positivity), mul_comm _ q]; exact hkq'
    have hT (s : Nm m) (hs : s.1 ≠ 0) : |TM (wt m J q τ Z pd) (occ k z.1) s (drawn sel z.2) -
        (∑ j, k j) / ((m+1 : ℕ) : ℝ) / q * EL (wt m J q τ Z pd) (pr P sel) s| ≤ τ^2/2 := by
      refine le_trans (le_of_eq ?_) (o2 ⟨s, hs⟩)
      have a1 : TM (wt m J q τ Z pd) (occ k z.1) s (drawn sel z.2) = val (fun e => if s ∈ tri e ∧ nc e ∧ wt m J q τ Z pd e ≠ 0 then Sm s e else ∅)
          (fun e => occ k z.1 e.1.2 * (if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0)) (drawn sel z.2) := by
        refine sum_congr rfl fun e _ => ?_
        dsimp only
        by_cases h4 : s ∈ tri e ∧ nc e ∧ wt m J q τ Z pd e ≠ 0
        · rw [if_pos h4]
        · rw [if_neg h4]
          have h5 : (if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0) = 0 := by
            split
            · next h6 => exact not_not.1 fun h7 => h4 ⟨h6.1, h6.2, h7⟩
            · rfl
          rw [h5, mul_zero, ite_self, ite_self]
      have a2 : EL (wt m J q τ Z pd) (pr P sel) s = q * avg (fun e => if s ∈ tri e ∧ nc e ∧ wt m J q τ Z pd e ≠ 0 then Sm s e else ∅)
          (fun e => if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0) (pr P sel) := by
        rw [← avg_med (q:=q) (fun e he => ⟨hrow e he, (Cfg.at_row hM.lab hM.len (hrow e he) (lift_row he).2).1⟩) hs]
        congr 1
        refine sum_congr rfl fun e _ => ?_
        dsimp only
        by_cases h4 : s ∈ tri e ∧ nc e ∧ wt m J q τ Z pd e ≠ 0
        · rw [if_pos h4]
        · have h5 : (if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0) = 0 := by
            split
            · next h6 => exact not_not.1 fun h7 => h4 ⟨h6.1, h6.2, h7⟩
            · rfl
          rw [h5, zero_mul, zero_mul]
      rw [a1, a2, ← mul_assoc, div_mul_cancel₀ _ hq.ne']
    have hEL (s : Nm m) : 0 ≤ EL (wt m J q τ Z pd) (pr P sel) s :=
      sum_nonneg fun e _ => mul_nonneg (hg s e) (prod_nonneg fun v _ => (pr_mem P sel v).1)
    refine ⟨o1, fun s hs => ?_, fun d d1 d2 => ?_, fun s hs => ?_⟩
    · have h4 := (abs_le.1 (hT s hs)).2
      have h5 := hL.1 s
      have h6 := mul_le_mul_of_nonneg_right hr1 (hEL s)
      linarith only [h4, h5, h6, sq_nonneg τ]
    · have h4 := (abs_le.1 (hT (ob 2 d) (show (2 : Fin 3) ≠ 0 by decide))).1
      have h5 := hL.2 d d1 d2
      have h6 := mul_le_mul_of_nonneg_right hr2 (hEL (ob 2 d))
      have h7 := mul_le_mul_of_nonneg_left ((hL.1 (ob 2 d)).trans (show 1 - 3*τ^2 ≤ 1 by linarith only [sq_nonneg τ])) (sq_nonneg τ)
      linarith only [h4, h5, h6, h7, hBm]
    · have h4 := (abs_le.1 (hT s hs)).1
      have h6 := mul_le_mul_of_nonneg_right hr2 (hEL s)
      have h7 := mul_le_mul_of_nonneg_left ((hL.1 s).trans (show 1 - 3*τ^2 ≤ 1 by linarith only [sq_nonneg τ])) (sq_nonneg τ)
      linarith only [h4, h6, h7, sq_nonneg τ]
  next => split <;> norm_num

end LargeTrees.Rows
