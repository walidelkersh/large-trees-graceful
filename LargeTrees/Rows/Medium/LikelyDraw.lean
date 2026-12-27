import LargeTrees.Rows.Medium.MeanLoad
import LargeTrees.Rows.Medium.SiteGroups
import LargeTrees.Rows.Medium.TypicalDraw

/-!
# A typical draw is likely
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

theorem large_nat {a : ℝ} {ξ : ℝ} (hξ : 0 < ξ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ J : ℕ, ξ * m ≤ J → a ≤ J := by
  obtain ⟨m₀, h⟩ := exists_nat_ge (a/ξ)
  refine ⟨m₀, fun m hm J hJ => ?_⟩
  have h1 : a/ξ ≤ m := h.trans (Nat.cast_le.2 hm)
  rw [div_le_iff₀ hξ] at h1
  linarith only [h1, hJ]

set_option maxHeartbeats 2000000 in
/-- **A typical draw is likely.** -/
theorem typ_likely {κ q K τ ξ β g₁ ε₀ : ℝ} {p' l : ℕ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (ht : 0 < τ)
    (hs : 100*(K+1)^2*τ^2 ≤ 1) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hβ : 0 < β) (hg : 0 < g₁) (hg1 : g₁ ≤ 1) (hp : 6 ≤ κ * p') (hl : 2 * p' ≤ l + 1) (hpl : p' ≤ l)
    (hε : 0 < ε₀) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ J : ℕ, ξ * m ≤ J → (J:ℝ) ≤ τ^2 * m → ∀ (r : ℕ) (lo hi Δ : ℤ), β * ((m+1 : ℕ) : ℝ) ≤ r → Size m (l+1) r lo hi Δ →
      ∀ (pd : ℕ → ℝ) (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop), Marks m J q τ K pd P sel →
      ∀ (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] (σ : C → I), (∀ i, ((univ.filter fun c => σ c = i).card : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) →
      (Fintype.card C : ℝ) ≤ q * ((m+1 : ℕ) : ℝ) → (1 - τ^2) * (q * ((m+1 : ℕ) : ℝ)) ≤ (Fintype.card C : ℝ) →
      ∀ Gs θ, Grps σ (2*(l+1)+1) (g₁ * ((m+1 : ℕ) : ℝ)) Gs θ →
      prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ Typ m J q τ K pd (pr P sel) (fun c => z.1 (σ c)) θ (fun j => cps σ (Gs j)) (l+1) p' r
        lo hi Δ (g₁ * (q/2)^5 / 100) ((q/2)^(2*(l+1)) * (β^l/2) / 2) (2 * ((m+1 : ℕ) : ℝ)^(-(κ/3))) (β^l/2) ((q+1) * ((m+1 : ℕ) : ℝ)^(1-κ/3)) (drawn sel z.2)) ≤ ε₀ := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = β^l/2 := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = (q/2)^(2*(l+1)) * c₀ / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hl0 : (0:ℝ) < ((l+1 : ℕ) : ℝ) := by positivity
  have he8 : 0 < ε₀/10 := by positivity
  obtain ⟨m₁, h₁⟩ := med_loads (κ:=κ) (q:=q) (K:=K) (τ:=τ) (ξ:=ξ) (ε₀:=ε₀/10) hκ hκ1 hq hq1 hK ht hs hξ he8
  obtain ⟨m₂, -, h₂⟩ := likely (q:=q) (K:=K) (τ:=τ) (ξ:=ξ) (ε₀:=ε₀/10) hq hq1 hK ht hs hξ hξ1 he8
  obtain ⟨m₃, h₃⟩ := mlist_likely (q:=q) (κ:=κ) (g₀:=g₁) (ξ:=ξ) (ε₀:=ε₀/10) hκ hκ1 hq hq1 hg hg1 hξ he8
  obtain ⟨m₄, h₄⟩ := centres_likely (κ:=κ) (B:=1/g₁) (β:=β) (ε₀:=ε₀/10) (p:=p') (l:=l) hκ hκ1 (by positivity) hβ he8 hp hpl (2*(l+1)+1)
  obtain ⟨m₅, h₅⟩ := poly_exp (κ:=κ/3) (a:=η^2/(648*((l+1 : ℕ) : ℝ)^2)) (D:=1) (ε₀:=ε₀/10) (by positivity) (by positivity) zero_le_one he8 (l+1+1)
  obtain ⟨m₆, h₆⟩ := copies_upper (κ:=κ) (η:=ξ/2) (ε₀:=ε₀/10) hκ hκ1 (by positivity) he8
  obtain ⟨m₇, h₇⟩ := copies_upper (κ:=κ) (η:=τ^2/2) (ε₀:=ε₀/10) hκ hκ1 (by positivity) he8
  obtain ⟨m₈, h₈⟩ := large_nat (a:=2/(τ^3)^2) hξ
  obtain ⟨m₉, h₉⟩ := exists_nat_ge (2*(2/q^2 + 2/(q^2*τ^3*ξ))/τ^2 + 100)
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + m₈ + m₉, fun m hm J hJ hJτ r lo hi Δ hr hS pd 𝒜 _ P sel hM I C _ _ _ σ hσ hC hC' Gs θ hG => ?_⟩
  have hJ' := h₈ m (by omega) J hJ
  have hm9 : 2*(2/q^2 + 2/(q^2*τ^3*ξ))/τ^2 + 100 ≤ m := h₉.trans (Nat.cast_le.2 (by omega))
  have hB0 : 0 < 2/q^2 + 2/(q^2*τ^3*ξ) := by positivity
  have hm100 : (100:ℝ) ≤ m := by have : 0 < 2*(2/q^2 + 2/(q^2*τ^3*ξ))/τ^2 := by positivity
                                 linarith only [this, hm9]
  have hm0 : (0:ℝ) < m := by linarith only [hm100]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith only [hm100])
  have hBm : 2*((2/q^2 + 2/(q^2*τ^3*ξ))/m) ≤ τ^2 := by
    have h1 : 2*(2/q^2 + 2/(q^2*τ^3*ξ))/τ^2 ≤ m := by linarith only [hm9]
    rw [div_le_iff₀ (by positivity)] at h1
    rw [mul_div_assoc', div_le_iff₀ hm0]; linarith only [h1]
  have hCf := hM.cfg hq hq1 hK ht hs hm1 hJ'
  have hτ1 : τ^2 ≤ 1/100 := by have := hCf.t1; nlinarith only [this, ht]
  have hJ10 : 10 * J ≤ m := by
    have h1 := mul_le_mul_of_nonneg_right hτ1 hm0.le
    exact_mod_cast (show (10:ℝ) * J ≤ m by linarith only [h1, hJτ, hm0])
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m+1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hNm : N = m + 1 := by rw [hN]; push_cast; rfl
  have hN1 : 1 ≤ N := by rw [hNm]; linarith only [hm0]
  have hN0 : 0 < N := by linarith only [hN1]
  have hN2 : N ≤ 2 * m := by rw [hNm]; linarith only [hm100]
  have hpow : N ≤ 100 * N^4 := by
    have h1 := pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num); rw [pow_one] at h1; linarith only [h1, hN0]
  have hks (i) : ks σ univ i ≤ ((m+1 : ℕ) : ℝ)^(1-κ) := by unfold ks; rw [if_pos (mem_univ _)]; exact hσ i
  have hkC : ∑ i, ks σ univ i = Fintype.card C := by
    rw [ks_sum]; unfold cps; simp
  have hCN : (Fintype.card C : ℝ) ≤ ((m+1 : ℕ) : ℝ) := hC.trans (mul_le_of_le_one_left (by positivity) hq1)
  -- loads
  have t1 := h₁ m (by omega) J hJ hJ' pd 𝒜 P sel hM I (ks σ univ) ks_nonneg hks (by rw [hkC]; exact hC) (by rw [hkC]; exact hC')
  have t2 := prob_snd (product fun _ : I => unif m) (product P) he8.le (h₂ m (by omega) J hJ hJ' pd 𝒜 P sel hM)
  -- lists
  have hcp (j : ℕ) : ((cps σ (Gs j)).card : ℝ) ≤ ((m+1 : ℕ) : ℝ) := (Nat.cast_le.2 (card_le_univ _)).trans hCN
  have t3 := h₃ m (by omega) J τ K pd 𝒜 P sel hM hCf.lo hJ hJ10 I C σ (Gs (2*(l+1))) hσ (hcp _) (hG.big _ (by omega))
  -- centres
  have hw (j) (_ : j < 2*(l+1)+1) (i) (_ : i ∈ Gs j) : tw θ σ i ≤ 1/g₁ * ((m+1 : ℕ) : ℝ)^(-κ) := by
    refine (hG.site i).trans ?_
    rw [← hN]
    have h1 := hσ i
    rw [← hN, sub_eq_add_neg, rpow_add hN0, rpow_one] at h1
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring
  have cen := h₄ m (by omega) r hr I C θ σ Gs hG.nn hG.one hG.dis hw
  have t4 := prob_fst (product fun _ : I => unif m) (product P) cen
  -- paths
  have hPr := hM.prs hq.le hCf.lo
  have keep (i : ℕ) (hi' : i + (l+1) ≤ 2*(l+1)+1) : prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ Keeps (fun c => z.1 (σ c)) θ
      (fun j => cps σ (Gs (i+j))) (l+1) r lo hi Δ η univ (drawn sel z.2)) ≤ ε₀/10 + ε₀/10 := by
    refine prob_both _ _ he8.le cen fun x hx => ?_
    rw [← hc₀] at hx
    have h1 := survive P sel (α:=q/2) (lo:=lo) (hi:=hi) (Δ:=Δ) (η:=η) hx.1 (i:=i) hi' hl (by omega) (by positivity) hS.sep hS.low hS.hig hS.top (by positivity)
      (by linarith only [hq1]) (fun v h0 h1 h2 => by
        obtain ⟨a, b⟩ := v
        fin_cases a
        · exact absurd rfl h0
        · exact hPr.lab b h1
        · exact hPr.len b h1 (by simp only at h2; omega)) hη0.le
    have h2 : (q/2)^(2*(l+1)) * c₀ - η = η := by rw [hη]; ring
    rw [h2] at h1
    refine (prob_sub _ fun z hz f hf _ _ => hz f hf).trans (h1.trans (le_trans (le_of_eq ?_) (h₅ m (by omega))))
    rw [← hN, one_mul]
    congr 3
    rw [rpow_neg hN0.le]
    have h3 : 0 < N^(κ/3) := by positivity
    push_cast at hl0 ⊢
    field_simp
    ring
  have t5 := keep 0 (by omega)
  have t6 := keep (l+1) (by omega)
  -- functions of the position
  have hcF : (Fintype.card (Fin (m+1)) : ℝ) ≤ 100 * ((m+1 : ℕ) : ℝ)^4 := by rw [Fintype.card_fin, ← hN]; exact hpow
  have t7 := h₆ m (by omega) 𝒜 P I (ks σ univ) ks_nonneg hks (by rw [hkC]; exact hCN) (Fin (m+1)) hcF (fun k w => if w.val ≤ 2 * k.val then 1 else 0)
    fun k w => by dsimp only; split <;> norm_num
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin (m+1) → ℝ, δ = fun y => 1 - EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) (pr P sel) (1, y) + 3*τ^2 := ⟨_, rfl⟩
  have hELn (s : Nm m) : 0 ≤ EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) (pr P sel) s :=
    sum_nonneg fun e _ => mul_nonneg (by dsimp only; split; exact (hCf.wt_bd hξ hJ e).1; exact le_rfl) (prod_nonneg fun v _ => (pr_mem P sel v).1)
  have hELu (s : Nm m) := (hM.loads hq hq1 hK ht hs hm1 hJ' hξ hJ).1 s
  have hτ0 := sq_nonneg τ
  have hed := fun d => sum_edge (δ:=δ) (fun y _ => by rw [hδ]; dsimp only; linarith only [hELu (1, y), hτ0]) (fun y _ => by
    rw [hδ]; dsimp only; linarith only [hELn (1, y), hτ1]) d
  have t8 := h₇ m (by omega) 𝒜 P I (ks σ univ) ks_nonneg hks (by rw [hkC]; exact hCN) (Fin (m+1)) hcF
    (fun d w => ∑ y : Fin (m+1), if dst y w = d ∧ 1 ≤ y.val then δ y else 0) fun d w => (hed d).1 w
  have hδs : ∑ y : Fin (m+1), (if 1 ≤ y.val then δ y else 0) ≤ (11*K+27)*τ^2*m := by
    have h1 := hM.lab_sum hq hq1 hK ht hs hm1 hJ' hξ hJ hBm
    have h2 : ∑ y : Fin (m+1), (if 1 ≤ y.val then δ y else 0) = ∑ y : Fin (m+1), (if 1 ≤ y.val then
        1 - EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) (pr P sel) (1, y) else 0) + ∑ y : Fin (m+1), if 1 ≤ y.val then 3*τ^2 else 0 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by rw [hδ]; split <;> simp
    have h3 : ∑ y : Fin (m+1), (if 1 ≤ y.val then 3*τ^2 else 0) = 3*τ^2*m := by rw [Fin.sum_univ_succ]; simp; ring
    rw [h2, h3]; linarith only [h1, hJτ]
  have all := and_prob t1 (and_prob t2 (and_prob t3 (and_prob t4 (and_prob t5 (and_prob t6 (and_prob t7 t8))))))
  refine (prob_sub _ fun z hz => ?_).trans (all.trans (by linarith only))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hz
  rw [ks_univ] at a1
  refine ⟨a1, a2.up, a3, a4.1, a4.2, ?_, ?_, fun k hk => ?_, fun d => ?_⟩
  · rw [← hc₀, ← hη]; exact a5
  · rw [← hc₀, ← hη]; exact a6
  · have hk1 : ξ * m ≤ 3 * k := hJ.trans (by exact_mod_cast hk)
    rcases Nat.lt_or_ge m k with h1 | h1
    · have h2 : ((univ.filter fun c => (z.1 (σ c)).val ≤ 2 * k).card : ℝ) ≤ Fintype.card C := Nat.cast_le.2 (card_le_univ _)
      have h3 : ((m+1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 h1
      have h4 : (0:ℝ) ≤ k := Nat.cast_nonneg _
      linarith only [h2, h3, h4, hCN]
    · have h2 := a7 ⟨k, by omega⟩
      rw [ks_fun] at h2
      dsimp only at h2
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h2
      have h3 : ((univ.filter fun w : Fin (m+1) => w.val ≤ 2 * k).card : ℝ) ≤ 2 * k + 1 := by
        have : (univ.filter fun w : Fin (m+1) => w.val ≤ 2 * k).card ≤ (range (2*k+1)).card :=
          card_le_card_of_injOn Fin.val (fun w hw => mem_coe.2 (mem_range.2 (by have := (mem_filter.1 (mem_coe.1 hw)).2; omega))) fun _ _ _ _ h => Fin.ext h
        rw [card_range] at this
        exact_mod_cast this
      have h4 : ξ/2 * ((m+1 : ℕ) : ℝ) ≤ ξ * m := by
        rw [← hN]; have := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ ξ/2 by positivity); linarith only [this]
      have h5 : (1:ℝ) ≤ k := by
        have h6 : 0 < J := hCf.Jpos
        exact_mod_cast (show 1 ≤ k by omega)
      linarith only [h2, h3, h4, h5, hk1]
  · have h2 := a8 d
    rw [ks_fun σ z.1 (fun w => ∑ y : Fin (m+1), if dst y w = d ∧ 1 ≤ y.val then δ y else 0)] at h2
    have h3 := (hed d).2
    have h4 : τ^2/2 * ((m+1 : ℕ) : ℝ) ≤ τ^2 * m := by
      rw [← hN]; have := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ τ^2/2 by positivity); linarith only [this]
    rw [hδ] at h2 h3 hδs
    linarith only [h2, h3, hδs, h4]

end LargeTrees.Rows
