import LargeTrees.LongChains.Tree.BalancedQuotas
import LargeTrees.LongChains.Tree.PacketForest

/-!
# Class 3: applying `quotas_two` to the long units of a tree

The units of a tree are long (`lg`) or short; every short unit has length `1` or `2*(2d+1)`, and `hp` puts each of
its packets into a long unit. **`quota_units`**: numbers `ln x` of packets with sum `H`, `1` or `2` for the short
units, such that the lengths left over in the long units are less than `7*(2W+1)`, and less than `3*(2W+1)` in total
over each cluster.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

/-- Short packet count of a non-long unit. -/
def shLen (s : ℕ) : ℕ := if s = 1 then 1 else 2

/-- Short parameter `d` of a non-long unit. -/
def shD (s : ℕ) : ℤ := if s = 1 then 0 else ((s : ℤ) / 2 - 1) / 2

theorem sh_eq {W s : ℕ} (h : s = 1 ∨ ∃ d, 12 ≤ d ∧ 64 * d ≤ W ∧ d % 8 = 4 ∧ s = 2 * (2 * d + 1)) :
    (s = 1 ∧ shD s = 0 ∧ shLen s = 1 ∧ (s : ℤ) = 1) ∨
    (12 ≤ shD s ∧ 64 * shD s ≤ W ∧ shD s % 8 = 4 ∧ shLen s = 2 ∧ (s : ℤ) = 2 * (2 * shD s + 1)) := by
  rcases h with rfl | ⟨d, h1, h2, h3, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · have hne : 2 * (2 * d + 1) ≠ 1 := by omega
    have hd : shD (2 * (2 * d + 1)) = d := by unfold shD; rw [if_neg hne]; omega
    exact .inr ⟨by rw [hd]; exact_mod_cast h1, by rw [hd]; exact_mod_cast h2,
      by rw [hd]; exact_mod_cast h3, by unfold shLen; rw [if_neg hne], by rw [hd]; push_cast; ring⟩

theorem sh_cancel {W s : ℕ} (h : s = 1 ∨ ∃ d, 12 ≤ d ∧ 64 * d ≤ W ∧ d % 8 = 4 ∧ s = 2 * (2 * d + 1)) :
    (shLen s : ℤ) * (2 * (W : ℤ) + 1) - (s : ℤ) = 2 * (shLen s : ℤ) * ((W : ℤ) - shD s) := by
  rcases sh_eq h with ⟨_, hd, hl, hs⟩ | ⟨_, _, _, hl, hs⟩
  · rw [hd, hl, hs]; ring
  · rw [hl, hs]; push_cast; ring

/-- Exact `extra` sum on a long unit when every short packet has both sides hosted in `hp`. -/
theorem sum_extra_long {X Γ : Type} [Fintype X] [Fintype Γ] (F : UF X)
    {W : ℤ} {lg : X → Prop} {d : X → ℤ} {ctr : Γ → F.P} {sd : Γ → Bool → F.P}
    (htwin : ∀ γ, ¬ lg (ctr γ).1 → (sd γ true).1 = (sd γ false).1)
    (hctrs : ∀ v : F.P, ¬ lg v.1 → ∃ γ, ctr γ = v)
    (hgad : Gads ctr sd)
    (hp : {v : F.P // ¬ lg v.1} → {j : X // lg j})
    (hhp : ∀ γ (h : ¬ lg (ctr γ).1), (sd γ false).1 = (hp ⟨ctr γ, h⟩).1)
    (j : X) :
    ∑ v ∈ univ.filter (fun v : F.P => v.1 = j), extra W (fun v : F.P => v.1) (fun x => ¬ lg x) d ctr sd v =
      ∑ p ∈ univ.filter (fun p : {v : F.P // ¬ lg v.1} => (hp p).1 = j), 2 * (W - d p.1.1) := by
  unfold extra
  have hLHS : ∑ v ∈ univ.filter (fun v : F.P => v.1 = j),
      ∑ x ∈ univ.filter (fun x : Γ × Bool => sd x.1 x.2 = v ∧ ¬ lg (ctr x.1).1),
        (W - d (ctr x.1).1) =
      ∑ x ∈ univ.filter (fun x : Γ × Bool => ∃ h : ¬ lg (ctr x.1).1, (hp ⟨ctr x.1, h⟩).1 = j),
        (W - d (ctr x.1).1) := by
    let Ssrc : Finset (Γ × Bool) := univ.filter fun x => ∃ h : ¬ lg (ctr x.1).1, (hp ⟨ctr x.1, h⟩).1 = j
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Ssrc) (t := univ.filter fun v : F.P => v.1 = j)
      (g := fun x : Γ × Bool => sd x.1 x.2) (fun ⟨γ, σ⟩ hx => by
        obtain ⟨h, h1⟩ := (mem_filter.1 hx).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        cases σ
        · exact (hhp γ h).trans h1
        · exact (htwin γ h).trans ((hhp γ h).trans h1))
      (fun x : Γ × Bool => W - d (ctr x.1).1)
    rw [← hfib]
    refine sum_congr rfl fun v hv => sum_congr ?_ fun _ _ => rfl
    ext ⟨γ, σ⟩
    simp only [Ssrc, mem_filter, mem_univ, true_and]
    have hvj : v.1 = j := (mem_filter.1 hv).2
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨⟨h, ?_⟩, rfl⟩
      cases σ
      · exact (hhp γ h).symm.trans hvj
      · exact (hhp γ h).symm.trans ((htwin γ h).symm.trans hvj)
    · rintro ⟨⟨h, -⟩, rfl⟩
      exact ⟨rfl, h⟩
  dsimp only
  convert hLHS using 1
  · refine sum_congr rfl fun v _ => sum_congr ?_ fun _ _ => rfl
    ext ⟨γ, σ⟩; simp only [mem_filter, mem_univ, true_and]
  symm
  rw [show ∑ p ∈ univ.filter (fun p : {v : F.P // ¬ lg v.1} => (hp p).1 = j), 2 * (W - d p.1.1) =
      ∑ p ∈ (univ.filter fun p : {v : F.P // ¬ lg v.1} => (hp p).1 = j) ×ˢ (univ : Finset Bool), (W - d p.1.1.1) by
    rw [sum_product]; exact sum_congr rfl fun p _ => by simp only [Fintype.sum_bool]; ring]
  refine sum_bij (fun x hx => (⟨ctr x.1, (mem_filter.1 hx).2.1⟩, x.2)) ?_ ?_ ?_ ?_
  · intro ⟨γ, σ⟩ hx
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩, mem_univ _⟩
  · intro ⟨γ, σ⟩ _ ⟨γ', σ'⟩ _ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (hgad.inj h.1) h.2
  · rintro ⟨⟨v, hv⟩, σ⟩ hmem
    obtain ⟨γ, rfl⟩ := hctrs v hv
    exact ⟨(γ, σ), mem_filter.2 ⟨mem_univ _, hv, (mem_filter.1 (mem_product.1 hmem).1).2⟩, rfl⟩
  · intro _ _; rfl

/-- Choose packet counts `ln` for all units via `quotas_two`. -/
theorem quota_units {n H N q : ℕ} {W e b l : ℤ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {a₀ : Fin n}
    {X κ : Type} [Fintype X] [Fintype κ] [Nonempty κ]
    (U : USplit G A X) (S : StartT G H N q W e b l A g EA a₀) (hs : Shifts W e b)
    (lg : X → Prop) (hshort : ∀ x, ¬ lg x → (U.C x).length = 1 ∨
      ∃ d, 12 ≤ d ∧ 64 * d ≤ W.toNat ∧ d % 8 = 4 ∧ (U.C x).length = 2 * (2 * d + 1))
    (cl : {j : X // lg j} → κ) (hc : ∀ c, 7 ≤ (univ.filter fun j => cl j = c).card)
    (hp : (x : X) → ¬ lg x → Fin (shLen (U.C x).length) → {j : X // lg j})
    {Tlo Thi : ℕ} (hlo : ∀ j : {j : X // lg j},
      ((Tlo : ℤ) + 8) * (2 * W + 1) ≤ ((U.C j.1).length : ℤ) -
        ∑ p ∈ univ.filter (fun p : (x : {x : X // ¬ lg x}) × Fin (shLen (U.C x.1).length) => hp p.1.1 p.1.2 p.2 = j),
          2 * (W - shD (U.C p.1.1).length))
    (hhi : ∀ j : {j : X // lg j}, ((U.C j.1).length : ℤ) ≤ (Thi : ℤ) * (2 * W + 1))
    (heW : 2 * e < 2 * W + 1) :
    ∃ ln : X → ℕ,
      (∀ x, 0 < ln x) ∧
      (∀ x, ¬ lg x → ln x = shLen (U.C x).length) ∧
      (∀ j : {j : X // lg j}, Tlo ≤ ln j.1 ∧ ln j.1 ≤ Thi + 7) ∧
      (∑ x, ln x = H) ∧
      (∀ j : {j : X // lg j}, Even (((U.C j.1).length : ℤ) - ln j.1)) ∧
      (∀ j : {j : X // lg j},
        |(((U.C j.1).length : ℤ) -
          ∑ p ∈ univ.filter (fun p : (x : {x : X // ¬ lg x}) × Fin (shLen (U.C x.1).length) => hp p.1.1 p.1.2 p.2 = j),
            2 * (W - shD (U.C p.1.1).length)) - (ln j.1 : ℤ) * (2 * W + 1)| < 7 * (2 * W + 1)) ∧
      ∀ c : κ,
        |∑ j ∈ univ.filter (fun j => cl j = c),
          ((((U.C j.1).length : ℤ) -
            ∑ p ∈ univ.filter (fun p : (x : {x : X // ¬ lg x}) × Fin (shLen (U.C x.1).length) => hp p.1.1 p.1.2 p.2 = j),
              2 * (W - shD (U.C p.1.1).length)) - (ln j.1 : ℤ) * (2 * W + 1))| < 3 * (2 * W + 1) := by
  have hW : 0 ≤ W := by linarith [hs.hW]
  have he : 0 ≤ e := by linarith [hs.he]
  have hD : 0 < 2 * W + 1 := by omega
  have hDR : (0 : ℝ) < 2 * (W : ℝ) + 1 := by exact_mod_cast hD
  let Sp := (x : {x : X // ¬ lg x}) × Fin (shLen (U.C x.1).length)
  let ext : {j : X // lg j} → ℤ := fun j =>
    ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * (W - shD (U.C p.1.1).length)
  let Sl : {j : X // lg j} → ℤ := fun j => ((U.C j.1).length : ℤ) - ext j
  have hext_nn : ∀ j, 0 ≤ ext j := fun j => sum_nonneg fun p _ => by
    have h1 := sh_eq (hshort p.1.1 p.1.2)
    have : shD (U.C p.1.1).length ≤ W := by
      rcases h1 with ⟨_, hd, _, _⟩ | ⟨_, hd, _, _, _⟩
      · rw [hd]; exact hW
      · omega
    omega
  have hext_ev : ∀ j, Even (ext j) := fun j => by
    refine Finset.even_sum _ fun p _ => ⟨W - shD (U.C p.1.1).length, by ring⟩
  have hsum_ext : ∑ j : {j : X // lg j}, ext j =
      ∑ x ∈ univ.filter (fun x : X => ¬ lg x), ((shLen (U.C x).length : ℤ) * (2 * W + 1) - (U.C x).length) := by
    have h1 : ∑ j : {j : X // lg j}, ext j = ∑ p : Sp, 2 * (W - shD (U.C p.1.1).length) :=
      Finset.sum_fiberwise_of_maps_to (s := (univ : Finset Sp)) (t := (univ : Finset {j : X // lg j}))
        (g := fun p : Sp => hp p.1.1 p.1.2 p.2) (fun _ _ => mem_univ _)
        (fun p : Sp => 2 * (W - shD (U.C p.1.1).length))
    rw [h1, Fintype.sum_sigma]
    rw [Finset.sum_subtype (univ.filter fun x : X => ¬ lg x) (p := fun x => ¬ lg x) (fun _ => by simp)
      (fun x => ((shLen (U.C x).length : ℤ) * (2 * W + 1) - (U.C x).length))]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm (shLen _ : ℤ) 2]
    have hsc := sh_cancel (hshort x.1 x.2)
    rw [Int.toNat_of_nonneg hW] at hsc
    exact hsc.symm
  have htot := U.total S
  let ks : ℤ := ∑ x ∈ univ.filter (fun x : X => ¬ lg x), (shLen (U.C x).length : ℤ)
  let k₀ : ℤ := (H : ℤ) - ks
  have hsum_Sl : ∑ j : {j : X // lg j}, Sl j = k₀ * (2 * W + 1) + 2 * e := by
    have hsplit : ∑ j : {j : X // lg j}, ((U.C j.1).length : ℤ) +
        ∑ x ∈ univ.filter (fun x : X => ¬ lg x), ((U.C x).length : ℤ) = ∑ x : X, ((U.C x).length : ℤ) := by
      have hs1 : ∑ j : {j : X // lg j}, ((U.C j.1).length : ℤ) =
          ∑ x ∈ univ.filter lg, ((U.C x).length : ℤ) :=
        (Finset.sum_subtype (univ.filter lg) (p := lg) (fun _ => by simp) (fun x => ((U.C x).length : ℤ))).symm
      rw [hs1]
      exact sum_filter_add_sum_filter_not univ lg (fun x => ((U.C x).length : ℤ))
    have hSl : ∑ j : {j : X // lg j}, Sl j = ∑ j : {j : X // lg j}, ((U.C j.1).length : ℤ) - ∑ j : {j : X // lg j}, ext j :=
      Finset.sum_sub_distrib
    have hks : ∑ x ∈ univ.filter (fun x : X => ¬ lg x), (shLen (U.C x).length : ℤ) * (2 * W + 1) = ks * (2 * W + 1) :=
      (sum_mul _ _ _).symm
    rw [hSl, hsum_ext, sum_sub_distrib, hks]
    have h1 : k₀ * (2 * W + 1) = (H : ℤ) * (2 * W + 1) - ks * (2 * W + 1) := by ring
    linarith [hsplit, htot, h1]
  have hdiv : ∑ j : {j : X // lg j}, (Sl j : ℝ) / ((2 * W + 1 : ℤ) : ℝ) = (k₀ : ℝ) + (2 * (e : ℝ)) / (2 * (W : ℝ) + 1) := by
    rw [← sum_div]
    have h1 : (∑ j, (Sl j : ℝ)) = (k₀ : ℝ) * (2 * (W : ℝ) + 1) + 2 * (e : ℝ) := by
      exact_mod_cast hsum_Sl
    push_cast; rw [h1]; field_simp
  have h2e : 2 * (e : ℝ) < 2 * (W : ℝ) + 1 := by exact_mod_cast heW
  obtain ⟨k, ksum, kev, kbd, kcl⟩ := quotas_two Sl cl (k₀ := k₀) hD hc
    (by rw [hdiv]; linarith [div_nonneg (show (0 : ℝ) ≤ 2 * (e : ℝ) by linarith [show (0 : ℝ) ≤ e by exact_mod_cast he]) hDR.le])
    (by rw [hdiv]; have hlt : 2 * (e : ℝ) / (2 * (W : ℝ) + 1) < 1 := (div_lt_one hDR).2 h2e
        have hk1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
        linarith)
    (by rw [hsum_Sl]; exact ⟨-(k₀ * W + e), by ring⟩)
  have hk_ge : ∀ j : {j : X // lg j}, (Tlo : ℤ) + 1 ≤ k j := fun j => by
    have h1 := (abs_lt.1 (by simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using kbd j : |(k j : ℝ) - (Sl j : ℝ) / (2 * (W : ℝ) + 1)| < 7)).1
    have h2 : ((Tlo : ℝ) + 8) ≤ (Sl j : ℝ) / (2 * (W : ℝ) + 1) := by
      rw [le_div_iff₀ hDR]; exact_mod_cast hlo j
    have h3 : ((Tlo : ℤ) + 1 : ℝ) < (k j : ℝ) := by push_cast; linarith
    have h4 : (Tlo : ℤ) + 1 < k j := by exact_mod_cast h3
    omega
  have hk_le : ∀ j : {j : X // lg j}, k j ≤ (Thi : ℤ) + 7 := fun j => by
    have h1 := (abs_lt.1 (by simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using kbd j : |(k j : ℝ) - (Sl j : ℝ) / (2 * (W : ℝ) + 1)| < 7)).2
    have h2 : (Sl j : ℝ) / (2 * (W : ℝ) + 1) ≤ (Thi : ℝ) := by
      rw [div_le_iff₀ hDR]
      have := hhi j; have := hext_nn j
      have : Sl j ≤ (Thi : ℤ) * (2 * W + 1) := by show _ - ext j ≤ _; linarith
      exact_mod_cast this
    have h3 : (k j : ℝ) < ((Thi : ℤ) + 7 : ℝ) := by push_cast; linarith
    have h4 : k j < (Thi : ℤ) + 7 := by exact_mod_cast h3
    omega
  let ln : X → ℕ := fun x => if hx : lg x then (k ⟨x, hx⟩).toNat else shLen (U.C x).length
  have hln_lg : ∀ j : {j : X // lg j}, (ln j.1 : ℤ) = k j := fun j => by
    simp only [ln, dif_pos j.2]
    have h1 : (Tlo : ℤ) + 1 ≤ k j := hk_ge j
    have heta : (⟨j.1, j.2⟩ : {x : X // lg x}) = j := Subtype.eta j j.2
    rw [heta]
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨ln, fun x => ?_, fun x hx => dif_neg hx, fun j => ?_, ?_, fun j => ?_, fun j => ?_, fun c => ?_⟩
  · by_cases hx : lg x
    · have := hk_ge ⟨x, hx⟩; simp only [ln, dif_pos hx]; omega
    · simp only [ln, dif_neg hx]; unfold shLen; split_ifs <;> omega
  · have h1 := hk_ge j; have h2 := hk_le j; have h3 := hln_lg j; omega
  · have htotZ : (∑ x, (ln x : ℤ)) = (H : ℤ) := by
      rw [← sum_filter_add_sum_filter_not univ lg (fun x => (ln x : ℤ))]
      have h1 : ∑ x ∈ univ.filter lg, (ln x : ℤ) = k₀ := by
        rw [Finset.sum_subtype (univ.filter lg) (p := lg) (fun _ => by simp)]
        rw [sum_congr rfl fun j _ => hln_lg j, ksum]
      have h2 : ∑ x ∈ univ.filter (fun x => ¬ lg x), (ln x : ℤ) = ks :=
        sum_congr rfl fun x hx => by simp [ln, (mem_filter.1 hx).2]
      rw [h1, h2]; show (H : ℤ) - ks + ks = H; ring
    exact_mod_cast htotZ
  · rw [hln_lg j]
    have h1 := kev j
    have h2 := hext_ev j
    have h3 : ((U.C j.1).length : ℤ) - k j = -(k j - Sl j) + ext j := by show _ = -(k j - (_ - ext j)) + ext j; ring
    rw [h3]; exact h1.neg.add h2
  · change |Sl j - (ln j.1 : ℤ) * (2 * W + 1)| < 7 * (2 * W + 1)
    rw [hln_lg j]
    have h1 : |(k j : ℝ) - (Sl j : ℝ) / (2 * (W : ℝ) + 1)| < 7 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using kbd j
    have h2 : ((Sl j - k j * (2 * W + 1) : ℤ) : ℝ) = -((k j : ℝ) - (Sl j : ℝ) / (2 * (W : ℝ) + 1)) * (2 * (W : ℝ) + 1) := by
      push_cast; field_simp
    have h3 : |((Sl j - k j * (2 * W + 1) : ℤ) : ℝ)| < 7 * (2 * (W : ℝ) + 1) := by
      rw [h2, abs_mul, abs_neg, abs_of_pos hDR]
      exact mul_lt_mul_of_pos_right h1 hDR
    exact_mod_cast h3
  · change |∑ j ∈ univ.filter (fun j => cl j = c), (Sl j - (ln j.1 : ℤ) * (2 * W + 1))| < 3 * (2 * W + 1)
    have h1 : |∑ i ∈ univ.filter (fun i => cl i = c), ((k i : ℝ) - (Sl i : ℝ) / (2 * (W : ℝ) + 1))| < 3 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using kcl c
    have h2 : ((∑ j ∈ univ.filter (fun j => cl j = c), (Sl j - (ln j.1 : ℤ) * (2 * W + 1)) : ℤ) : ℝ) =
        -(∑ j ∈ univ.filter (fun j => cl j = c), ((k j : ℝ) - (Sl j : ℝ) / (2 * (W : ℝ) + 1))) * (2 * (W : ℝ) + 1) := by
      rw [← sum_neg_distrib, sum_mul]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      have hlnR : (ln j.1 : ℝ) = (k j : ℝ) := by exact_mod_cast hln_lg j
      rw [hlnR]; field_simp
    have h3 : |((∑ j ∈ univ.filter (fun j => cl j = c), (Sl j - (ln j.1 : ℤ) * (2 * W + 1)) : ℤ) : ℝ)| < 3 * (2 * (W : ℝ) + 1) := by
      rw [h2, abs_mul, abs_neg, abs_of_pos hDR]
      exact mul_lt_mul_of_pos_right h1 hDR
    exact_mod_cast h3

end LargeTrees.LongChains
