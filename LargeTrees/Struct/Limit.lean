import Mathlib

/-!
# Limits along an ultrafilter

For trees `G j` on `M j + 1` vertices: the vertices of high degree form a small set `HD j` outside which the degrees are
uniformly integrable (`exists_hd`). Vertices of linear degree beyond a fixed threshold carry little mass (`exists_gap`).
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph Filter Topology
open scoped Classical

theorem ultra_lim (𝒰 : Ultrafilter ℕ) {f : ℕ → ℝ} {b : ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ b) :
    ∃ a, 0 ≤ a ∧ a ≤ b ∧ Tendsto f 𝒰 (𝓝 a) := by
  obtain ⟨a, ha, h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=b)).ultrafilter_le_nhds (𝒰.map f) (by
    rw [le_principal_iff]
    show f ⁻¹' _ ∈ (𝒰 : Filter ℕ)
    exact univ_mem' hf)
  exact ⟨a, ha.1, ha.2, h⟩

/-- Degree sum above `D`. -/
def mass {m : ℕ} (G : SimpleGraph (Fin (m+1))) (D : ℕ) : ℕ := ∑ v ∈ univ.filter (fun v => D < G.degree v), G.degree v

theorem mass_le {m : ℕ} {G : SimpleGraph (Fin (m+1))} (ht : G.IsTree) (D : ℕ) : mass G D ≤ 2*m := by
  have h1 := ht.card_edgeFinset
  rw [Fintype.card_fin] at h1
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : mass G D ≤ ∑ v, G.degree v := sum_le_sum_of_subset (filter_subset _ _)
  omega

theorem mass_split {m : ℕ} (G : SimpleGraph (Fin (m+1))) {D D' : ℕ} (h : D ≤ D') :
    ∑ v ∈ univ.filter (fun v => D < G.degree v ∧ G.degree v ≤ D'), G.degree v + mass G D' = mass G D := by
  unfold mass
  rw [← sum_union (disjoint_left.2 fun v h1 h2 => by
    have := (mem_filter.1 h1).2.2; have := (mem_filter.1 h2).2; omega)]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_union, mem_filter, mem_univ, true_and]
  omega

theorem card_high {m : ℕ} {G : SimpleGraph (Fin (m+1))} (ht : G.IsTree) (D : ℕ) :
    (univ.filter fun v => D < G.degree v).card*(D+1) ≤ 2*m := by
  refine le_trans ?_ (mass_le ht D)
  rw [← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2

variable {M : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (M j+1))} {𝒰 : Ultrafilter ℕ}

/-- **Uniform integrability outside few vertices.** -/
theorem exists_hd (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (ht : ∀ j, (G j).IsTree) (hM : ∀ j, 0 < M j) :
    ∃ HD : ∀ j, Finset (Fin (M j+1)), (∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((HD j).card : ℝ) ≤ ε*M j) ∧
      ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ᶠ j in 𝒰,
        ((∑ v ∈ univ.filter (fun v => v ∉ HD j ∧ D < (G j).degree v), (G j).degree v : ℕ) : ℝ) ≤ ε*M j := by
  have hM' (j) : (0:ℝ) < M j := by exact_mod_cast hM j
  let t (D j : ℕ) : ℝ := (mass (G j) D : ℝ)/M j
  have ht2 (D j) : 0 ≤ t D j ∧ t D j ≤ 2 := by
    refine ⟨by positivity, ?_⟩
    show (mass (G j) D : ℝ)/M j ≤ 2
    rw [div_le_iff₀ (hM' j)]; exact_mod_cast mass_le (ht j) D
  choose a ha0 _ hal using fun D => ultra_lim 𝒰 (ht2 D)
  have hbd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨D, rfl⟩; exact ha0 D⟩
  let P (k j : ℕ) : Prop := ∀ i ≤ k, |t i j - a i| ≤ 1/(k+1)
  have hP (k) : ∀ᶠ j in 𝒰, P k j := by
    have h1 : ∀ i ∈ range (k+1), ∀ᶠ j in 𝒰, |t i j - a i| ≤ 1/(k+1) := fun i _ => by
      filter_upwards [Metric.tendsto_nhds.1 (hal i) (1/(k+1)) (by positivity)] with j hj
      rw [Real.dist_eq] at hj; exact hj.le
    filter_upwards [(eventually_all_finset _).2 h1] with j hj i hi
    exact hj i (mem_range.2 (by omega))
  let K (j : ℕ) : ℕ := Nat.findGreatest (fun k => P k j) j
  have hK (k) : ∀ᶠ j in 𝒰, k ≤ K j ∧ P (K j) j := by
    filter_upwards [hP k, h𝒰 (eventually_ge_atTop k)] with j h1 h2
    exact ⟨Nat.le_findGreatest h2 h1, Nat.findGreatest_spec (P:=fun k => P k j) h2 h1⟩
  refine ⟨fun j => univ.filter fun v => K j < (G j).degree v, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge (2/ε)
    filter_upwards [hK k] with j hj
    have h1 : (((univ.filter fun v => K j < (G j).degree v).card : ℕ) : ℝ)*(K j+1) ≤ 2*M j := by
      exact_mod_cast card_high (ht j) (K j)
    have h2 : (k:ℝ) ≤ K j := by exact_mod_cast hj.1
    have h3 : 2 ≤ ε*(K j+1) := by
      rw [div_le_iff₀ hε] at hk
      nlinarith only [hk, h2, hε]
    have h4 : (0:ℝ) < K j + 1 := by positivity
    refine le_of_mul_le_mul_right (h1.trans ?_) h4
    have := mul_le_mul_of_nonneg_right h3 (hM' j).le
    linarith only [this]
  · obtain ⟨D, hD⟩ : ∃ D, a D < (⨅ D, a D) + ε/2 := exists_lt_of_ciInf_lt (by linarith only [hε])
    obtain ⟨k, hk⟩ := exists_nat_ge (4/ε)
    refine ⟨D, ?_⟩
    filter_upwards [hK (max D k)] with j ⟨hj, hj'⟩
    have hDK : D ≤ K j := (le_max_left _ _).trans hj
    have h2 : (k:ℝ) ≤ K j := by exact_mod_cast (le_max_right _ _).trans hj
    have h1 := (abs_le.1 (hj' D hDK)).2
    have h3 := (abs_le.1 (hj' (K j) le_rfl)).1
    have h4 : (⨅ D, a D) ≤ a (K j) := ciInf_le hbd _
    have h5 : 1/((K j:ℝ)+1) ≤ ε/4 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hk
      nlinarith only [hk, h2, hε]
    have h6 : t D j - t (K j) j ≤ ε := by linarith only [h1, h3, h4, h5, hD]
    have h7 := mass_split (G j) hDK
    have h8 : (univ.filter fun v => v ∉ (univ.filter fun v => K j < (G j).degree v) ∧ D < (G j).degree v) =
        univ.filter fun v => D < (G j).degree v ∧ (G j).degree v ≤ K j := by
      ext v; simp only [mem_filter, mem_univ, true_and, not_lt]; exact and_comm
    rw [h8]
    have h9 : ((∑ v ∈ univ.filter (fun v => D < (G j).degree v ∧ (G j).degree v ≤ K j), (G j).degree v : ℕ) : ℝ) =
        (t D j - t (K j) j)*M j := by
      show _ = ((mass (G j) D : ℝ)/M j - (mass (G j) (K j) : ℝ)/M j)*M j
      rw [sub_mul, div_mul_cancel₀ _ (hM' j).ne', div_mul_cancel₀ _ (hM' j).ne', ← h7]
      push_cast; ring
    rw [h9]
    exact mul_le_mul_of_nonneg_right h6 (hM' j).le

/-- **A gap in the linear degrees.** -/
theorem exists_gap (ht : ∀ j, (G j).IsTree) (hM : ∀ j, 0 < M j) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ∀ᶠ j in 𝒰,
      ((∑ v ∈ univ.filter (fun v => ν*M j ≤ (G j).degree v ∧ ((G j).degree v : ℝ) < ν₀*M j), (G j).degree v : ℕ) : ℝ) ≤
        κ*M j := by
  have hM' (j) : (0:ℝ) < M j := by exact_mod_cast hM j
  let S (ν : ℝ) (j : ℕ) : ℕ := ∑ v ∈ univ.filter (fun v => ν*M j ≤ (G j).degree v), (G j).degree v
  have hS (ν : ℝ) (j) : 0 ≤ (S ν j : ℝ)/M j ∧ (S ν j : ℝ)/M j ≤ 2 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (hM' j)]
    have h1 := (ht j).card_edgeFinset
    rw [Fintype.card_fin] at h1
    have h2 := (G j).sum_degrees_eq_twice_card_edges
    have h3 : S ν j ≤ ∑ v, (G j).degree v := sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (by omega : S ν j ≤ 2*M j)
  choose a ha0 ha2 hal using fun ν => ultra_lim 𝒰 (hS ν)
  have hbd : BddAbove (a '' Set.Ioi 0) := ⟨2, by rintro _ ⟨ν, _, rfl⟩; exact ha2 ν⟩
  have hne : (a '' Set.Ioi 0).Nonempty := ⟨a 1, 1, Set.mem_Ioi.2 one_pos, rfl⟩
  obtain ⟨_, ⟨ν₀, h0, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup (a '' Set.Ioi 0)) (half_pos hκ))
  refine ⟨ν₀, h0, fun ν hν => ?_⟩
  have h2 : a ν ≤ sSup (a '' Set.Ioi 0) := le_csSup hbd ⟨ν, hν, rfl⟩
  have h3 := (hal ν).sub (hal ν₀)
  have h4 : ∀ᶠ j in 𝒰, (S ν j : ℝ)/M j - (S ν₀ j : ℝ)/M j < κ :=
    h3.eventually (gt_mem_nhds (by linarith only [h1, h2, hκ]))
  filter_upwards [h4] with j hj
  have h5 : ∑ v ∈ univ.filter (fun v => ν*M j ≤ (G j).degree v ∧ ((G j).degree v : ℝ) < ν₀*M j), (G j).degree v ≤
      S ν j - S ν₀ j ∨ ν₀ ≤ ν := by
    by_cases h6 : ν₀ ≤ ν
    · exact .inr h6
    · left
      have h7 : S ν j = ∑ v ∈ univ.filter (fun v => ν*M j ≤ (G j).degree v ∧ ((G j).degree v : ℝ) < ν₀*M j), (G j).degree v +
          S ν₀ j := by
        simp only [S]
        rw [← sum_union (disjoint_left.2 fun v h1 h2 => absurd (mem_filter.1 h1).2.2 (not_lt.2 (mem_filter.1 h2).2))]
        refine sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          rcases lt_or_le ((G j).degree v : ℝ) (ν₀*M j) with h8 | h8
          exacts [.inl ⟨h, h8⟩, .inr h8]
        · rintro (h | h)
          · exact h.1
          · exact (mul_le_mul_of_nonneg_right (not_le.1 h6).le (hM' j).le).trans h
      omega
  rcases h5 with h5 | h5
  · have h6 : S ν₀ j ≤ S ν j ∨ S ν j < S ν₀ j := le_or_lt _ _
    have h7 : (S ν j : ℝ) - S ν₀ j ≤ κ*M j := by
      rw [← sub_div, div_lt_iff₀ (hM' j)] at hj; exact hj.le
    rcases h6 with h6 | h6
    · refine le_trans ?_ h7
      rw [← Nat.cast_sub h6]; exact_mod_cast h5
    · have h8 : ∑ v ∈ univ.filter (fun v => ν*M j ≤ (G j).degree v ∧ ((G j).degree v : ℝ) < ν₀*M j), (G j).degree v = 0 := by omega
      rw [h8, Nat.cast_zero]; exact (mul_pos hκ (hM' j)).le
  · rw [filter_false_of_mem fun v _ h => absurd (h.2.trans_le (mul_le_mul_of_nonneg_right h5 (hM' j).le)) (not_lt.2 h.1)]
    rw [sum_empty, Nat.cast_zero]; exact (mul_pos hκ (hM' j)).le

end LargeTrees.Struct
