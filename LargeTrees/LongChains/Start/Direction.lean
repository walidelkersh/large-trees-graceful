import Mathlib

/-!
# Classes 3/4: forward or backward start (Younso, `unrestricted_quotient_start.tex` §2)

`scale_choice`: relative chain lengths `a j 0 ≥ 1`, `a j i ≤ Z` for `1 ≤ i ≤ 2r+1`. After passing to a subsequence, for every small `ε`
(the size of `D` relative to the mean length) either some `J > r` gives a forward start (all chains before `J` very short or long on the
scale `ε`), or some chain `i₀ ≤ r` is long enough to carry the tail of a backward start on the next `r+1` chains.
-/

namespace LargeTrees.LongChains
open Filter Topology Finset
open scoped ENNReal NNReal

theorem scale_choice {r : ℕ} {a : ℕ → ℕ → ℝ} {Z : ℝ} (hZ0 : 0 ≤ Z) (h0 : ∀ j, 1 ≤ a j 0) (hZ : ∀ j i, 1 ≤ i → i ≤ 2*r+1 → a j i ≤ Z) {C₂ C₃ δ : ℝ} (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hδ : 0 < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ M ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ᶠ j in atTop,
      (∃ J, r < J ∧ J ≤ 2*r+1 ∧ a (φ j) 0 ≤ M ∧ C₂*ε ≤ a (φ j) 0 ∧ C₂*ε ≤ a (φ j) J ∧ ∀ i, 1 ≤ i → i < J → a (φ j) i ≤ δ*ε ∨ C₂*ε ≤ a (φ j) i) ∨
      ∃ i₀ ≤ r, ∃ b, 0 ≤ b ∧ b ≤ M ∧ (∀ i, i₀ < i → i ≤ i₀+r+1 → a (φ j) i ≤ b) ∧ C₃*(b+ε)^2/ε ≤ a (φ j) i₀ := by
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq fun j => fun i : Fin (2*r+2) => ENNReal.ofReal (a j i)
  have hLi : ∀ i (hi : i < 2*r+2), Tendsto (fun j => ENNReal.ofReal (a (φ j) i)) atTop (𝓝 (L ⟨i, hi⟩)) := fun i hi => (tendsto_pi_nhds.1 hL) ⟨i, hi⟩
  have zero : ∀ i (hi : i < 2*r+2), L ⟨i, hi⟩ = 0 → ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, a (φ j) i ≤ η := fun i hi h η hη => by
    filter_upwards [(hLi i hi).eventually (gt_mem_nhds (show L ⟨i, hi⟩ < ENNReal.ofReal η by rw [h]; exact ENNReal.ofReal_pos.2 hη))] with j hj
    exact ((ENNReal.ofReal_lt_ofReal_iff hη).1 hj).le
  have pos : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ hi : i < 2*r+2, L ⟨i, hi⟩ ≠ 0 → ∀ᶠ j in atTop, c ≤ a (φ j) i := fun i => by
    by_cases hi : ∃ hi : i < 2*r+2, L ⟨i, hi⟩ ≠ 0
    · obtain ⟨hi, h⟩ := hi
      obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 h)
      refine ⟨c, by exact_mod_cast h1, fun _ _ => ?_⟩
      filter_upwards [(hLi i hi).eventually (lt_mem_nhds h2)] with j hj
      rw [← ENNReal.ofReal_coe_nnreal] at hj
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hj).1.le
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  have top : ∀ B : ℝ, L ⟨0, by omega⟩ = ⊤ → ∀ᶠ j in atTop, B ≤ a (φ j) 0 := fun B h => by
    filter_upwards [(hLi 0 (by omega)).eventually (lt_mem_nhds (show ENNReal.ofReal B < L ⟨0, by omega⟩ by rw [h]; exact ENNReal.ofReal_lt_top))] with j hj
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hj).1.le
  have bdd : L ⟨0, by omega⟩ ≠ ⊤ → ∃ B : ℝ, ∀ᶠ j in atTop, a (φ j) 0 ≤ B := fun h => by
    obtain ⟨c, h1, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_top_iff_ne_top.2 h)
    refine ⟨c, ?_⟩
    filter_upwards [(hLi 0 (by omega)).eventually (gt_mem_nhds h1)] with j hj
    rw [← ENNReal.ofReal_coe_nnreal] at hj
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hj).1.le
  have L0 : L ⟨0, by omega⟩ ≠ 0 := fun h => by
    obtain ⟨j, hj⟩ := (zero 0 (by omega) h (1/2) (by norm_num)).exists
    have := h0 (φ j); linarith
  choose c' c0 c1 using pos
  obtain ⟨i₁, -, hmin⟩ := exists_min_image (range (2*r+2)) c' ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨c, hc⟩ : ∃ c, c = c' i₁ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ c0 i₁
  have hpos : ∀ i (hi : i < 2*r+2), L ⟨i, hi⟩ ≠ 0 → ∀ᶠ j in atTop, c ≤ a (φ j) i := fun i hi h => by
    filter_upwards [c1 i hi h] with j hj; exact (hc ▸ hmin i (mem_range.2 hi)).trans hj
  by_cases ht : L ⟨0, by omega⟩ = ⊤
  · refine ⟨φ, hφ, Z, 1, one_pos, fun ε hε _ => ?_⟩
    filter_upwards [top (C₃*(Z+ε)^2/ε) ht] with j hj
    exact .inr ⟨0, Nat.zero_le _, Z, hZ0, le_rfl, fun i h1 h2 => hZ _ i h1 (by omega), hj⟩
  obtain ⟨B, hB⟩ := bdd ht
  have hε0 : 0 < min (c/C₂) (c/(4*C₃)) := lt_min (by positivity) (by positivity)
  refine ⟨φ, hφ, max B (min (c/C₂) (c/(4*C₃))), _, hε0, fun ε hε hε0 => ?_⟩
  have e1 : C₂*ε ≤ c := by have := (le_div_iff₀ hC₂).1 (hε0.trans (min_le_left _ _)); linarith
  have e2 : 4*C₃*ε ≤ c := by have := (le_div_iff₀ (by positivity : 0 < 4*C₃)).1 (hε0.trans (min_le_right _ _)); linarith
  by_cases hJ : ∃ J, ∃ hJ : J < 2*r+2, r < J ∧ L ⟨J, hJ⟩ ≠ 0
  · obtain ⟨J, hJ1, hJ2, hJ3⟩ := hJ
    have hall : ∀ᶠ j in atTop, ∀ i ∈ range (2*r+2), a (φ j) i ≤ δ*ε ∨ C₂*ε ≤ a (φ j) i := (eventually_all_finset _).2 fun i hi => by
      have hi := mem_range.1 hi
      by_cases h : L ⟨i, hi⟩ = 0
      · filter_upwards [zero i hi h (δ*ε) (by positivity)] with j hj; exact .inl hj
      · filter_upwards [hpos i hi h] with j hj; exact .inr (e1.trans hj)
    filter_upwards [hB, hpos 0 (by omega) L0, hpos J hJ1 hJ3, hall] with j h1 h2 h3 h4
    exact .inl ⟨J, hJ2, by omega, h1.trans (le_max_left _ _), e1.trans h2, e1.trans h3, fun i _ hi => h4 i (mem_range.2 (by omega))⟩
  · classical
    have hne : ((range (r+1)).filter fun i => ∃ hi : i < 2*r+2, L ⟨i, hi⟩ ≠ 0).Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), by omega, L0⟩⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = max' _ hne := ⟨_, rfl⟩
    have hm := max'_mem _ hne
    rw [← hi₀] at hm
    obtain ⟨g1, g2, g3⟩ := mem_filter.1 hm
    have g1 := mem_range.1 g1
    have hall : ∀ᶠ j in atTop, ∀ i ∈ Ioc i₀ (i₀+r+1), a (φ j) i ≤ ε := (eventually_all_finset _).2 fun i hi => by
      obtain ⟨h1, h2⟩ := mem_Ioc.1 hi
      refine zero i (by omega) (Classical.byContradiction fun h => ?_) ε hε
      by_cases h3 : r < i
      · exact hJ ⟨i, by omega, h3, h⟩
      · have h4 : i ≤ i₀ := by rw [hi₀]; exact le_max' _ i (mem_filter.2 ⟨mem_range.2 (by omega), ⟨by omega, h⟩⟩)
        omega
    filter_upwards [hall, hpos i₀ g2 g3] with j h1 h2
    refine .inr ⟨i₀, by omega, ε, hε.le, hε0.trans (le_max_right _ _), fun i h3 h4 => h1 i (mem_Ioc.2 ⟨h3, h4⟩), le_trans (le_of_eq ?_) (e2.trans h2)⟩
    field_simp; ring

end LargeTrees.LongChains
