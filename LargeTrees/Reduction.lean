import Mathlib

/-!
# Younso, *Every sufficiently large tree is graceful*: statement and Proposition 1

Source: Hexagon 2612.01789v4 (revision 1.5, 13 December 2026), `paper.tex` Section 1.

This file states the main theorem and the four classes of failure sequences of
Proposition 1, and proves the reduction (Proposition 1) itself. The four case
theorems are proved in `BoundedSkeleton`, `ManyLeaves` and `LongChains` and joined in `Main.lean`.

Conventions follow Jonathan Dumas's `graceful_with_two_densities`: a tree on
`n` vertices is a `SimpleGraph (Fin n)` with `IsTree`, and a graceful labelling
is a permutation of `Fin n` whose edge differences are exactly `1, …, n - 1`.

Skeleton quantities need no new graph. Suppressing vertices of degree two keeps
the degree of every other vertex, so the skeleton vertices are the vertices of
degree `≠ 2`, the skeleton has `m = #skel - 1` edges, and its degrees are the
original degrees.
-/

open Finset Filter Topology
open scoped Classical

noncomputable section

namespace LargeTrees

variable {n : ℕ}

/-- A graceful labelling: a permutation of `Fin n` whose edge differences are
exactly `1, …, n - 1`. Same edge-length map as Dumas's theorem, without the
prescribed zero. -/
def Graceful (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Equiv.Perm (Fin n),
    Set.BijOn (Sym2.lift ⟨fun i j => ((f i).val - ((f j).val : ℤ)).natAbs,
      fun i j => by dsimp; omega⟩) ↑G.edgeFinset (Set.Icc 1 (n - 1))

/-- **Main theorem** (Younso): every sufficiently large tree is graceful. -/
def MainStatement : Prop :=
  ∃ n₀, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree → Graceful G

/-- Skeleton vertices: the vertices of degree `≠ 2`. -/
def skel (G : SimpleGraph (Fin n)) : Finset (Fin n) := univ.filter fun v => G.degree v ≠ 2

/-- Number of skeleton edges `m`. -/
def m (G : SimpleGraph (Fin n)) : ℕ := (skel G).card - 1

/-- Number of leaves. -/
def leafCount (G : SimpleGraph (Fin n)) : ℕ := (univ.filter fun v => G.degree v = 1).card

/-- Mean replacement length `A = (n - 1) / m`. -/
def meanLength (G : SimpleGraph (Fin n)) : ℝ := ((n : ℝ) - 1) / m G

/-- Skeleton degree mass above `B` outside `X`: `∑_{v ∉ X, d_v > B} d_v`. -/
def tailMass (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (B : ℕ) : ℕ :=
  ∑ v ∈ univ.filter (fun v => v ∉ X ∧ G.degree v ≠ 2 ∧ B < G.degree v), G.degree v

/-- The tail `t(B) = m⁻¹ ∑_{d_v > B} d_v` of the proof of Proposition 1. -/
def tailRatio (G : SimpleGraph (Fin n)) (B : ℕ) : ℝ := (tailMass G ∅ B : ℝ) / m G

/-- A sequence of graphs `G j` on `Fin (N j)`. -/
structure TreeSeq where
  N : ℕ → ℕ
  G : ∀ j, SimpleGraph (Fin (N j))

/-- The subsequence along `φ`. -/
def TreeSeq.comp (S : TreeSeq) (φ : ℕ → ℕ) : TreeSeq := ⟨fun j => S.N (φ j), fun j => S.G (φ j)⟩

/-- A sequence of failures: nongraceful trees whose orders tend to infinity. -/
def Failures (S : TreeSeq) : Prop :=
  (∀ j, (S.G j).IsTree ∧ ¬ Graceful (S.G j)) ∧ Tendsto S.N atTop atTop

/-- Class 1: the skeleton size stays bounded. -/
def Class1 (S : TreeSeq) : Prop := ∃ M, ∀ j, m (S.G j) ≤ M

/-- Class 2: the leaf count is at least `η n` for some fixed `η > 0`. -/
def Class2 (S : TreeSeq) : Prop := ∃ η : ℝ, 0 < η ∧ ∀ j, η * S.N j ≤ leafCount (S.G j)

/-- Both `m` and `A` tend to infinity. -/
def Growing (S : TreeSeq) : Prop :=
  Tendsto (fun j => m (S.G j)) atTop atTop ∧ Tendsto (fun j => meanLength (S.G j)) atTop atTop

/-- Uniformly integrable skeleton degrees outside `X`:
`lim_{B → ∞} limsup_j m⁻¹ ∑_{v ∉ X_j, d_v > B} d_v = 0`, written with `ε`
(the tail is antitone in `B`, so the two forms agree). -/
def UnifInt (S : TreeSeq) (X : ∀ j, Finset (Fin (S.N j))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ j in atTop, (tailMass (S.G j) (X j) B : ℝ) ≤ ε * m (S.G j)

/-- Class 3: `m, A → ∞` and the skeleton degrees are uniformly integrable. -/
def Class3 (S : TreeSeq) : Prop := Growing S ∧ UnifInt S (fun _ => ∅)

/-- Class 4: `m, A → ∞`, some `o(m)` vertices have total degree `Ω(m)`, and the
degrees are uniformly integrable on the complement. -/
def Class4 (S : TreeSeq) : Prop := Growing S ∧ ∃ X : ∀ j, Finset (Fin (S.N j)),
  Tendsto (fun j => ((X j).card : ℝ) / m (S.G j)) atTop (𝓝 0) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * m (S.G j) ≤ ∑ v ∈ X j, ((S.G j).degree v : ℝ)) ∧
  UnifInt S X

/-! ### Degree counts in a tree -/

/-- In a tree the skeleton degrees sum to `2m`. -/
theorem skel_degree_sum {G : SimpleGraph (Fin n)} (hG : G.IsTree) :
    ∑ v ∈ skel G, G.degree v = 2 * m G := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have he := hG.card_edgeFinset
  rw [Fintype.card_fin] at he
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun v => G.degree v ≠ 2)
    (fun v => G.degree v)
  have h2 : ∑ v ∈ univ.filter (fun v => ¬ G.degree v ≠ 2), G.degree v =
      2 * (univ.filter (fun v => ¬ G.degree v ≠ 2)).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_filter, not_not] at hv
    simp [hv.2]
  have hc := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
    (fun v => G.degree v ≠ 2)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  unfold m skel
  omega

/-- Every vertex of a tree with at least two vertices has a neighbour. -/
theorem degree_pos {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hn : 2 ≤ n) (v : Fin n) :
    0 < G.degree v := by
  obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  obtain ⟨p⟩ := hG.1.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ => exact G.degree_pos_iff_exists_adj v |>.2 ⟨_, h⟩

/-- The skeleton has at most twice as many edges as the tree has leaves. -/
theorem m_le_two_leafCount {G : SimpleGraph (Fin n)} (hG : G.IsTree) :
    m G ≤ 2 * leafCount G := by
  by_cases hn : n ≤ 1
  · have : (skel G).card ≤ 1 :=
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hn)
    unfold m; omega
  push_neg at hn
  have hs := skel_degree_sum hG
  -- `d + 2·[d = 1] ≥ 3` on skeleton vertices, since `d ≥ 1` and `d ≠ 2`
  have hpt : ∑ v ∈ skel G, 3 ≤ ∑ v ∈ skel G, (G.degree v + 2 * if G.degree v = 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have h1 := degree_pos hG hn v
    simp only [skel, Finset.mem_filter] at hv
    split_ifs with h <;> omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, smul_eq_mul] at hpt
  have hleaf : (Finset.filter (fun v => G.degree v = 1) (skel G)).card = leafCount G := by
    unfold leafCount skel
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have hm : m G = (skel G).card - 1 := rfl
  simp only [Nat.cast_id] at hpt
  omega

theorem tailMass_le {G : SimpleGraph (Fin n)} (hG : G.IsTree) (X : Finset (Fin n)) (B : ℕ) :
    tailMass G X B ≤ 2 * m G := by
  rw [← skel_degree_sum hG]
  refine Finset.sum_le_sum_of_subset fun v hv => ?_
  simp only [skel, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.2.1⟩

theorem tailMass_anti (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) {B B' : ℕ} (h : B ≤ B') :
    tailMass G X B' ≤ tailMass G X B := by
  refine Finset.sum_le_sum_of_subset fun v hv => ?_
  simp only [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.1, hv.2.2.1, by omega⟩

theorem tailMass_eq {G : SimpleGraph (Fin n)} (hG : G.IsTree) (B : ℕ) :
    (tailMass G ∅ B : ℝ) = tailRatio G B * m G := by
  unfold tailRatio
  rcases Nat.eq_zero_or_pos (m G) with h | h
  · have := tailMass_le hG ∅ B
    rw [h] at this ⊢
    simp only [mul_zero, Nat.le_zero] at this
    simp [this]
  · field_simp

theorem tailRatio_mem {G : SimpleGraph (Fin n)} (hG : G.IsTree) (B : ℕ) :
    tailRatio G B ∈ Set.Icc (0 : ℝ) 2 := by
  unfold tailRatio
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (m G) with h | h
  · simp [h]
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    exact_mod_cast tailMass_le hG ∅ B

theorem tailRatio_anti (G : SimpleGraph (Fin n)) {B B' : ℕ} (h : B ≤ B') :
    tailRatio G B' ≤ tailRatio G B := by
  unfold tailRatio
  exact div_le_div_of_nonneg_right (by exact_mod_cast tailMass_anti G ∅ h) (Nat.cast_nonneg _)

theorem inv_succ_lt {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : ⌈2 / ε⌉₊ < k) :
    (1 : ℝ) / (k + 1) < ε / 2 := by
  have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈2 / ε⌉₊ : ℕ) : ℝ) < k := by exact_mod_cast hk
  have h3 : 2 / ε < (k : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ hε] at h3
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-! ### Proposition 1 -/

/-- Every sequence of failures has a subsequence in one of the four classes. -/
theorem split (S : TreeSeq) (hS : Failures S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Class1 (S.comp φ) ∨ Class2 (S.comp φ) ∨ Class3 (S.comp φ) ∨ Class4 (S.comp φ)) := by
  obtain ⟨htree, hN⟩ := hS
  -- Class 1 unless `m → ∞`
  by_cases hm : Tendsto (fun j => m (S.G j)) atTop atTop
  swap
  · rw [tendsto_atTop] at hm
    push_neg at hm
    obtain ⟨b, hb⟩ := hm
    obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hb)
    exact ⟨φ, hφ, Or.inl ⟨b, fun j => (not_le.1 (hφb j)).le⟩⟩
  -- Class 2 unless the leaf count is `o(n)`
  by_cases hl : ∃ η : ℝ, 0 < η ∧ ∃ᶠ j in atTop, η * S.N j ≤ leafCount (S.G j)
  · obtain ⟨η, hη, hfr⟩ := hl
    obtain ⟨φ, hφ, hφη⟩ := extraction_of_frequently_atTop hfr
    exact ⟨φ, hφ, Or.inr (Or.inl ⟨η, hη, hφη⟩)⟩
  push_neg at hl
  -- then `m = O(leaves) = o(n)`, so `A → ∞`
  have hA : Tendsto (fun j => meanLength (S.G j)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    set η : ℝ := 1 / (4 * (|b| + 1)) with hηdef
    have hη : 0 < η := by positivity
    filter_upwards [Filter.not_frequently.1 (hl η hη), hN.eventually_ge_atTop 2,
      hm.eventually_ge_atTop 1] with j hj hN2 hm1
    have hj' : (leafCount (S.G j) : ℝ) < η * S.N j := not_le.1 hj
    have hmR : (m (S.G j) : ℝ) ≤ 2 * leafCount (S.G j) := by
      exact_mod_cast m_le_two_leafCount (htree j).1
    have hm1R : (1 : ℝ) ≤ m (S.G j) := by exact_mod_cast hm1
    have hN2R : (2 : ℝ) ≤ S.N j := by exact_mod_cast hN2
    have hb1 : 0 < |b| + 1 := by positivity
    have key : (|b| + 1) * (m (S.G j) : ℝ) < S.N j / 2 := by
      have e : (|b| + 1) * (2 * (η * S.N j)) = S.N j / 2 := by
        rw [hηdef]; field_simp; ring
      calc (|b| + 1) * (m (S.G j) : ℝ) ≤ (|b| + 1) * (2 * leafCount (S.G j)) := by gcongr
        _ < (|b| + 1) * (2 * (η * S.N j)) := by gcongr
        _ = S.N j / 2 := e
    unfold meanLength
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self b, abs_nonneg b]
  -- compactness: a subsequence along which every tail `t_j(B)` converges
  let t : ℕ → ℕ → ℝ := fun j B => tailRatio (S.G j) B
  have ht_mem : ∀ j, t j ∈ Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 2) :=
    fun j B _ => tailRatio_mem (htree j).1 B
  obtain ⟨a, ha_mem, φ, hφ, hφa⟩ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq ht_mem
  have hconv : ∀ B, Tendsto (fun j => t (φ j) B) atTop (𝓝 (a B)) := tendsto_pi_nhds.1 hφa
  have ha0 : ∀ B, 0 ≤ a B := fun B => (ha_mem B (Set.mem_univ _)).1
  have hanti : Antitone a := fun B B' h =>
    le_of_tendsto_of_tendsto' (hconv B') (hconv B) fun j => tailRatio_anti _ h
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨B, rfl⟩; exact ha0 B⟩
  set τ := ⨅ B, a B with hτdef
  have hτ : Tendsto a atTop (𝓝 τ) := tendsto_atTop_ciInf hanti hbdd
  have hτle : ∀ B, τ ≤ a B := fun B => ciInf_le hbdd B
  have hτ0 : 0 ≤ τ := le_ciInf ha0
  -- diagonal: along `ψ`, `|t(B) - a(B)| ≤ 1/(k+1)` for all `B ≤ k`
  have hev : ∀ k : ℕ, ∀ᶠ j in atTop, ∀ B ≤ k, |t (φ j) B - a B| ≤ 1 / (k + 1) := by
    intro k
    have hfin : ∀ B ∈ Finset.range (k + 1), ∀ᶠ j in atTop, |t (φ j) B - a B| ≤ 1 / (k + 1) := by
      intro B _
      filter_upwards [Metric.tendsto_nhds.1 (hconv B) (1 / (k + 1)) (by positivity)] with j hj
      rw [Real.dist_eq] at hj
      exact hj.le
    filter_upwards [(Filter.eventually_all_finset _).2 hfin] with j hj B hB
    exact hj B (Finset.mem_range.2 (by omega))
  obtain ⟨ψ, hψ, hψP⟩ := extraction_forall_of_eventually hev
  have hχ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hgrow : Growing (S.comp (φ ∘ ψ)) :=
    ⟨hm.comp hχ.tendsto_atTop, hA.comp hχ.tendsto_atTop⟩
  have htreeχ : ∀ k, (S.G (φ (ψ k))).IsTree := fun k => (htree _).1
  rcases hτ0.eq_or_lt with h0 | hpos
  · -- Class 3: `τ = 0`
    refine ⟨φ ∘ ψ, hχ, Or.inr (Or.inr (Or.inl ⟨hgrow, ?_⟩))⟩
    intro ε hε
    obtain ⟨B, hB⟩ := ((tendsto_order.1 hτ).2 (ε / 2) (by rw [← h0]; linarith)).exists
    refine ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop B, eventually_gt_atTop ⌈2 / ε⌉₊] with k hkB hkε
    have h1 := (abs_le.1 (hψP k B hkB)).2
    have h2 := inv_succ_lt hε hkε
    have hr : t (φ (ψ k)) B ≤ ε := by linarith
    show (tailMass (S.G (φ (ψ k))) ∅ B : ℝ) ≤ ε * m (S.G (φ (ψ k)))
    rw [tailMass_eq (htreeχ k)]
    exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
  · -- Class 4: `τ > 0`, with `X_k` the vertices of degree above `k`
    refine ⟨φ ∘ ψ, hχ, Or.inr (Or.inr (Or.inr ⟨hgrow, ?_⟩))⟩
    let X : ∀ k, Finset (Fin (S.N (φ (ψ k)))) := fun k =>
      univ.filter fun v => (S.G (φ (ψ k))).degree v ≠ 2 ∧ k < (S.G (φ (ψ k))).degree v
    have hXmass : ∀ k, (∑ v ∈ X k, (S.G (φ (ψ k))).degree v) = tailMass (S.G (φ (ψ k))) ∅ k := by
      intro k
      unfold tailMass
      congr 1
      ext v
      simp [X]
    have hXcard : ∀ k, (k + 1) * (X k).card ≤ 2 * m (S.G (φ (ψ k))) := by
      intro k
      have h1 : (X k).card • (k + 1) ≤ ∑ v ∈ X k, (S.G (φ (ψ k))).degree v :=
        Finset.card_nsmul_le_sum _ _ _ fun v hv => by
          simp only [X, Finset.mem_filter] at hv; omega
      rw [smul_eq_mul] at h1
      rw [hXmass] at h1
      have := tailMass_le (htreeχ k) ∅ k
      nlinarith
    refine ⟨X, ?_, ⟨τ / 2, by positivity, ?_⟩, ?_⟩
    · -- `|X_k| = o(m)`
      have hlim : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun k => by positivity) fun k => ?_
      show ((X k).card : ℝ) / m (S.G (φ (ψ k))) ≤ 2 * (1 / ((k : ℝ) + 1))
      rcases Nat.eq_zero_or_pos (m (S.G (φ (ψ k)))) with h | h
      · simp only [h, CharP.cast_eq_zero, div_zero]
        positivity
      · have hc : ((k : ℝ) + 1) * (X k).card ≤ 2 * m (S.G (φ (ψ k))) := by
          exact_mod_cast hXcard k
        rw [div_le_iff₀ (by exact_mod_cast h)]
        rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
    · -- total degree `Ω(m)`
      filter_upwards [eventually_gt_atTop ⌈2 / (τ / 2)⌉₊] with k hk
      have h1 := (abs_le.1 (hψP k k le_rfl)).1
      have h2 := inv_succ_lt (by positivity : 0 < τ / 2) hk
      have hr : τ / 2 ≤ t (φ (ψ k)) k := by linarith [hτle k]
      show τ / 2 * (m (S.G (φ (ψ k))) : ℝ) ≤ ∑ v ∈ X k, ((S.G (φ (ψ k))).degree v : ℝ)
      rw [← Nat.cast_sum, hXmass, tailMass_eq (htreeχ k)]
      exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
    · -- uniform integrability outside `X_k`
      intro ε hε
      obtain ⟨B, hB⟩ := ((tendsto_order.1 hτ).2 (τ + ε / 2) (by linarith)).exists
      refine ⟨B, ?_⟩
      filter_upwards [eventually_ge_atTop B, eventually_gt_atTop ⌈2 / (ε / 2)⌉₊] with k hkB hk
      have hsplit : tailMass (S.G (φ (ψ k))) (X k) B + tailMass (S.G (φ (ψ k))) ∅ k =
          tailMass (S.G (φ (ψ k))) ∅ B := by
        rw [← hXmass]
        unfold tailMass
        rw [← Finset.sum_union]
        · congr 1
          ext v
          simp only [X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.not_mem_empty, not_false_eq_true]
          constructor
          · rintro (⟨-, h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2⟩
            · exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            by_cases h : k < (S.G (φ (ψ k))).degree v
            · exact Or.inr ⟨h1, h⟩
            · exact Or.inl ⟨fun h' => h h'.2, h1, h2⟩
        · rw [Finset.disjoint_left]
          intro v hv hv'
          simp only [X, Finset.mem_filter] at hv hv'
          exact hv.2.1 hv'
      have e1 := tailMass_eq (htreeχ k) B
      have e2 := tailMass_eq (htreeχ k) k
      have hB1 := (abs_le.1 (hψP k B hkB)).2
      have hk1 := (abs_le.1 (hψP k k le_rfl)).1
      have h2 := inv_succ_lt (by positivity : 0 < ε / 2) hk
      have hr : t (φ (ψ k)) B - t (φ (ψ k)) k ≤ ε := by linarith [hτle k]
      have hsplitR : (tailMass (S.G (φ (ψ k))) (X k) B : ℝ) =
          (t (φ (ψ k)) B - t (φ (ψ k)) k) * m (S.G (φ (ψ k))) := by
        have : (tailMass (S.G (φ (ψ k))) (X k) B : ℝ) + tailMass (S.G (φ (ψ k))) ∅ k =
            tailMass (S.G (φ (ψ k))) ∅ B := by exact_mod_cast hsplit
        rw [e1, e2] at this
        show _ = (tailRatio (S.G (φ (ψ k))) B - tailRatio (S.G (φ (ψ k))) k) * _
        linarith
      show (tailMass (S.G (φ (ψ k))) (X k) B : ℝ) ≤ ε * m (S.G (φ (ψ k)))
      rw [hsplitR]
      exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

/-- **Proposition 1.** If none of the four classes contains a sequence of
failures, every sufficiently large tree is graceful. -/
theorem reduction
    (h1 : ∀ S, Failures S → ¬ Class1 S) (h2 : ∀ S, Failures S → ¬ Class2 S)
    (h3 : ∀ S, Failures S → ¬ Class3 S) (h4 : ∀ S, Failures S → ¬ Class4 S) :
    MainStatement := by
  by_contra hne
  have hbad : ∀ k, ∃ n, k ≤ n ∧ ∃ G : SimpleGraph (Fin n), G.IsTree ∧ ¬ Graceful G := by
    intro k
    by_contra h
    push_neg at h
    exact hne ⟨k, fun n hn G hG => h n hn G hG⟩
  choose N hN G hG using hbad
  let S : TreeSeq := ⟨N, G⟩
  have hF : Failures S := ⟨hG, tendsto_atTop_mono hN tendsto_id⟩
  obtain ⟨φ, hφ, hc⟩ := split S hF
  have hF' : Failures (S.comp φ) := ⟨fun j => hF.1 (φ j), hF.2.comp hφ.tendsto_atTop⟩
  rcases hc with h | h | h | h
  exacts [h1 _ hF' h, h2 _ hF' h, h3 _ hF' h, h4 _ hF' h]

/-! ### The four cases

`BoundedSkeleton/Class1.lean` (`BoundedSkeleton.class1_holds`), `ManyLeaves/Class2.lean` (`ManyLeaves.class2_holds`), `LongChains/Class3.lean`
(`LongChains.class3_holds`), `LongChains/Class4.lean` (`LongChains.class4_holds`); joined in `Main.lean`. -/

end LargeTrees
