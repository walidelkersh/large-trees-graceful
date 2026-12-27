import LargeTrees.BoundedSkeleton.RootedTrees

/-!
# Cutting a tree into bare sections

In a tree rooted at `z`, let `E` be a set of leaves at `z` and `D` the number of other leaves. For
every `ℓ ≥ 1` all but `|E| + 2ℓD + 1` vertices lie in disjoint bare downward paths of `ℓ` vertices.
-/

open Finset SimpleGraph RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

/-- Off the root and `E` there are at most `2D` vertices of degree `≠ 2`. -/
theorem card_skel_le (ht : G.IsTree) (E : Finset (Fin n))
    (hE : ∀ v ∈ E, G.Adj z v ∧ G.degree v = 1) :
    ((skel G).erase z \ E).card ≤ 2 * (leafCount G - E.card) := by
  have hzE : z ∉ E := fun h => G.loopless z (hE z h).1
  have hEz : E ⊆ univ.erase z := fun v hv => mem_erase.2 ⟨fun h => hzE (h ▸ hv), mem_univ v⟩
  have hdz : E.card ≤ G.degree z := by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card fun v hv => (mem_neighborFinset _ _ _).2 (hE v hv).1
  have hn : 0 < n := z.pos
  have hsum : ∑ v, ((G.degree v : ℤ) - 2) = -2 := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := ht.card_edgeFinset
    rw [Fintype.card_fin] at h2
    rw [sum_sub_distrib, ← Nat.cast_sum, h1, sum_const, card_univ, Fintype.card_fin]
    push_cast
    simp only [nsmul_eq_mul]
    omega
  have hsE : ∑ v ∈ E, ((G.degree v : ℤ) - 2) = -(E.card : ℤ) := by
    rw [sum_congr rfl fun v hv => show ((G.degree v : ℤ) - 2) = -1 by rw [(hE v hv).2]; norm_num]
    simp
  rw [← add_sum_erase _ _ (mem_univ z), ← sum_sdiff hEz, hsE] at hsum
  have hpt : ∑ v ∈ univ.erase z \ E, ((if v ∈ skel G then (1 : ℤ) else 0) -
      2 * if G.degree v = 1 then 1 else 0) ≤ ∑ v ∈ univ.erase z \ E, ((G.degree v : ℤ) - 2) := by
    refine sum_le_sum fun v hv => ?_
    have hvz : v ≠ z := ne_of_mem_erase (mem_sdiff.1 hv).1
    have h1 : 0 < G.degree v := degree_pos ht (by
      have := v.isLt; have := z.isLt; have : v.val ≠ z.val := fun h => hvz (Fin.ext h); omega) v
    simp only [skel, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_boole] at hpt
  have e1 : (univ.erase z \ E).filter (fun v => v ∈ skel G) = (skel G).erase z \ E := by
    ext v; simp only [mem_filter, mem_sdiff, mem_erase, mem_univ, and_true]; tauto
  have e2 : ((univ.erase z \ E).filter fun v => G.degree v = 1).card + E.card ≤ leafCount G := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun v hv hv' =>
      (mem_sdiff.1 (mem_filter.1 hv).1).2 hv')]
    refine card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, ?_⟩
    rcases mem_union.1 hv with h | h
    · exact (mem_filter.1 h).2
    · exact (hE v h).2
  rw [e1] at hpt
  omega

/-- Cutting along marked vertices `Sk`; `E` is a set of marked vertices with marked parents. -/
theorem exists_sections_of (R : Prune.Rooted G z) (Sk E : Finset (Fin n))
    (hz : z ∈ Sk) (h2 : ∀ v, v ∉ Sk → G.degree v = 2) (hES : E ⊆ Sk.erase z)
    (hE : ∀ v ∈ E, R.p v ∈ Sk) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ (N : ℕ) (y : ℕ → ℕ → Fin n), n ≤ E.card + ℓ * N + ℓ * (Sk.erase z \ E).card + 1 ∧
      (∀ i < N, ∀ k < ℓ, y i k ∉ Sk) ∧
      (∀ i < N, ∀ k < ℓ, ∀ i' < N, ∀ k' < ℓ, y i k = y i' k' → i = i' ∧ k = k') ∧
      (∀ i < N, ∀ k, k + 1 < ℓ → R.p (y i (k + 1)) = y i k) ∧
      ∀ i < N, ∀ k, k + 1 < ℓ → ∀ v, v ≠ z → R.p v = y i k → v = y i (k + 1) := by
  set S' := Sk.erase z \ E with hS'
  have mS' : ∀ w ∈ S', w ∈ Sk ∧ w ≠ z := fun w hw =>
    ⟨mem_of_mem_erase (mem_sdiff.1 hw).1, ne_of_mem_erase (mem_sdiff.1 hw).1⟩
  -- the sections
  set I : Finset (Σ _ : Fin n, ℕ) := S'.sigma fun w => range ((upLen R Sk w - 1) / ℓ) with hI
  obtain ⟨s, idx, hs, -, -⟩ := BoundedSkeleton.enum ⟨z, 0⟩ I Encodable.encode Encodable.encode_injective.injOn
  have sI : ∀ i < I.card, (s i).1 ∈ Sk ∧ (s i).1 ≠ z ∧
      ((s i).2 + 1) * ℓ < upLen R Sk (s i).1 := fun i hi => by
    obtain ⟨h1, h3⟩ := mem_sigma.1 (hs i hi).1
    obtain ⟨h4, h5⟩ := mS' _ h1
    refine ⟨h4, h5, ?_⟩
    have h6 := (Nat.le_div_iff_mul_le hℓ).1 (Nat.succ_le_of_lt (mem_range.1 h3))
    have h7 := (upLen_spec R hz (s i).1).1
    rw [Nat.succ_eq_add_one] at h6
    omega
  let y : ℕ → ℕ → Fin n := fun i k => R.p^[((s i).2 + 1) * ℓ - k] (s i).1
  have hy : ∀ i < I.card, ∀ k < ℓ, y i k ∉ Sk := fun i hi k hk => by
    obtain ⟨-, -, h3⟩ := sI i hi
    have : ℓ ≤ ((s i).2 + 1) * ℓ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (upLen_spec R hz (s i).1).2.2 _ (by omega) (by omega)
  have hyz : ∀ i < I.card, ∀ k < ℓ, y i k ≠ z := fun i hi k hk h => hy i hi k hk (h ▸ hz)
  have hstep : ∀ i < I.card, ∀ k, k + 1 < ℓ → R.p (y i (k + 1)) = y i k := fun i hi k hk => by
    have : ℓ ≤ ((s i).2 + 1) * ℓ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    show R.p (R.p^[((s i).2 + 1) * ℓ - (k + 1)] (s i).1) = R.p^[((s i).2 + 1) * ℓ - k] (s i).1
    rw [← Function.iterate_succ_apply' R.p]
    congr 1; omega
  refine ⟨I.card, y, ?_, hy, ?_, hstep, ?_⟩
  · -- counting
    have h1 := sum_upLen R h2 hz
    rw [← sum_sdiff hES, ← hS'] at h1
    have h3 : ∑ w ∈ E, upLen R Sk w = E.card := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨h4, -, h5⟩ := upLen_spec R hz w
      by_contra h
      exact h5 1 le_rfl (by omega) (by rw [Function.iterate_one]; exact hE w hw)
    have h4 : ∑ w ∈ S', upLen R Sk w ≤ ∑ w ∈ S', (ℓ * ((upLen R Sk w - 1) / ℓ) + ℓ) :=
      sum_le_sum fun w _ => by
        have := Nat.lt_mul_div_succ (upLen R Sk w - 1) hℓ
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h4
    have h5 : I.card = ∑ w ∈ S', (upLen R Sk w - 1) / ℓ := by
      rw [hI, card_sigma]; exact sum_congr rfl fun w _ => card_range _

    rw [← h5, Nat.mul_comm S'.card] at h4
    omega
  · intro i hi k hk i' hi' k' hk' e
    obtain ⟨a1, a2, a3⟩ := sI i hi
    obtain ⟨b1, b2, b3⟩ := sI i' hi'
    obtain ⟨e1, e2⟩ := chain_inj R h2 hz _ _ _ _ a1 b1 a2 b2 (by omega) (by omega) e
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at e2
    have e3 : (s i).2 = (s i').2 := by
      rcases Nat.lt_trichotomy (s i).2 (s i').2 with h | h | h
      · have := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this; omega
      · exact h
      · have := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this; omega
    refine ⟨?_, by rw [e3] at e2; omega⟩
    rw [← (hs i hi).2, ← (hs i' hi').2]
    exact congrArg idx (Sigma.ext e1 (heq_of_eq e3))
  · intro i hi k hk v hv e
    exact unique_child R h2 hz (hy i hi k (by omega)) e (hstep i hi k hk) hv (hyz i hi _ hk)

theorem exists_sections (ht : G.IsTree) (R : Prune.Rooted G z) (E : Finset (Fin n))
    (hE : ∀ v ∈ E, G.Adj z v ∧ G.degree v = 1) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ (N : ℕ) (y : ℕ → ℕ → Fin n), n ≤ E.card + ℓ * N + ℓ * (2 * (leafCount G - E.card)) + 1 ∧
      (∀ i < N, ∀ k < ℓ, y i k ∉ E ∧ y i k ≠ z) ∧
      (∀ i < N, ∀ k < ℓ, ∀ i' < N, ∀ k' < ℓ, y i k = y i' k' → i = i' ∧ k = k') ∧
      (∀ i < N, ∀ k, k + 1 < ℓ → R.p (y i (k + 1)) = y i k) ∧
      ∀ i < N, ∀ k, k + 1 < ℓ → ∀ v, v ≠ z → R.p v = y i k → v = y i (k + 1) := by
  have hzE : z ∉ E := fun h => G.loopless z (hE z h).1
  have hES : E ⊆ (insert z (skel G)).erase z := fun v hv => mem_erase.2
    ⟨fun h => hzE (h ▸ hv), mem_insert_of_mem (mem_filter.2 ⟨mem_univ v, by rw [(hE v hv).2]; decide⟩)⟩
  obtain ⟨N, y, h1, h2, h3⟩ := exists_sections_of R (insert z (skel G)) E (mem_insert_self _ _)
    (fun v hv => by
      by_contra h
      exact hv (mem_insert_of_mem (mem_filter.2 ⟨mem_univ v, h⟩))) hES
    (fun v hv => by rw [R.first (hE v hv).1]; exact mem_insert_self _ _) hℓ
  refine ⟨N, y, h1.trans ?_, fun i hi k hk => ⟨fun h => h2 i hi k hk (mem_of_mem_erase (hES h)),
    fun h => h2 i hi k hk (h ▸ mem_insert_self _ _)⟩, h3⟩
  have := Nat.mul_le_mul_left ℓ (card_skel_le ht E hE)
  rw [erase_insert_eq_erase]
  omega

/-- The leaf parents. -/
noncomputable def leafParents (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => ∃ w, G.Adj v w ∧ G.degree w = 1

/-- At most `2k` vertices of degree at least three carry no leaf, `k` the number of leaf parents. -/
theorem card_branch_le (ht : G.IsTree) (hn : 2 ≤ n) :
    (univ.filter fun v => 3 ≤ G.degree v ∧ v ∉ leafParents G).card ≤ 2 * (leafParents G).card := by
  have hsum : ∑ v, ((G.degree v : ℤ) - 2) = -2 := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := ht.card_edgeFinset
    rw [Fintype.card_fin] at h2
    rw [sum_sub_distrib, ← Nat.cast_sum, h1, sum_const, card_univ, Fintype.card_fin]
    push_cast
    simp only [nsmul_eq_mul]
    omega
  -- every leaf is counted once at its parent
  have hdc : ∑ v, ((G.neighborFinset v).filter fun w => G.degree w = 1).card =
      ∑ w, if G.degree w = 1 then 1 else 0 := by
    have e : ∀ v, ((G.neighborFinset v).filter fun w => G.degree w = 1).card =
        ∑ w, if G.Adj v w ∧ G.degree w = 1 then 1 else 0 := fun v => by
      rw [← card_filter]; congr 1; ext w; simp
    rw [sum_congr rfl fun v _ => e v, sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : G.degree w = 1
    · simp only [h, and_true, if_true]
      rw [← card_filter, ← h, ← G.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [G.adj_comm]
    · simp [h]
  have hpt : ∑ v, ((if 3 ≤ G.degree v ∧ v ∉ leafParents G then (1 : ℤ) else 0) -
      2 * if v ∈ leafParents G then 1 else 0) ≤ ∑ v, (((G.degree v : ℤ) - 2) -
      (((G.neighborFinset v).filter fun w => G.degree w = 1).card : ℤ) +
      if G.degree v = 1 then 1 else 0) := by
    refine sum_le_sum fun v _ => ?_
    have h1 := degree_pos ht hn v
    have h2 : ((G.neighborFinset v).filter fun w => G.degree w = 1).card ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact card_filter_le _ _
    by_cases h : v ∈ leafParents G
    · simp only [h, not_true, and_false, if_false, if_true]
      split_ifs <;> omega
    · have h3 : ((G.neighborFinset v).filter fun w => G.degree w = 1).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw hd =>
          h (mem_filter.2 ⟨mem_univ v, w, (G.mem_neighborFinset v w).1 hw, hd⟩))
      rw [h3]
      simp only [h, not_false_eq_true, and_true, if_false]
      split_ifs <;> omega
  have hdc' : ∑ v, (((G.neighborFinset v).filter fun w => G.degree w = 1).card : ℤ) =
      ∑ w, if G.degree w = 1 then (1 : ℤ) else 0 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hdc
    push_cast at this
    exact this
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, hsum, hdc', sum_boole,
    sum_boole, filter_mem_eq_inter, univ_inter] at hpt
  push_cast at hpt
  omega

/-- Bare sections avoiding a set `X`, counted by the number of leaf parents. -/
theorem exists_bare_sections (ht : G.IsTree) (hn : 2 ≤ n) (R : Prune.Rooted G z)
    (X : Finset (Fin n)) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ (N : ℕ) (y : ℕ → ℕ → Fin n),
      n ≤ leafCount G + ℓ * N + ℓ * (X.card + 3 * (leafParents G).card) + 1 ∧
      (∀ i < N, ∀ k < ℓ, y i k ∉ X ∧ y i k ∉ leafParents G ∧ y i k ≠ z ∧ G.degree (y i k) = 2) ∧
      (∀ i < N, ∀ k < ℓ, ∀ i' < N, ∀ k' < ℓ, y i k = y i' k' → i = i' ∧ k = k') ∧
      (∀ i < N, ∀ k, k + 1 < ℓ → R.p (y i (k + 1)) = y i k) ∧
      ∀ i < N, ∀ k, k + 1 < ℓ → ∀ v, v ≠ z → R.p v = y i k → v = y i (k + 1) := by
  set Sk := insert z (X ∪ leafParents G ∪ skel G) with hSk
  set E := (univ.filter fun v => G.degree v = 1) \ insert z (X ∪ leafParents G) with hE
  have mSk : ∀ v, v ∉ Sk → v ≠ z ∧ v ∉ X ∧ v ∉ leafParents G ∧ G.degree v = 2 := fun v hv => by
    simp only [hSk, mem_insert, mem_union, skel, mem_filter, mem_univ, true_and, not_or,
      not_not] at hv
    exact ⟨hv.1, hv.2.1.1, hv.2.1.2, hv.2.2⟩
  have mE : ∀ v ∈ E, G.degree v = 1 ∧ v ≠ z := fun v hv => by
    simp only [hE, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, not_or] at hv
    exact ⟨hv.1, hv.2.1⟩
  obtain ⟨N, y, h1, h2, h3⟩ := exists_sections_of R Sk E (mem_insert_self _ _)
    (fun v hv => (mSk v hv).2.2.2)
    (fun v hv => mem_erase.2 ⟨(mE v hv).2, mem_insert_of_mem (mem_union_right _
      (mem_filter.2 ⟨mem_univ v, by rw [(mE v hv).1]; decide⟩))⟩)
    (fun v hv => mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_filter.2
      ⟨mem_univ _, v, (R.step v (mE v hv).2).symm, (mE v hv).1⟩)))) hℓ
  refine ⟨N, y, h1.trans ?_, fun i hi k hk => ?_, h3⟩
  · have c1 : E.card ≤ leafCount G := card_le_card sdiff_subset
    have c2 : (Sk.erase z \ E).card ≤ X.card + 3 * (leafParents G).card := by
      have hsub : Sk.erase z \ E ⊆ X ∪ (leafParents G ∪
          univ.filter fun v => 3 ≤ G.degree v ∧ v ∉ leafParents G) := fun v hv => by
        have := degree_pos ht hn v
        simp only [hSk, hE, mem_sdiff, mem_erase, mem_insert, mem_union, skel, mem_filter, mem_univ,
          true_and, not_and, not_not] at hv ⊢
        by_cases hX : v ∈ X
        · exact Or.inl hX
        by_cases hP : v ∈ leafParents G
        · exact Or.inr (Or.inl hP)
        refine Or.inr (Or.inr ⟨?_, hP⟩)
        obtain ⟨⟨hz, h4⟩, h5⟩ := hv
        by_contra h
        have h6 : G.degree v ≠ 2 := by tauto
        have := h5 (by omega)
        tauto
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have := (card_union_le (leafParents G)
        (univ.filter fun v => 3 ≤ G.degree v ∧ v ∉ leafParents G)).trans
          (Nat.add_le_add_left (card_branch_le ht hn) _)
      omega
    have := Nat.mul_le_mul_left ℓ c2
    omega
  · obtain ⟨a, b, c, d⟩ := mSk _ (h2 i hi k hk)
    exact ⟨b, c, a, d⟩

end LargeTrees.ManyLeaves
