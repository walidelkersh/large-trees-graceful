import LargeTrees.ManyLeaves.Sections
import LargeTrees.Place.Medium.Start

/-!
# The parts of a given tree

`kind_split`: kinds of the leaf parents; `par_site`: one core site that fixes the parity; `bare_blocks`: blocks on bare paths; `med_parts`: all parts for `med_tree`, with counts.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function RandomTree RandomTree.Prune LargeTrees.Rows LargeTrees.ManyLeaves
open scoped Classical

section Weights
variable {V : Type}

theorem sub_sum (w : V → ℕ) (P : ℕ) (S : Finset V) (hw : ∀ a ∈ S, w a ≤ P) {Q : ℕ} (hQ : Q ≤ ∑ a ∈ S, w a) : ∃ S' ⊆ S, Q ≤ ∑ a ∈ S', w a ∧ ∑ a ∈ S', w a ≤ Q + P := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, hQ, by simp⟩
  | insert a S ha ih =>
    by_cases h : Q ≤ ∑ a ∈ S, w a
    · obtain ⟨S', h1, h2⟩ := ih (fun b hb => hw b (mem_insert_of_mem hb)) h
      exact ⟨S', h1.trans (subset_insert _ _), h2⟩
    · refine ⟨_, Subset.rfl, hQ, ?_⟩
      have h1 := hw a (mem_insert_self _ _)
      rw [sum_insert ha]; omega

theorem halve (w : V → ℕ) (P : ℕ) (S : Finset V) (hw : ∀ a ∈ S, w a ≤ P) : ∃ S' ⊆ S, ∑ a ∈ S, w a ≤ 2 * ∑ a ∈ S', w a + (1 + 2*P) ∧ ∑ a ∈ S, w a ≤ 2 * ∑ a ∈ S \ S', w a + (1 + 2*P) := by
  obtain ⟨S', h1, h2, h3⟩ := sub_sum w P S hw (Q:=(∑ a ∈ S, w a + 1)/2) (by omega)
  have h4 := sum_sdiff (f:=w) h1
  exact ⟨S', h1, by omega, by omega⟩

theorem un_le (w : V → ℕ) (S T : Finset V) : ∑ a ∈ S ∪ T, w a ≤ ∑ a ∈ S, w a + ∑ a ∈ T, w a := by
  have := sum_union_inter (s₁:=S) (s₂:=T) (f:=w); omega

variable [Fintype V]

theorem kind_split (pl : V → ℕ) {Dm Pm : ℕ} (hD : ∀ y, pl y ≤ Dm) (A : Finset V) (hP : ∀ y ∈ A, pl y ≤ Pm) : ∃ sd : V → ℕ, (∀ y, sd y = 3 ∨ sd y = 4) ∧
    ∀ (X₀ Z : Finset V) (w x : V) {S Q R : ℕ}, Z.card ≤ 1 → ∑ y ∈ A ∩ X₀, pl y ≤ S → S + Dm + Q + Pm + R ≤ ∑ y ∈ A, pl y → ∃ kd : V → ℕ,
      (∀ y ∈ X₀, y ∈ A → kd y = 5) ∧ (∀ y ∈ X₀, kd y ≠ 1 ∧ kd y ≠ 2) ∧ (∀ y ∈ X₀, kd y = 3 ∨ kd y = 4 → y ∉ A ∧ y ≠ w ∧ y ≠ x ∧ kd y = sd y) ∧ (∀ y ∉ X₀, y ∈ Z → kd y = 0) ∧
      (∀ y, kd y = 1 ∨ kd y = 2 → y ∈ A) ∧ Q ≤ ∑ y ∈ univ.filter (fun y => kd y = 1), pl y ∧ ∑ y ∈ univ.filter (fun y => kd y = 1), pl y ≤ Q + Pm ∧
      R ≤ ∑ y ∈ univ.filter (fun y => kd y = 2), pl y ∧ ∑ y ∈ univ.filter (fun y => kd y = 2), pl y ≤ R + Pm ∧ ∀ k, k = 3 ∨ k = 4 → ∑ y, pl y ≤ 2 * ∑ y ∈ univ.filter (fun y => kd y = k), pl y + (Q + Pm) + (R + Pm) + S + 11 * Dm + 2 := by
  obtain ⟨H, hH, g3, g4⟩ := halve pl Dm (univ \ A) fun y _ => hD y
  refine ⟨fun y => if y ∈ H then 3 else 4, fun y => by dsimp only; split <;> simp, fun X₀ Z w x S Q R hZ hS hA => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (A \ X₀) \ Z := ⟨_, rfl⟩
  have ma {y} : y ∈ a ↔ y ∈ A ∧ y ∉ X₀ ∧ y ∉ Z := by rw [ha, mem_sdiff, mem_sdiff, and_assoc]
  have sZ : ∑ y ∈ Z, pl y ≤ Dm := (sum_le_card_nsmul _ _ _ fun y _ => hD y).trans (by rw [smul_eq_mul]; exact (Nat.mul_le_mul_right _ hZ).trans (by omega))
  have sA : ∑ y ∈ A, pl y ≤ ∑ y ∈ A ∩ X₀, pl y + ∑ y ∈ Z, pl y + ∑ y ∈ a, pl y := by
    refine (sum_le_sum_of_subset (t:=(A ∩ X₀ ∪ Z) ∪ a) fun y hy => ?_).trans ((un_le _ _ _).trans (Nat.add_le_add_right (un_le _ _ _) _))
    by_cases h1 : y ∈ X₀
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hy, h1⟩))
    by_cases h2 : y ∈ Z
    · exact mem_union_left _ (mem_union_right _ h2)
    · exact mem_union_right _ (ma.2 ⟨hy, h1, h2⟩)
  obtain ⟨S₁, i1, a1, b1⟩ := sub_sum pl Pm a (fun y hy => hP y (ma.1 hy).1) (Q:=Q) (by omega)
  have e1 := sum_sdiff (f:=pl) i1
  obtain ⟨S₂, i2, a2, b2⟩ := sub_sum pl Pm (a \ S₁) (fun y hy => hP y (ma.1 (mem_sdiff.1 hy).1).1) (Q:=R) (by omega)
  have e2 := sum_sdiff (f:=pl) i2
  obtain ⟨S₃, i3, c3, c4⟩ := halve pl Dm ((a \ S₁) \ S₂) fun y _ => hD y
  have m1 {y} (h : y ∈ S₁) := ma.1 (i1 h)
  have m2 {y} (h : y ∈ S₂) : (y ∈ A ∧ y ∉ X₀ ∧ y ∉ Z) ∧ y ∉ S₁ := ⟨ma.1 (mem_sdiff.1 (i2 h)).1, (mem_sdiff.1 (i2 h)).2⟩
  have m3 {y} (h : y ∈ (a \ S₁) \ S₂) : (y ∈ A ∧ y ∉ X₀ ∧ y ∉ Z) ∧ y ∉ S₁ ∧ y ∉ S₂ := ⟨ma.1 (mem_sdiff.1 (mem_sdiff.1 h).1).1, (mem_sdiff.1 (mem_sdiff.1 h).1).2, (mem_sdiff.1 h).2⟩
  have mH {y} (h : y ∈ univ \ A) : y ∉ A := (mem_sdiff.1 h).2
  obtain ⟨kd, hk⟩ : ∃ kd : V → ℕ, ∀ y, kd y = if y ∈ X₀ then (if y ∈ A then 5 else if y = w ∨ y = x then 0 else if y ∈ H then 3 else 4) else if y ∈ Z then 0 else if y ∈ S₁ then 1 else if y ∈ S₂ then 2 else
    if y ∈ A then (if y ∈ S₃ then 3 else 4) else if y ∈ H then 3 else 4 := ⟨_, fun _ => rfl⟩
  have k1 : univ.filter (fun y => kd y = 1) = S₁ := by
    ext y
    rw [mem_filter, and_iff_right (mem_univ _), hk]
    constructor
    · intro h; split_ifs at h <;> first | assumption | omega
    · intro h; rw [if_neg (m1 h).2.1, if_neg (m1 h).2.2, if_pos h]
  have k2 : univ.filter (fun y => kd y = 2) = S₂ := by
    ext y
    rw [mem_filter, and_iff_right (mem_univ _), hk]
    constructor
    · intro h; split_ifs at h <;> first | assumption | omega
    · intro h; rw [if_neg (m2 h).1.2.1, if_neg (m2 h).1.2.2, if_neg (m2 h).2, if_pos h]
  have sW : ∑ y ∈ ({w, x} : Finset V) ∪ Z, pl y ≤ 3 * Dm := by
    refine (un_le _ _ _).trans ?_
    have h1 : ∑ y ∈ ({w, x} : Finset V), pl y ≤ 2 * Dm := (sum_le_card_nsmul _ _ _ fun y _ => hD y).trans (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ card_le_two)
    omega
  have out {y k} {U U' : Finset V} (hU : U ⊆ (a \ S₁) \ S₂) (hU' : U' ⊆ univ \ A) (h1 : ∀ y ∈ U, (if y ∈ S₃ then 3 else 4) = k) (h2 : ∀ y ∈ U', (if y ∈ H then 3 else 4) = k) (hy : y ∈ U ∪ U') :
      y ∈ univ.filter (fun y => kd y = k) ∪ (({w, x} : Finset V) ∪ Z) := by
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨⟨q1, q2, q3⟩, q4, q5⟩ := m3 (hU hy)
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [hk, if_neg q2, if_neg q3, if_neg q4, if_neg q5, if_pos q1]; exact h1 y hy
    · have q1 := mH (hU' hy)
      by_cases q2 : y = w ∨ y = x
      · exact mem_union_right _ (mem_union_left _ (by rw [mem_insert, mem_singleton]; exact q2))
      by_cases q3 : y ∈ Z
      · exact mem_union_right _ (mem_union_right _ q3)
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [hk, if_neg q3, if_neg fun h => q1 (m1 h).1, if_neg fun h => q1 (m2 h).1.1, if_neg q1, if_neg q1, if_neg q2, ite_self]; exact h2 y hy
  have tot {k} {U U' : Finset V} (hU : U ⊆ (a \ S₁) \ S₂) (hU' : U' ⊆ univ \ A) (h1 : ∀ y ∈ U, (if y ∈ S₃ then 3 else 4) = k) (h2 : ∀ y ∈ U', (if y ∈ H then 3 else 4) = k) :
      ∑ y ∈ U, pl y + ∑ y ∈ U', pl y ≤ ∑ y ∈ univ.filter (fun y => kd y = k), pl y + 3 * Dm := by
    rw [← sum_union (disjoint_left.2 fun y hy hy' => mH (hU' hy') (m3 (hU hy)).1.1)]
    exact (sum_le_sum_of_subset fun y hy => out hU hU' h1 h2 hy).trans ((un_le _ _ _).trans (Nat.add_le_add_left sW _))
  have t3 := tot i3 hH (fun y hy => if_pos hy) (fun y hy => if_pos hy)
  have t4 := tot (sdiff_subset (t:=S₃)) (sdiff_subset (t:=H)) (fun y hy => if_neg (mem_sdiff.1 hy).2) (fun y hy => if_neg (mem_sdiff.1 hy).2)
  have all := sum_sdiff (f:=pl) (subset_univ A)
  refine ⟨kd, fun y h1 h2 => by rw [hk, if_pos h1, if_pos h2], fun y h1 => ?_, fun y h1 h2 => ?_, fun y h1 h2 => by rw [hk, if_neg h1, if_pos h2], fun y h1 => ?_, by rwa [k1], by rwa [k1], by rwa [k2], by rwa [k2], fun k hk' => ?_⟩
  · rw [hk, if_pos h1]; split_ifs <;> omega
  · rw [hk, if_pos h1] at h2 ⊢
    by_cases h3 : y ∈ A
    · rw [if_pos h3] at h2; omega
    · rw [if_neg h3] at h2 ⊢
      by_cases h4 : y = w ∨ y = x
      · rw [if_pos h4] at h2; omega
      · rw [if_neg h4]
        exact ⟨h3, fun h => h4 (.inl h), fun h => h4 (.inr h), rfl⟩
  · rcases h1 with h1 | h1
    · have h2 : y ∈ univ.filter fun y => kd y = 1 := mem_filter.2 ⟨mem_univ _, h1⟩
      rw [k1] at h2; exact (m1 h2).1
    · have h2 : y ∈ univ.filter fun y => kd y = 2 := mem_filter.2 ⟨mem_univ _, h1⟩
      rw [k2] at h2; exact (m2 h2).1.1
  · rcases hk' with rfl | rfl <;> omega
end Weights

variable {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {f₀ : Fin (m+1) → Fin (m+1)} {vt : Fin T → Fin (m+1)}

theorem lvs_card (kd : Fin (m+1) → ℕ) (k : ℕ) : (lvs G kd k).card = ∑ y ∈ univ.filter (fun y => kd y = k), (lat G y).card := by
  rw [card_eq_sum_card_fiberwise (f:=lp G) (t:=univ.filter fun y => kd y = k) fun l hl => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_lvs.1 hl).2⟩)]
  refine sum_congr rfl fun y hy => congrArg card ?_
  ext l
  rw [mem_filter, mem_lvs, mem_lat]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ (mem_filter.1 hy).2⟩, h2⟩

theorem lat_sum : ∑ y, (lat G y).card = leafCount G := by
  unfold leafCount
  rw [card_eq_sum_card_fiberwise (f:=lp G) (t:=univ) fun l _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun y _ => congrArg card ?_
  ext l
  rw [mem_filter, mem_filter, mem_lat]
  exact ⟨fun h => ⟨⟨mem_univ _, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- One core site can fix the parity of the labels of even vertices. -/
theorem par_site (vti : Injective vt) (vts : ∀ y, (y ∈ C ∧ y ∉ X₀) ↔ ∃ j, vt j = y)
    (h0 : (∀ y, Even (G.degree y) → y ∈ X₀) → (∑ y ∈ univ.filter (fun y => Even (G.degree y)), (f₀ y).val) % 2 = 0) :
    ∃ (Z : Finset (Fin (m+1))) (θ : Fin T → (Fin T → Fin (m+1)) → ℕ), Z.card ≤ 1 ∧ (∀ j g, θ j g < 2) ∧ (∀ j g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → θ j g = θ j g') ∧
      ∀ g : Fin T → Fin (m+1), (∀ j, vt j ∈ Z → (g j).val % 2 = θ j g) → (∃ y, y ∉ C ∧ Even (G.degree y)) ∨
        ((∀ y, Even (G.degree y) → y ∈ C) ∧ (∑ y ∈ univ.filter (fun y => Even (G.degree y)), (clab vt f₀ g y).val) % 2 = 0) := by
  have off {g : Fin T → Fin (m+1)} {y} (h : y ∈ X₀) : clab vt f₀ g y = f₀ y := clab_off fun j hj => ((vts y).2 ⟨j, hj⟩).2 h
  by_cases h1 : ∃ y, y ∉ C ∧ Even (G.degree y)
  · exact ⟨∅, fun _ _ => 0, by simp, fun _ _ => by norm_num, fun _ _ _ _ => rfl, fun _ _ => .inl h1⟩
  have h1' : ∀ y, Even (G.degree y) → y ∈ C := fun y hy => Classical.byContradiction fun h => h1 ⟨y, h, hy⟩
  by_cases h2 : ∀ y, Even (G.degree y) → y ∈ X₀
  · refine ⟨∅, fun _ _ => 0, by simp, fun _ _ => by norm_num, fun _ _ _ _ => rfl, fun g _ => .inr ⟨h1', ?_⟩⟩
    rw [sum_congr rfl fun y hy => by rw [off (h2 y (mem_filter.1 hy).2)]]
    exact h0 h2
  push_neg at h2
  obtain ⟨y₀, hy₀, hy₀'⟩ := h2
  obtain ⟨j', hj'⟩ := (vts y₀).1 ⟨h1' y₀ hy₀, hy₀'⟩
  let F := univ.filter fun j => Even (G.degree (vt j))
  have hF : F.Nonempty := ⟨j', mem_filter.2 ⟨mem_univ _, by rw [hj']; exact hy₀⟩⟩
  obtain ⟨j₀, hj₀, hmax⟩ : ∃ j₀, Even (G.degree (vt j₀)) ∧ ∀ j, Even (G.degree (vt j)) → j ≤ j₀ :=
    ⟨F.max' hF, (mem_filter.1 (F.max'_mem hF)).2, fun j hj => F.le_max' _ (mem_filter.2 ⟨mem_univ _, hj⟩)⟩
  refine ⟨{vt j₀}, fun j g => if j = j₀ then (∑ y ∈ (univ.filter fun y => Even (G.degree y)).erase (vt j₀), (clab vt f₀ g y).val) % 2 else 0, by simp, fun j g => by dsimp only; split <;> omega, fun j g g' h => ?_, fun g hg => .inr ⟨h1', ?_⟩⟩
  · dsimp only
    split
    · next hj =>
      subst hj
      refine congrArg (· % 2) (sum_congr rfl fun y hy => ?_)
      obtain ⟨h3, h4⟩ := mem_erase.1 hy
      have h5 := (mem_filter.1 h4).2
      by_cases h6 : y ∈ X₀
      · rw [off h6, off h6]
      · obtain ⟨i, hi⟩ := (vts y).1 ⟨h1' y h5, h6⟩
        have h7 := hmax i (by rw [hi]; exact h5)
        have h8 : i.val < j.val := lt_of_le_of_ne h7 fun h => h3 (by rw [← hi, Fin.ext h])
        rw [← hi, clab_at vti, clab_at vti, h i h8]
    · rfl
  · have h3 := hg j₀ (mem_singleton_self _)
    dsimp only at h3
    rw [if_pos rfl] at h3
    rw [← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ (vt j₀), hj₀⟩), clab_at vti]
    omega

theorem bare_blocks (ht : G.IsTree) (hm : 1 ≤ m) (hC : ∀ y, y ∈ C ↔ y ∈ X₀ ∨ y ∈ leafParents G ∨ 3 ≤ G.degree y) (L N₀ : ℕ) : ∃ (N : ℕ) (bv : Fin N → ℕ → Fin (m+1)), Blks G C L bv ∧ (N = 0 ∨ N₀ ≤ N) ∧
    m ≤ leafCount G + (L+2) * (N + N₀ + X₀.card + 3 * (leafParents G).card) ∧ L * N + leafCount G ≤ m + 1 ∧
    ((∃ y, y ∉ C ∧ Even (G.degree y)) → ∃ y, y ∉ C ∧ Even (G.degree y) ∧ ∀ β i, i < L → y ≠ bv β i) := by
  obtain ⟨R⟩ := Prune.rooted ht (0 : Fin (m+1))
  obtain ⟨N, y, h1, h2, h3, h4, h5⟩ := exists_bare_sections ht (by omega) R X₀ (ℓ:=L+2) (by omega)
  have hlc : leafCount G ≤ m + 1 := (card_le_univ _).trans (by rw [Fintype.card_fin])
  by_cases hN : N₀ ≤ N ∧ N ≠ 0
  · have out (β : Fin N) (k) (hk : k < L+2) : y β k ∉ C ∧ G.degree (y β k) = 2 := by
      obtain ⟨q1, q2, _, q4⟩ := h2 β β.2 k hk
      refine ⟨fun h => ?_, q4⟩
      rcases (hC _).1 h with h | h | h
      · exact q1 h
      · exact q2 h
      · omega
    have par (β : Fin N) (k) (hk : k + 1 < L+2) : G.Adj (y β (k+1)) (y β k) := by
      have q := R.step (y β (k+1)) (h2 β β.2 (k+1) hk).2.2.1
      rwa [h4 β β.2 k hk] at q
    refine ⟨N, fun β k => y β (k+1), ⟨fun β β' i i' hi hi' h => ?_, fun β i hi => (out β _ (by omega)).1, fun β i hi => (out β _ (by omega)).2, fun β i hi => (par β (i+1) (by omega)).symm, fun β i hi z hz => ?_⟩, .inr hN.1, ?_, ?_, fun _ => ?_⟩
    · obtain ⟨q1, q2⟩ := h3 β β.2 _ (by omega) β' β'.2 _ (by omega) h
      exact ⟨Fin.ext q1, by omega⟩
    · have q : z = y β i ∨ z = y β (i+2) := by
        rcases R.all hz with q | q
        · exact .inl (by rw [← q]; exact h4 β β.2 i (by omega))
        · by_cases q' : z = 0
          · exact absurd (by rw [← q, q', R.top]) (h2 β β.2 (i+1) (by omega)).2.2.1
          · exact .inr (h5 β β.2 (i+1) (by omega) z q' q)
      rcases q with rfl | rfl
      · refine ⟨(out β _ (by omega)).1, fun β' i' hi' h => ?_⟩
        obtain ⟨q1, q2⟩ := h3 β β.2 _ (by omega) β' β'.2 _ (by omega) h
        exact ⟨Fin.ext q1.symm, .inr q2⟩
      · refine ⟨(out β _ (by omega)).1, fun β' i' hi' h => ?_⟩
        obtain ⟨q1, q2⟩ := h3 β β.2 _ (by omega) β' β'.2 _ (by omega) h
        exact ⟨Fin.ext q1.symm, .inl (by omega)⟩
    · have : (L+2) * (N + N₀ + X₀.card + 3 * (leafParents G).card) = (L+2) * N + (L+2) * N₀ + (L+2) * (X₀.card + 3 * (leafParents G).card) := by ring
      omega
    · have q : ((univ : Finset (Fin N × Fin L)).image fun p => y p.1 (p.2.val+1)).card = L * N := by
        rw [card_image_of_injOn, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
        intro p _ p' _ h
        have q1 := p.2.2
        have q2 := p'.2.2
        obtain ⟨q3, q4⟩ := h3 p.1 p.1.2 _ (by omega) p'.1 p'.1.2 _ (by omega) h
        exact Prod.ext (Fin.ext q3) (Fin.ext (by omega))
      rw [← q]
      unfold leafCount
      rw [← card_union_of_disjoint]
      · exact (card_le_univ _).trans (by rw [Fintype.card_fin])
      · refine disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨p, _, rfl⟩ := mem_image.1 hv
        have q1 := (out p.1 (p.2.val+1) (by have := p.2.2; omega)).2
        have q2 := (mem_filter.1 hv').2
        omega
    · refine ⟨y (⟨0, by omega⟩ : Fin N) 0, (out _ 0 (by omega)).1, by rw [(out ⟨0, by omega⟩ 0 (by omega)).2]; exact even_two, fun β i hi h => ?_⟩
      have := (h3 _ (Fin.is_lt _) 0 (by omega) β β.2 _ (by omega) h).2
      omega
  · refine ⟨0, fun β => β.elim0, ⟨fun β => β.elim0, fun β => β.elim0, fun β => β.elim0, fun β => β.elim0, fun β => β.elim0⟩, .inl rfl, ?_, by omega, fun ⟨y, h, h'⟩ => ⟨y, h, h', fun β => β.elim0⟩⟩
    have hN' : N ≤ N₀ := by omega
    have := Nat.mul_le_mul_left (L+2) hN'
    have : (L+2) * (0 + N₀ + X₀.card + 3 * (leafParents G).card) = (L+2) * N₀ + (L+2) * (X₀.card + 3 * (leafParents G).card) := by ring
    omega

theorem lat_adj {l y : Fin (m+1)} (h : l ∈ lat G y) : G.Adj y l ∧ G.degree l = 1 := by
  obtain ⟨h1, h2⟩ := mem_lat.1 h
  have := (lp_spec h1).1
  rw [h2] at this
  exact ⟨this.symm, h1⟩

theorem ord_mem {Bs : ℕ → Finset (Fin (m+1))} (hO : COrd G X₀ C vt Bs) : ∀ y, (y ∈ C ∧ y ∉ X₀) ↔ ∃ j, vt j = y := fun y => by
  rw [← hO.bT, hO.mem _ le_rfl]
  constructor
  · rintro ⟨h1 | ⟨j, _, h1⟩, h2⟩
    · exact absurd h1 h2
    · exact ⟨j, h1⟩
  · rintro ⟨j, rfl⟩
    exact ⟨.inr ⟨j, j.2, rfl⟩, hO.out j⟩

/-- All parts for `med_tree`, with counts. -/
theorem med_parts (ht : G.IsTree) (h2m : 2 ≤ m) {A : Finset (Fin (m+1))} {u w x v : Fin (m+1)} (hP : Pth G A u w x v)
    (hAp : ∀ a ∈ A, ∀ b ∈ A, (Even (G.degree a) ↔ Even (G.degree b))) {Pm Dm E s i S Q R : ℕ} (hs : 1 ≤ s) (hπ : ∀ v ∈ A, 65536 * s ≤ (lat G v).card ∧ (lat G v).card ≤ Pm) (hD : ∀ v, (lat G v).card ≤ Dm)
    (hi : i ≤ E) (hm : 4 * (65536 * 2^E) ≤ m) (hg : 10 * (gmx s (2*E) + 1) + 1 ≤ 64 * 2^i) (hS : S = 2 * (3*Pm + (65536 * 2^E + 2*E * Pm))) (hA : S + Dm + Q + Pm + R < ∑ v ∈ A, (lat G v).card) (L N₀ : ℕ) :
    ∃ (X₀ C : Finset (Fin (m+1))) (kd : Fin (m+1) → ℕ) (f₀ : Fin (m+1) → Fin (m+1)) (T : ℕ) (vt : Fin T → Fin (m+1)) (Bs : ℕ → Finset (Fin (m+1))) (e₀ : ℕ) (B₀ : ℕ → Finset (Fin (m+1)))
      (N : ℕ) (bv : Fin N → ℕ → Fin (m+1)) (θ : Fin T → (Fin T → Fin (m+1)) → ℕ),
      Skel G X₀ C ∧ COrd G X₀ C vt Bs ∧ Valid G X₀ f₀ ∧ Strt₀ G X₀ f₀ E e₀ u w x v B₀ ∧ Blks G C L bv ∧ (∀ j g, θ j g < 2) ∧
      (∀ j g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → θ j g = θ j g') ∧
      (∀ g : Fin T → Fin (m+1), (∀ j, kd (vt j) = 0 → (g j).val % 2 = θ j g) → (∃ y, y ∉ C ∧ Even (G.degree y) ∧ ∀ β i, i < L → y ≠ bv β i) ∨
        ((∀ y, Even (G.degree y) → y ∈ C) ∧ (∑ y ∈ univ.filter (fun y => Even (G.degree y)), (clab vt f₀ g y).val) % 2 = 0)) ∧
      (∀ y ∈ X₀, kd y ≠ 1 ∧ kd y ≠ 2) ∧ kd u = 5 ∧ kd v = 5 ∧ (∀ i < 2*E, ∀ s ∈ B₀ i, kd s = 5) ∧ (∀ y ∈ X₀, kd y = 3 ∨ kd y = 4 → f₀ y ∈ Wk m i E (kd y) 0) ∧
      (∀ j, kd (vt j) = 1 ∨ kd (vt j) = 2 → (lat G (vt j)).card ≤ Pm) ∧ C.card ≤ 2 * gmx s (2*E) + 3 * (leafParents G).card ∧
      Q ≤ (lvs G kd 1).card ∧ (lvs G kd 1).card ≤ Q + Pm ∧ R ≤ (lvs G kd 2).card ∧ (lvs G kd 2).card ≤ R + Pm ∧ (N = 0 ∨ N₀ ≤ N) ∧ L * N + leafCount G ≤ m + 1 ∧
      m ≤ leafCount G + (L+2) * (N + N₀ + 2 * gmx s (2*E) + 3 * (leafParents G).card) ∧
      ∀ k, k = 3 ∨ k = 4 → leafCount G ≤ 2 * (lvs G kd k).card + (Q + Pm) + (R + Pm) + S + 11 * Dm + 2 := by
  obtain ⟨sd, hsd, split⟩ := kind_split (fun y => (lat G y).card) hD A fun y hy => (hπ y hy).2
  have par2 {p l} (h : G.Adj p l) (hl : G.degree l = 1) : 2 ≤ G.degree p := by
    refine Classical.byContradiction fun h1 => ?_
    have h0 : 0 < G.degree p := (G.degree_pos_iff_exists_adj p).2 ⟨l, h⟩
    have h2 : G.degree p = 1 := by omega
    have e1 := (lp_spec h2).2
    have e2 := (lp_spec hl).2
    have clos {a b} (w : G.Walk a b) : a = p ∨ a = l → b = p ∨ b = l := by
      induction w with
      | nil => exact id
      | cons h3 _ ih =>
        intro h4
        refine ih ?_
        rcases h4 with rfl | rfl
        · exact .inr ((e1 _ h3).trans (e1 _ h).symm)
        · exact .inl ((e2 _ h3).trans (e2 _ h.symm).symm)
    have h5 : (univ : Finset (Fin (m+1))) ⊆ {p, l} := fun b _ => by
      obtain ⟨w⟩ := ht.isConnected.preconnected p b
      rw [mem_insert, mem_singleton]; exact clos w (.inl rfl)
    have h6 := (card_le_card h5).trans card_le_two
    rw [card_univ, Fintype.card_fin] at h6; omega
  have hAd : ∀ v ∈ A, 2 ≤ G.degree v := fun v hv => by
    have h1 := (hπ v hv).1
    obtain ⟨l, hl⟩ := card_pos.1 (show 0 < (lat G v).card by omega)
    exact par2 (lat_adj hl).1 (lat_adj hl).2
  obtain ⟨X₀, f₀, e₀, B₀, hX, hf, c1, c2, hst, hu, hv, hBA, hX2, hX34, hX0⟩ := start_parts ht hP hAp hs hπ hAd hi hm hg (by omega) sd
  let C : Finset (Fin (m+1)) := univ.filter fun y => y ∈ X₀ ∨ y ∈ leafParents G ∨ 3 ≤ G.degree y
  have hC : ∀ y, y ∈ C ↔ y ∈ X₀ ∨ y ∈ leafParents G ∨ 3 ≤ G.degree y := fun y => by rw [mem_filter]; exact and_iff_right (mem_univ _)
  have hXC : X₀ ⊆ C := fun y hy => (hC y).2 (.inl hy)
  have mP {l} (h : G.degree l = 1) : lp G l ∈ leafParents G := mem_filter.2 ⟨mem_univ _, l, (lp_spec h).1.symm, h⟩
  have hk : Skel G X₀ C := {
    tree := ht, sub := hXC
    leaf := fun l hl => ⟨fun h => by
      rcases (hC l).1 h with h | h | h
      · have := hX2 l h; omega
      · obtain ⟨_, z, h3, h4⟩ := mem_filter.1 h
        have := par2 h3 h4; omega
      · omega, (hC _).2 (.inr (.inl (mP hl)))⟩
    low := fun v hv => by
      refine Classical.byContradiction fun h => hv ((hC v).2 (.inr (.inr (by omega)))) }
  obtain ⟨vt, Bs, hO⟩ := exists_ord ht hX hXC
  obtain ⟨Z, θ, z1, hθ, hθl, hpar⟩ := par_site hO.inj (ord_mem hO) hX0
  obtain ⟨kd, d1, d2, d3, d4, d5, d6, d7, d8, d8', d9⟩ := split X₀ Z w x (S:=S) (Q:=Q) (R:=R) z1 (by convert c2.trans hS.ge) hA.le
  obtain ⟨N, bv, hb, n1, n2, n3, n4⟩ := bare_blocks ht (by omega) hC L N₀
  have hCc : C.card ≤ X₀.card + 3 * (leafParents G).card := by
    have h1 := card_branch_le ht (by omega)
    have h2 : C ⊆ (X₀ ∪ leafParents G) ∪ univ.filter fun v => 3 ≤ G.degree v ∧ v ∉ leafParents G := fun y hy => by
      by_cases h : y ∈ leafParents G
      · exact mem_union_left _ (mem_union_right _ h)
      rcases (hC y).1 hy with h3 | h3 | h3
      · exact mem_union_left _ (mem_union_left _ h3)
      · exact absurd h3 h
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h3, h⟩)
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  refine ⟨X₀, C, kd, f₀, _, vt, Bs, e₀, B₀, N, bv, θ, hk, hO, hf, hst, hb, hθ, hθl, fun g hg => ?_, d2, d1 u hst.mu hu, d1 v hst.mv hv, fun h hh y hy => d1 y (hst.hBC h hh hy) (hBA h hh hy), fun y hy h => ?_,
    fun j hj => (hπ _ (d5 _ hj)).2, hCc.trans (Nat.add_le_add_right c1 _), by rwa [lvs_card], by rwa [lvs_card], by rwa [lvs_card], by rwa [lvs_card], n1, n3, n2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _), fun k hk => ?_⟩
  · refine (hpar g fun j hj => hg j (d4 _ (hO.out j) hj)).imp n4 id
  · obtain ⟨h1, h2, h3, h4⟩ := d3 y hy h
    rw [h4]; exact hX34 y hy h1 h2 h3 (hsd y)
  · rw [lvs_card, ← lat_sum]; exact d9 k hk

end LargeTrees.Place
