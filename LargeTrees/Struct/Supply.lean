import LargeTrees.Struct.Pieces
import LargeTrees.Struct.Private
import LargeTrees.Struct.Window

/-!
# Supplies in a sequence of trees

`Tame`: trees `G j` on `M j + 1` vertices with uniformly integrable degrees outside the small sets `HD j`, along an
ultrafilter. `Tame.copies`: linearly many copies of one unbalanced tree. `Tame.rails`: linearly many bounded paths with many
branch vertices. `Tame.contacts`: linearly many contacts with private neighbours. Each lies in its own class of a cut.
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph RandomTree RandomTree.Prune Function Filter LargeTrees.Place LargeTrees.Start
open scoped Classical

variable {𝒰 : Ultrafilter ℕ} {M : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (M j+1))} {HD : ∀ j, Finset (Fin (M j+1))}

/-- Uniformly integrable degrees outside few vertices. -/
structure Tame (𝒰 : Ultrafilter ℕ) (M : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (M j+1))) (HD : ∀ j, Finset (Fin (M j+1))) : Prop where
  tree : ∀ j, (G j).IsTree
  pos : ∀ j, 0 < M j
  lim : ∀ K : ℕ, ∀ᶠ j in 𝒰, K ≤ M j
  few : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((HD j).card : ℝ) ≤ ε*M j
  ui : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ᶠ j in 𝒰,
    ((∑ v ∈ univ.filter (fun v => v ∉ HD j ∧ D < (G j).degree v), (G j).degree v : ℕ) : ℝ) ≤ ε*M j

namespace Tame
variable (h : Tame 𝒰 M G HD)
include h

theorem mpos (j : ℕ) : (0:ℝ) < M j := by exact_mod_cast h.pos j

theorem big (x : ℝ) : ∀ᶠ j in 𝒰, x ≤ M j := by
  obtain ⟨K, hK⟩ := exists_nat_ge x
  filter_upwards [h.lim K] with j hj
  exact hK.trans (by exact_mod_cast hj)

/-- Small sets have small degree sums. -/
theorem small {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in 𝒰, ∀ A : Finset (Fin (M j+1)), Disjoint A (HD j) →
    (A.card : ℝ) ≤ δ*M j → ((∑ v ∈ A, (G j).degree v : ℕ) : ℝ) ≤ ε*M j := by
  obtain ⟨D, hD⟩ := h.ui (ε/2) (by positivity)
  refine ⟨ε/(2*(D+1)), by positivity, ?_⟩
  filter_upwards [hD] with j hj A hA hc
  have h1 : ∑ v ∈ A, (G j).degree v ≤ A.card*D + ∑ v ∈ univ.filter (fun v => v ∉ HD j ∧ D < (G j).degree v), (G j).degree v := by
    have h2 : ∑ v ∈ A, (G j).degree v ≤ ∑ v ∈ A, (D + if D < (G j).degree v then (G j).degree v else 0) :=
      sum_le_sum fun v _ => by split <;> omega
    refine h2.trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter]
    refine Nat.add_le_add_left (sum_le_sum_of_subset fun v hv => ?_) _
    obtain ⟨h3, h4⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_univ _, disjoint_left.1 hA h3, h4⟩
  have h2 : ((∑ v ∈ A, (G j).degree v : ℕ) : ℝ) ≤ A.card*D + ((∑ v ∈ univ.filter (fun v => v ∉ HD j ∧ D < (G j).degree v), (G j).degree v : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : (A.card : ℝ)*D ≤ ε/2*M j := by
    have h4 : (0:ℝ) ≤ D := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right hc h4
    have h6 : ε/(2*(D+1))*M j*D ≤ ε/2*M j := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_nonneg hε.le (h.mpos j).le
      nlinarith only [this, h4]
    exact h5.trans h6
  linarith only [h2, h3, hj]

/-- Small sealed separators. -/
theorem sep {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ j in 𝒰, ∃ X rep, HD j ⊆ X ∧ X.Nonempty ∧ Sealed (G j) X ∧
    (X.card : ℝ) ≤ δ*M j ∧ Cut (G j) X L rep := by
  obtain ⟨d, hd⟩ : ∃ d, d = min δ (1/36) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact lt_min hδ (by norm_num)
  have d1 : d ≤ 1/36 := by rw [hd]; exact min_le_right _ _
  have d2 : d ≤ δ := by rw [hd]; exact min_le_left _ _
  obtain ⟨L, hL⟩ := exists_nat_gt (16/d)
  have hL0 : 0 < L := by
    have : (0:ℝ) < L := lt_trans (by positivity) hL
    exact_mod_cast this
  refine ⟨L, hL0, ?_⟩
  filter_upwards [h.few (d/8) (by positivity), h.big (16/d), h.big 18] with j h1 h2 h3
  have hM := h.mpos j
  obtain ⟨k, hk⟩ : ∃ k, k = (insert 0 (HD j)).card + ((M j+1)/L + 1) := ⟨_, rfl⟩
  have k1 : (insert 0 (HD j)).card*L + (M j+1) ≤ k*L := by
    rw [hk, Nat.add_mul]
    refine Nat.add_le_add_left ?_ _
    have h4 := Nat.div_add_mod (M j+1) L
    have h5 := Nat.mod_lt (M j+1) hL0
    rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
  have k2 : (2*k : ℝ) ≤ d*M j := by
    have h4 : (((M j+1)/L : ℕ) : ℝ) ≤ d*M j/8 := by
      refine Nat.cast_div_le.trans ?_
      have hLr : (0:ℝ) < L := by exact_mod_cast hL0
      rw [div_le_iff₀ hLr, Nat.cast_add, Nat.cast_one]
      rw [div_lt_iff₀ d0] at hL
      have h5 := mul_le_mul_of_nonneg_right hL.le hM.le
      nlinarith only [h5, h3]
    have h5 : ((insert 0 (HD j)).card : ℝ) ≤ (HD j).card + 1 := by exact_mod_cast card_insert_le _ _
    have h6 : 16 ≤ d*M j := by rwa [div_le_iff₀ d0, mul_comm] at h2
    rw [hk]; push_cast
    linarith only [h1, h4, h5, h6]
  have k3 : 9*(2*k+1) ≤ M j := by
    have h4 : (9*(2*k+1) : ℝ) ≤ M j := by
      have := mul_le_mul_of_nonneg_right d1 hM.le
      linarith only [this, k2, h3]
    exact_mod_cast h4
  obtain ⟨X, rep, g1, g2, g3, g4⟩ := exists_sealed_cut (h.tree j) hL0 (insert 0 (HD j)) k1 k3
  refine ⟨X, rep, (subset_insert _ _).trans g1, ⟨0, g1 (mem_insert_self _ _)⟩, g2, ?_, g4⟩
  have h4 : (X.card : ℝ) ≤ 2*k := by exact_mod_cast g3
  exact (h4.trans k2).trans (mul_le_mul_of_nonneg_right d2 hM.le)

/-- Few contacts of small sets when the sets `HD j` have few. -/
theorem kon (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((Kon (G j) (HD j)).card : ℝ) ≤ ε*M j) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in 𝒰, ∀ X : Finset (Fin (M j+1)), HD j ⊆ X → (X.card : ℝ) ≤ δ*M j →
      ((Kon (G j) X).card : ℝ) ≤ ε*M j ∧ ((∑ c ∈ Kon (G j) X, (G j).degree c : ℕ) : ℝ) ≤ ε*M j := by
  obtain ⟨δ₁, h1, h2⟩ := h.small hε
  have h3 : 0 < min δ₁ ε := lt_min h1 hε
  obtain ⟨δ₂, h4, h5⟩ := h.small (half_pos h3)
  refine ⟨δ₂, h4, ?_⟩
  filter_upwards [h2, h5, hK _ (half_pos h3)] with j g2 g5 gK X hX hc
  have hM := (h.mpos j).le
  have a1 := g5 (X \ HD j) sdiff_disjoint ((Nat.cast_le.2 (card_le_card sdiff_subset)).trans hc)
  have a2 : ((Kon (G j) X).card : ℝ) ≤ min δ₁ ε*M j := by
    have : ((Kon (G j) X).card : ℝ) ≤ (Kon (G j) (HD j)).card + ((∑ s ∈ X \ HD j, (G j).degree s : ℕ) : ℝ) := by
      exact_mod_cast kon_le hX
    linarith only [this, a1, gK]
  exact ⟨a2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hM),
    g2 _ (disjoint_left.2 fun v hv hv' => (mem_filter.1 hv).2.1 (hX hv'))
      (a2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hM))⟩

end Tame

theorem lp_deg {m : ℕ} {G : SimpleGraph (Fin (m+1))} (ht : G.IsTree) (hm : 2 ≤ m) {v : Fin (m+1)} (hv : v ∈ LP G) :
    2 ≤ G.degree v := by
  obtain ⟨_, l, h1, h2⟩ := mem_filter.1 hv
  by_contra h3
  have h4 {a} (ha : G.Adj v a) : a = l := Classical.byContradiction fun hne => h3 (two_le_degree ha h1 hne)
  obtain ⟨R⟩ := rooted ht v
  obtain ⟨w, hw⟩ : ((univ \ {v, l} : Finset (Fin (m+1)))).Nonempty := by
    rw [← card_pos]
    have h5 := le_card_sdiff ({v, l} : Finset (Fin (m+1))) univ
    have h6 := card_le_two (a:=v) (b:=l)
    rw [card_univ, Fintype.card_fin] at h5
    omega
  obtain ⟨w, hw, hmin⟩ := exists_min_image _ (rank G v) ⟨w, hw⟩
  have h5 := (mem_sdiff.1 hw).2
  simp only [mem_insert, mem_singleton, not_or] at h5
  have h6 := R.step w h5.1
  by_cases h7 : R.p w ∈ (univ \ {v, l} : Finset (Fin (m+1)))
  · exact absurd (hmin _ h7) (not_le.2 (R.decrease w h5.1))
  · simp only [mem_sdiff, mem_univ, true_and, not_not, mem_insert, mem_singleton] at h7
    rcases h7 with h7 | h7
    · rw [h7] at h6; exact h5.2 (h4 h6.symm)
    · rw [h7] at h6; exact h5.1 (leaf_only h1 h2 h6.symm)

theorem lp_far {m : ℕ} {G : SimpleGraph (Fin (m+1))} (ht : G.IsTree) (hm : 2 ≤ m) (X : Finset (Fin (m+1))) :
    (LP G).card ≤ (LP G ∩ Far G X).card + X.card + (Kon G X).card := by
  have h1 : LP G ⊆ LP G ∩ Far G X ∪ X ∪ Kon G X := fun v hv => by
    by_cases h1 : v ∈ X
    · exact mem_union_left _ (mem_union_right _ h1)
    by_cases h2 : ∃ s ∈ X, G.Adj v s
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h2, lp_deg ht hm hv⟩)
    · push_neg at h2
      exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hv, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩))
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

namespace Tame
variable (h : Tame 𝒰 M G HD) (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((Kon (G j) (HD j)).card : ℝ) ≤ ε*M j)
  {ε₀ : ℝ} (h0 : 0 < ε₀) (hLP : ∀ᶠ j in 𝒰, ε₀*M j ≤ (LP (G j)).card)
include h hK h0 hLP

/-- **Linearly many copies of one unbalanced tree.** -/
theorem copies : ∃ (L : ℕ) (c : Code L), c.Ok ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ j in 𝒰, ∃ X rep, ∃ Ks : Finset (Fin (M j+1)),
    ∃ e : Fin (M j+1) → Fin c.1 → Fin (M j+1), HD j ⊆ X ∧ Sealed (G j) X ∧ Cut (G j) X L rep ∧ c₁*M j ≤ (Ks.card : ℝ) ∧
    ∀ k ∈ Ks, Injective (e k) ∧ (∀ v, e k v ∈ Far (G j) X ∧ rep (e k v) = k) ∧
      ∀ v v', (G j).Adj (e k v) (e k v') ↔ (v, v') ∈ c.2.2 ∨ (v', v) ∈ c.2.2 := by
  obtain ⟨κ, hκ⟩ := exists_nat_gt (16/ε₀)
  have κ0 : (0:ℝ) < κ := lt_trans (by positivity) hκ
  have κ1 : 1 ≤ κ := by exact_mod_cast κ0
  obtain ⟨δ₁, a1, a2⟩ := h.kon hK (show 0 < min (ε₀/8) (ε₀/(512*κ)) by positivity)
  obtain ⟨L, L0, hL⟩ := h.sep (lt_min a1 (show 0 < ε₀/8 by positivity))
  have L0' : (0:ℝ) < L := by exact_mod_cast L0
  let N := Fintype.card (Code L)
  have key : ∀ᶠ j in 𝒰, ∃ c : Code L, c.Ok ∧ ∃ X rep, ∃ Ks : Finset (Fin (M j+1)),
    ∃ e : Fin (M j+1) → Fin c.1 → Fin (M j+1), HD j ⊆ X ∧ Sealed (G j) X ∧ Cut (G j) X L rep ∧ ε₀/(4*L*L*(N+1))*M j ≤ (Ks.card : ℝ) ∧
    ∀ k ∈ Ks, Injective (e k) ∧ (∀ v, e k v ∈ Far (G j) X ∧ rep (e k v) = k) ∧
      ∀ v v', (G j).Adj (e k v) (e k v') ↔ (v, v') ∈ c.2.2 ∨ (v', v) ∈ c.2.2 := by
    filter_upwards [a2, hL, hLP, h.lim 2] with j b2 ⟨X, rep, g1, ⟨z, hz⟩, g3, g4, g5⟩ b3 b4
    have hM := h.mpos j
    have b5 := b2 X g1 (g4.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le))
    have b6 := g4.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le)
    obtain ⟨R⟩ := rooted (h.tree j) z
    obtain ⟨col, hcol⟩ := Supply.Box.bipartition (h.tree j) z
    obtain ⟨Ks, c1, c2⟩ := exists_pieces R hz g5 hcol κ1
    have c3 : ((LP (G j)).card : ℝ) ≤ (LP (G j) ∩ Far (G j) X).card + X.card + (Kon (G j) X).card := by
      exact_mod_cast lp_far (h.tree j) b4 X
    have c4 := b5.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le)
    have c5 := b5.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le)
    have c6 : (((Far (G j) X).filter fun v => R.p v ∉ Far (G j) X).card : ℝ) ≤ ε₀/(512*κ)*M j :=
      le_trans (by exact_mod_cast far_tops R hz) c5
    have c7 : (κ:ℝ)*(LP (G j) ∩ Far (G j) X).card ≤ κ*L*(L*Ks.card) +
        64*κ*κ*((Far (G j) X).filter fun v => R.p v ∉ Far (G j) X).card + (M j+1) := by exact_mod_cast c1
    have c8 : 64*κ*κ*((Far (G j) X).filter fun v => R.p v ∉ Far (G j) X).card ≤ κ*(ε₀/8*M j) := by
      have := mul_le_mul_of_nonneg_left c6 (show (0:ℝ) ≤ 64*κ*κ by positivity)
      have e1 : 64*κ*κ*(ε₀/(512*κ)*M j) = κ*(ε₀/8*M j) := by field_simp; ring
      rwa [e1] at this
    have c9 : (M j:ℝ)+1 ≤ κ*(ε₀/8*M j) := by
      rw [div_lt_iff₀ h0] at hκ
      have h1 : (1:ℝ) ≤ M j := by exact_mod_cast h.pos j
      have := mul_le_mul_of_nonneg_right hκ.le hM.le
      linarith only [this, h1]
    have d1 : ε₀/4*M j ≤ L*(L*Ks.card) := by
      have : κ*(ε₀/4*M j) ≤ κ*(L*(L*Ks.card)) := by
        have e2 := mul_le_mul_of_nonneg_left (show ε₀/2*M j ≤ (LP (G j) ∩ Far (G j) X).card by linarith only [c3, c4, b3, b6, mul_pos h0 hM]) κ0.le
        linarith only [e2, c7, c8, c9]
      exact le_of_mul_le_mul_left this κ0
    have d2 : Ks.Nonempty := by
      rw [← card_pos]
      have : (0:ℝ) < L*(L*Ks.card) := lt_of_lt_of_le (by positivity) d1
      have h2 : (0:ℝ) < Ks.card := pos_of_mul_pos_right (pos_of_mul_pos_right this L0'.le) L0'.le
      exact_mod_cast h2
    obtain ⟨c, e1, Ks', e2, e3, e, e4⟩ := exists_copies (h.tree j) hcol d2 c2
    refine ⟨c, e1, X, rep, Ks', e, g1, g3, g5, ?_, e4⟩
    have e5 : (Ks.card : ℝ) ≤ N*Ks'.card := by exact_mod_cast e3
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e6 := mul_le_mul_of_nonneg_left e5 (show (0:ℝ) ≤ L*L by positivity)
    have e7 : (0:ℝ) ≤ L*L*Ks'.card := by positivity
    linarith only [d1, e6, e7]
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.1 key
  obtain ⟨j, hj⟩ := hc.exists
  exact ⟨L, c, hj.1, _, show 0 < ε₀/(4*L*L*(N+1)) by positivity, hc.mono fun j hj => hj.2⟩

omit h0 hLP hK in
theorem levels : ∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in 𝒰, ∀ (z : Fin (M j+1)) (R : Rooted (G j) z) (F : Finset (Fin (M j+1)))
    (β : Fin (M j+1) → ℕ), z ∉ F → Disjoint F (HD j) → Lev R F β → ((F.filter fun v => R.p v ∉ F).card : ℝ) ≤ δ*M j →
      ((Sta R F β i).card : ℝ) ≤ ε*M j := by
  intro i
  induction i with
  | zero =>
    intro ε hε
    exact ⟨ε, hε, Eventually.of_forall fun j z R F β _ _ hβ hc => (Nat.cast_le.2 (level_zero hβ)).trans hc⟩
  | succ i ih =>
    intro ε hε
    obtain ⟨δ₁, h1, h2⟩ := h.small hε
    obtain ⟨δ₂, h3, h4⟩ := ih δ₁ h1
    refine ⟨δ₂, h3, ?_⟩
    filter_upwards [h2, h4] with j g2 g4 z R F β hz hF hβ hc
    obtain ⟨A, hA, a1, a2⟩ := level_succ hz hβ i
    exact (Nat.cast_le.2 a2).trans (g2 A (hF.mono_left hA) ((Nat.cast_le.2 a1).trans (g4 z R F β hz hF hβ hc)))

omit h0 hLP hK in
theorem levels_sum : ∀ H : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in 𝒰, ∀ (z : Fin (M j+1)) (R : Rooted (G j) z) (F : Finset (Fin (M j+1)))
    (β : Fin (M j+1) → ℕ), z ∉ F → Disjoint F (HD j) → Lev R F β → ((F.filter fun v => R.p v ∉ F).card : ℝ) ≤ δ*M j →
      ((F.filter fun v => β v < H ∧ Ch R F v = ∅).card : ℝ) ≤ ε*M j := by
  intro H
  induction H with
  | zero =>
    intro ε hε
    refine ⟨1, one_pos, Eventually.of_forall fun j z R F β _ _ _ _ => ?_⟩
    rw [filter_false_of_mem fun v _ h => absurd h.1 (Nat.not_lt_zero _), card_empty, Nat.cast_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg _)
  | succ H ih =>
    intro ε hε
    obtain ⟨δ₁, h1, h2⟩ := ih (ε/2) (by positivity)
    obtain ⟨δ₂, h3, h4⟩ := h.levels H (ε/2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min h1 h3, ?_⟩
    filter_upwards [h2, h4] with j g2 g4 z R F β hz hF hβ hc
    have hM := (h.mpos j).le
    have a1 := g2 z R F β hz hF hβ (hc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hM))
    have a2 := g4 z R F β hz hF hβ (hc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hM))
    have a3 : (F.filter fun v => β v < H+1 ∧ Ch R F v = ∅).card ≤ (F.filter fun v => β v < H ∧ Ch R F v = ∅).card + (Sta R F β H).card := by
      refine le_trans ?_ (Nat.add_le_add_left (level_le hβ H) _)
      refine le_trans (card_le_card fun v hv => ?_) (card_union_le _ _)
      obtain ⟨b1, b2, b3⟩ := mem_filter.1 hv
      by_cases b4 : β v < H
      · exact mem_union_left _ (mem_filter.2 ⟨b1, b4, b3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨b1, by omega, by rw [b3, card_empty]; norm_num⟩)
    have a4 : ((F.filter fun v => β v < H+1 ∧ Ch R F v = ∅).card : ℝ) ≤ (F.filter fun v => β v < H ∧ Ch R F v = ∅).card + (Sta R F β H).card := by
      exact_mod_cast a3
    linarith only [a1, a2, a4]

/-- **Linearly many bounded paths with many branch vertices.** -/
theorem rails (C : ℕ) {N₀ : ℕ} (hN₀ : 0 < N₀) : ∃ (L : ℕ) (c₂ : ℝ), 0 < c₂ ∧ ∀ᶠ j in 𝒰, ∃ X rep, ∃ Ks : Finset (Fin (M j+1)),
    HD j ⊆ X ∧ Sealed (G j) X ∧ Cut (G j) X L rep ∧ c₂*M j ≤ (Ks.card : ℝ) ∧
    ∀ k ∈ Ks, ∃ N B y l, N₀ ∣ N ∧ 0 < N ∧ 2*N ≤ L ∧ C ≤ B.card ∧ Rail (G j) ((Far (G j) X).filter fun v => rep v = k) N B y l := by
  obtain ⟨δ₁, a1, a2⟩ := h.levels_sum (16*C + 8*N₀) (ε₀/4) (by positivity)
  obtain ⟨δ₂, a3, a4⟩ := h.kon hK (lt_min a1 (show 0 < ε₀/8 by positivity))
  obtain ⟨L, L0, hL⟩ := h.sep (lt_min a3 (show 0 < ε₀/8 by positivity))
  have L0' : (0:ℝ) < L := by exact_mod_cast L0
  refine ⟨L, ε₀/(4*L), by positivity, ?_⟩
  filter_upwards [a2, a4, hL, hLP, h.lim 2] with j b2 b4 ⟨X, rep, g1, ⟨z, hz⟩, g3, g4, g5⟩ b3 b5
  have hM := h.mpos j
  have b6 := b4 X g1 (g4.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le))
  have b7 := g4.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le)
  obtain ⟨R⟩ := rooted (h.tree j) z
  obtain ⟨F, hF⟩ : ∃ F, F = Far (G j) X := ⟨_, rfl⟩
  have FX {v} (hv : v ∈ F) : v ∉ X ∧ ∀ s ∈ X, ¬ (G j).Adj v s := by rw [hF] at hv; exact (mem_filter.1 hv).2
  have hzF : z ∉ F := fun h => (FX h).1 hz
  have hzv {v} (hv : v ∈ F) : v ≠ z := fun h => hzF (h ▸ hv)
  obtain ⟨β, hβ⟩ := exists_lev R hzF
  have hFD : Disjoint F (HD j) := disjoint_left.2 fun v hv hv' => (FX hv).1 (g1 hv')
  have c1 := b2 z R F β hzF hFD hβ (by
    rw [hF]
    exact (Nat.cast_le.2 (far_tops R hz)).trans (b6.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le)))
  -- leaves in `F`
  have h3 (v) : ∃ l, v ∈ LP (G j) → (G j).Adj v l ∧ (G j).degree l = 1 := by
    by_cases hv : v ∈ LP (G j)
    · obtain ⟨_, l, h⟩ := mem_filter.1 hv; exact ⟨l, fun _ => h⟩
    · exact ⟨v, fun h => (hv h).elim⟩
  choose lf hlf using h3
  have c2 : (LP (G j) ∩ Far (G j) X).card ≤ (F.filter fun v => Ch R F v = ∅).card := by
    rw [← hF]
    refine card_le_card_of_injOn lf (fun v hv => ?_) fun v hv v' hv' he => ?_
    · obtain ⟨h6, h7⟩ := mem_inter.1 (mem_coe.1 hv)
      obtain ⟨h8, h9⟩ := hlf v h6
      have h10 {w} (hw : (G j).Adj (lf v) w) : w = v := leaf_only h8 h9 hw
      have h11 : lf v ∈ F := by
        rw [hF]
        refine mem_filter.2 ⟨mem_univ _, fun h => (FX h7).2 _ h h8, fun s hs hw => (FX h7).1 (h10 hw ▸ hs)⟩
      refine mem_coe.2 (mem_filter.2 ⟨h11, eq_empty_of_forall_not_mem fun w hw => ?_⟩)
      obtain ⟨h12, h13⟩ := mem_filter.1 hw
      have h14 := R.step w (hzv h12)
      rw [h13] at h14
      have h15 : w = v := h10 h14.symm
      have h16 := R.decrease w (hzv h12)
      have h17 := R.decrease _ (hzv h11)
      rw [h10 (R.step _ (hzv h11))] at h17
      have h18 := congrArg (rank (G j) z) h15
      rw [h13] at h16; omega
    · obtain ⟨h8, h9⟩ := hlf v (mem_inter.1 (mem_coe.1 hv)).1
      obtain ⟨h8', _⟩ := hlf v' (mem_inter.1 (mem_coe.1 hv')).1
      rw [← he] at h8'
      exact (leaf_only h8 h9 h8'.symm).symm
  let A := F.filter fun v => 16*C + 8*N₀ ≤ β v ∧ Ch R F v = ∅
  have c3 : (F.filter fun v => Ch R F v = ∅).card ≤ A.card + (F.filter fun v => β v < 16*C + 8*N₀ ∧ Ch R F v = ∅).card := by
    refine le_trans (card_le_card fun v hv => ?_) (card_union_le _ _)
    obtain ⟨d1, d2⟩ := mem_filter.1 hv
    by_cases d3 : β v < 16*C + 8*N₀
    · exact mem_union_right _ (mem_filter.2 ⟨d1, d3, d2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨d1, not_lt.1 d3, d2⟩)
  have c4 : ((LP (G j)).card : ℝ) ≤ (LP (G j) ∩ Far (G j) X).card + X.card + (Kon (G j) X).card := by
    exact_mod_cast lp_far (h.tree j) b5 X
  have c5 : ((LP (G j) ∩ Far (G j) X).card : ℝ) ≤ A.card + (F.filter fun v => β v < 16*C + 8*N₀ ∧ Ch R F v = ∅).card := by
    exact_mod_cast c2.trans c3
  have c6 := b6.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le)
  have c7 : ε₀/4*M j ≤ A.card := by linarith only [c1, c4, c5, c6, b3, b7, mul_pos h0 hM]
  have c8 : (A.card : ℝ) ≤ L*(A.image rep).card := by
    have : A.card ≤ L*(A.image rep).card := card_le_mul_card_image _ _ fun k _ => (card_le_card fun v hv => by
      obtain ⟨d1, d2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨mem_univ _, (FX (mem_filter.1 d1).1).1, d2⟩).trans (g5.size k)
    exact_mod_cast this
  refine ⟨X, rep, A.image rep, g1, g3, g5, ?_, fun k hk => ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [c7, c8]
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
    obtain ⟨d1, d2, _⟩ := mem_filter.1 hv
    obtain ⟨N, B, y, l, e1, e2, e3, e4, e5, e6⟩ := exists_rail R hzF hβ d1 hN₀ d2
    have e7 : ∀ i, (∀ i' ≤ i, R.p^[i'] v ∈ F) → rep (R.p^[i] v) = rep v := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [← ih fun i' hi' => hi i' (by omega)]
        have h6 := hi i (by omega)
        have h7 := hi (i+1) le_rfl
        rw [iterate_succ_apply'] at h7 ⊢
        exact (g5.same _ (FX h6).1 _ (FX h7).1 (R.step _ (hzv h6))).symm
    have e8 {i} (hi : i < 2*N) : rep (y i) = rep v := by
      obtain ⟨i', h6, h7⟩ := e5 i hi
      rw [h6]; exact e7 i' h7
    have e9 : ∀ i < 2*N, y i ∈ (Far (G j) X).filter fun u => rep u = rep v := fun i hi =>
      mem_filter.2 ⟨hF ▸ e4.zQ i hi, e8 hi⟩
    refine ⟨N, B, y, l, e1, e2, ?_, e3, ⟨e9, fun x hx => ?_, e4.zz, e4.ll, e4.zl, e4.zza, e4.zla, e4.lla, e4.half⟩⟩
    · have h6 : (range (2*N)).card ≤ (univ.filter fun u => u ∉ X ∧ rep u = rep v).card :=
        card_le_card_of_injOn y (fun i hi => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (FX (e4.zQ i (mem_range.1 (mem_coe.1 hi)))).1,
          e8 (mem_range.1 (mem_coe.1 hi))⟩)) fun i hi i' hi' he => e4.zz i (mem_range.1 (mem_coe.1 hi)) i' (mem_range.1 (mem_coe.1 hi')) he
      rw [card_range] at h6
      exact h6.trans (g5.size _)
    · obtain ⟨h6, h7⟩ := e6 x hx
      have h8 := e4.lQ x hx
      have h9 := R.step _ (hzv h8)
      rw [h7] at h9
      refine mem_filter.2 ⟨hF ▸ h8, ?_⟩
      rw [g5.same _ (FX h8).1 _ (FX (e4.zQ _ h6)).1 h9, e8 h6]

omit hK h0 hLP in
/-- **Linearly many contacts with private neighbours.** -/
theorem contacts {C : ∀ j, Finset (Fin (M j+1))} (hC : ∀ j, C j ⊆ Kon (G j) (HD j)) {η : ℝ} (hη : 0 < η)
    (hCη : ∀ᶠ j in 𝒰, η*M j ≤ (C j).card) : ∃ (L : ℕ) (c₁ : ℝ), 0 < c₁ ∧ ∀ᶠ j in 𝒰, ∃ X rep, ∃ Ks : Finset (Fin (M j+1)),
    ∃ v u s : Fin (M j+1) → Fin (M j+1), HD j ⊆ X ∧ Sealed (G j) X ∧ Cut (G j) X L rep ∧ c₁*M j ≤ (Ks.card : ℝ) ∧
    ∀ k ∈ Ks, v k ∈ C j ∧ v k ∉ X ∧ rep (v k) = k ∧ s k ∈ HD j ∧ (G j).Adj (v k) (s k) ∧ (G j).Adj (v k) (u k) ∧
      u k ∈ Far (G j) X ∧ rep (u k) = k := by
  obtain ⟨L, L0, hL⟩ := h.sep (show 0 < η/8 by positivity)
  have L0' : (0:ℝ) < L := by exact_mod_cast L0
  refine ⟨L, η/(2*L), by positivity, ?_⟩
  filter_upwards [hL, hCη] with j ⟨X, rep, g1, _, g3, g4, g5⟩ b1
  have hM := h.mpos j
  obtain ⟨D, d1, μ, d2, d3, d4⟩ := private_nbrs (h.tree j) (C:=C j \ X) g3 fun v hv => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨_, _, ⟨s, hs, h3⟩, h4⟩ := mem_filter.1 (hC j h1)
    exact ⟨h2, ⟨s, g1 hs, h3⟩, h4⟩
  have d5 : ((C j).card : ℝ) ≤ D.card + 4*X.card := by
    have h1 := card_le_card_sdiff_add_card (s:=C j) (t:=X)
    exact_mod_cast (by omega : (C j).card ≤ D.card + 4*X.card)
  have d6 : (D.card : ℝ) ≤ L*(D.image rep).card := by
    have : D.card ≤ L*(D.image rep).card := card_le_mul_card_image _ _ fun k _ => (card_le_card fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 (d1 h1)).2, h2⟩).trans (g5.size k)
    exact_mod_cast this
  have h1 (k) : ∃ v s, k ∈ D.image rep → v ∈ D ∧ rep v = k ∧ s ∈ HD j ∧ (G j).Adj v s := by
    by_cases hk : k ∈ D.image rep
    · obtain ⟨v, hv, h2⟩ := mem_image.1 hk
      obtain ⟨_, _, ⟨s, hs, h3⟩, _⟩ := mem_filter.1 (hC j (mem_sdiff.1 (d1 hv)).1)
      exact ⟨v, s, fun _ => ⟨hv, h2, hs, h3⟩⟩
    · exact ⟨k, k, fun h => (hk h).elim⟩
  choose v s hvs using h1
  refine ⟨X, rep, D.image rep, v, fun k => μ (v k), s, g1, g3, g5, ?_, fun k hk => ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [b1, d5, d6, g4]
  · obtain ⟨h1, h2, h3, h4⟩ := hvs k hk
    obtain ⟨h5, h6⟩ := mem_sdiff.1 (d1 h1)
    obtain ⟨h7, h8, h9⟩ := d4 _ h1
    exact ⟨h5, h6, h2, h3, h4, h8, mem_filter.2 ⟨mem_univ _, h7, h9⟩, (g5.same _ h6 _ h7 h8).symm.trans h2⟩

end Tame
end LargeTrees.Struct
