import LargeTrees.Sequences

/-!
# Classes 3/4: skeleton balls

`Run G a b u`: following the edge `a b` through vertices of degree two, the next skeleton vertex is `u`.
`nbs G v`: skeleton neighbours of `v`. `ball G r Y`: skeleton vertices within `r` skeleton steps of `Y` (and `Y`).
Under uniform integrability balls of small sets are small, and most skeleton vertices see only bounded degrees.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset Filter Topology
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

inductive Run (G : SimpleGraph (Fin n)) : Fin n → Fin n → Fin n → Prop
  | here {a b : Fin n} : G.degree b ≠ 2 → Run G a b b
  | next {a b c u : Fin n} : G.degree b = 2 → G.Adj b c → c ≠ a → Run G b c u → Run G a b u

theorem Run.stop {a b u : Fin n} (h : Run G a b u) : G.degree u ≠ 2 := by
  induction h with
  | here h => exact h
  | next _ _ _ _ ih => exact ih

/-- The run is determined by its first edge. -/
theorem Run.det {a b u : Fin n} (h : Run G a b u) : G.Adj a b → ∀ {u'}, Run G a b u' → u = u' := by
  induction h with
  | here h =>
    intro _ u' h'
    cases h' with
    | here _ => rfl
    | next h2 _ _ _ => exact absurd h2 h
  | @next a b c u hb hbc hca _ ih =>
    intro hab u' h'
    cases h' with
    | here h2 => exact absurd hb h2
    | @next _ _ c' _ _ hbc' hca' h2 =>
      have hcc : c = c' := by
        refine Classical.byContradiction fun hne => ?_
        have h3 : ({a, c, c'} : Finset (Fin n)) ⊆ G.neighborFinset b := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl
          exacts [hab.symm, hbc, hbc']
        have h4 := card_le_card h3
        rw [card_insert_of_not_mem (by simp [hca.symm, hca'.symm]), card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hb] at h4
        omega
      subst hcc
      exact ih hbc h2

theorem Run.rev {a b u : Fin n} (h : Run G a b u) : G.Adj a b → ∀ v, Run G b a v → ∃ w, G.Adj u w ∧ Run G u w v := by
  induction h with
  | here _ => exact fun hab v hv => ⟨_, hab.symm, hv⟩
  | next hb hbc hca _ ih => exact fun hab v hv => ih hbc v (.next hb hab.symm hca.symm hv)

/-- Skeleton neighbours. -/
def nbs (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := univ.filter fun u => ∃ w, G.Adj v w ∧ Run G v w u

theorem mem_nbs {u v : Fin n} : u ∈ nbs G v ↔ ∃ w, G.Adj v w ∧ Run G v w u := by simp [nbs]

theorem nbs_card (v : Fin n) : (nbs G v).card ≤ G.degree v := by
  have h (u) (hu : u ∈ nbs G v) := mem_nbs.1 hu
  choose! f hf using h
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn f (fun u hu => (G.mem_neighborFinset _ _).2 (hf u hu).1) fun u hu u' hu' huu => ?_
  have h2 := (hf u' hu').2
  rw [← huu] at h2
  exact (hf u hu).2.det (hf u hu).1 h2

theorem nbs_symm {u v : Fin n} (hv : G.degree v ≠ 2) (h : u ∈ nbs G v) : v ∈ nbs G u := by
  obtain ⟨w, h1, h2⟩ := mem_nbs.1 h
  exact mem_nbs.2 (h2.rev h1 v (.here hv))

/-- One skeleton step. -/
def grow (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) : Finset (Fin n) := Y ∪ Y.biUnion (nbs G)

def ball (G : SimpleGraph (Fin n)) (r : ℕ) (Y : Finset (Fin n)) : Finset (Fin n) := (grow G)^[r] Y

theorem ball_succ (r : ℕ) (Y : Finset (Fin n)) : ball G (r+1) Y = grow G (ball G r Y) := Function.iterate_succ_apply' _ _ _
theorem ball_succ' (r : ℕ) (Y : Finset (Fin n)) : ball G (r+1) Y = ball G r (grow G Y) := rfl

theorem grow_card (Y : Finset (Fin n)) : (grow G Y).card ≤ Y.card + ∑ v ∈ Y, G.degree v :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun v _ => nbs_card v)) _)

theorem ball_skel {v : Fin n} (hv : G.degree v ≠ 2) (r : ℕ) {u : Fin n} (hu : u ∈ ball G r {v}) : G.degree u ≠ 2 := by
  induction r generalizing u with
  | zero => rwa [mem_singleton.1 (show u ∈ ({v} : Finset _) from hu)]
  | succ r ih =>
    rw [ball_succ] at hu
    rcases mem_union.1 hu with h | h
    · exact ih h
    · obtain ⟨_, _, h2⟩ := mem_biUnion.1 h
      obtain ⟨_, _, h3⟩ := mem_nbs.1 h2
      exact h3.stop

/-- If the ball of `v` meets `H` then `v` lies in the ball of `H`. -/
theorem mem_ball_of_meet {v : Fin n} (hv : G.degree v ≠ 2) (r : ℕ) {u : Fin n} {H : Finset (Fin n)} (hu : u ∈ ball G r {v}) (hH : u ∈ H) : v ∈ ball G r H := by
  induction r generalizing u H with
  | zero => rwa [← mem_singleton.1 (show u ∈ ({v} : Finset _) from hu)]
  | succ r ih =>
    rw [ball_succ] at hu
    rw [ball_succ']
    rcases mem_union.1 hu with h | h
    · exact ih h (mem_union_left _ hH)
    · obtain ⟨u', h1, h2⟩ := mem_biUnion.1 h
      exact ih h1 (mem_union_right _ (mem_biUnion.2 ⟨u, hH, nbs_symm (ball_skel hv r h1) h2⟩))

variable {S : TreeSeq}

/-- Uniform form of `UnifInt.small`. -/
theorem deg_small (h : UnifInt S fun _ => ∅) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ Y : Finset (Fin (S.N j)),
    (Y.card : ℝ) ≤ δ * m (S.G j) → ((∑ v ∈ Y, (S.G j).degree v : ℕ) : ℝ) ≤ ε * m (S.G j) := by
  obtain ⟨B, hB⟩ := h (ε/2) (half_pos hε)
  have B0 : (0:ℝ) < B + 2 := by positivity
  refine ⟨ε/2/(B+2), by positivity, ?_⟩
  filter_upwards [hB] with j hj Y hY
  have h1 : ((∑ v ∈ Y, (S.G j).degree v : ℕ) : ℝ) ≤ (B + 2) * Y.card + tailMass (S.G j) ∅ B := by
    exact_mod_cast degree_sum_le (S.G j) (disjoint_empty_right Y) B
  have h2 := mul_le_mul_of_nonneg_left hY B0.le
  have h3 : ((B:ℝ)+2) * (ε/2/(B+2) * m (S.G j)) = ε/2 * m (S.G j) := by field_simp; ring
  linarith

/-- **UI (b).** Balls of small sets are small and carry little degree. -/
theorem ball_small (h : UnifInt S fun _ => ∅) (r : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ Y : Finset (Fin (S.N j)),
    (Y.card : ℝ) ≤ δ * m (S.G j) → ((ball (S.G j) r Y).card : ℝ) ≤ ε * m (S.G j) ∧
      ((∑ v ∈ ball (S.G j) r Y, (S.G j).degree v : ℕ) : ℝ) ≤ ε * m (S.G j) := by
  have mono {x y : ℝ} (h : x ≤ y) (j) : x * m (S.G j) ≤ y * m (S.G j) := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  induction r with
  | zero =>
    intro ε hε
    obtain ⟨δ, δ0, hδ⟩ := deg_small h hε
    refine ⟨min ε δ, lt_min hε δ0, ?_⟩
    filter_upwards [hδ] with j hj Y hY
    exact ⟨hY.trans (mono (min_le_left _ _) j), hj Y (hY.trans (mono (min_le_right _ _) j))⟩
  | succ r ih =>
    intro ε hε
    obtain ⟨δ₁, δ₁0, hδ₁⟩ := deg_small h hε
    obtain ⟨δ, δ0, hδ⟩ := ih (min ε δ₁ / 2) (half_pos (lt_min hε δ₁0))
    refine ⟨δ, δ0, ?_⟩
    filter_upwards [hδ₁, hδ] with j h1 h2 Y hY
    obtain ⟨h3, h4⟩ := h2 Y hY
    have h5 : ((ball (S.G j) (r+1) Y).card : ℝ) ≤ min ε δ₁ * m (S.G j) := by
      have h6 : ((ball (S.G j) (r+1) Y).card : ℝ) ≤ (ball (S.G j) r Y).card + ((∑ v ∈ ball (S.G j) r Y, (S.G j).degree v : ℕ) : ℝ) := by
        rw [ball_succ]; exact_mod_cast grow_card _
      linarith
    exact ⟨h5.trans (mono (min_le_left _ _) j), h1 _ (h5.trans (mono (min_le_right _ _) j))⟩

/-- **UI (c).** All but `ε m` skeleton vertices have only degrees at most `Δ` in their `r`-ball. -/
theorem bounded_balls (h : UnifInt S fun _ => ∅) (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ Δ : ℕ, ∀ᶠ j in atTop,
    (((skel (S.G j)).filter fun v => ∃ u ∈ ball (S.G j) r {v}, Δ < (S.G j).degree u).card : ℝ) ≤ ε * m (S.G j) := by
  obtain ⟨δ, δ0, hδ⟩ := ball_small h r ε hε
  obtain ⟨B, hB⟩ := h δ δ0
  refine ⟨B + 2, ?_⟩
  filter_upwards [hδ, hB] with j h1 h2
  have h3 : ((univ.filter fun v => B + 2 < (S.G j).degree v).card : ℝ) ≤ δ * m (S.G j) := by
    refine le_trans (Nat.cast_le.2 ?_) h2
    rw [card_eq_sum_ones, tailMass]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset fun v hv => ?_)
    · have := (mem_filter.1 hv).2; omega
    · have := (mem_filter.1 hv).2
      exact mem_filter.2 ⟨mem_univ _, not_mem_empty _, by omega, by omega⟩
  refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) (h1 _ h3).1
  obtain ⟨h4, u, h5, h6⟩ := mem_filter.1 hv
  exact mem_ball_of_meet (mem_filter.1 h4).2 r h5 (mem_filter.2 ⟨mem_univ _, h6⟩)

end LargeTrees.LongChains
