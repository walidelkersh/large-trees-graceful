import LargeTrees.LongChains.Tree.CloseSeparator
import LargeTrees.Struct.Cut

/-!
# Classes 3/4: light cut of the unit forest

`par i`: parent of the unit `i`. Outside `X₀` every unit has at most `B` children. A few more units cut the forest into pieces of bounded size.
**`cut_close`**: moreover every other unit has at most one neighbour in the cut set.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- A forest with a root added is a tree. -/
theorem fo_tree {ι : Type} [Fintype ι] {n : ℕ} (hn : n = Fintype.card ι) (par : ι → Option ι) (rk : ι → ℕ) (hrk : ∀ i j, par i = some j → rk j < rk i) :
    ∃ (e : Option ι ≃ Fin (n+1)) (G : SimpleGraph (Fin (n+1))), G.IsTree ∧ ∀ i, G.Adj (e (some i)) (e (par i)) := by
  have e : Option ι ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_option, hn])
  let G : SimpleGraph (Fin (n+1)) :=
    { Adj := fun u v => ∃ i, (u = e (some i) ∧ v = e (par i)) ∨ (v = e (some i) ∧ u = e (par i))
      symm := fun u v ⟨i, h⟩ => ⟨i, h.symm⟩
      loopless := fun u ⟨i, h⟩ => by
        have h1 : par i = some i := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact e.injective (h2.symm.trans h1)
          · exact e.injective (h2.symm.trans h1)
        exact lt_irrefl _ (hrk i i h1) }
  have adj (i : ι) : G.Adj (e (some i)) (e (par i)) := ⟨i, .inl ⟨rfl, rfl⟩⟩
  have conn : G.Connected := by
    have h1 : ∀ k, ∀ i, rk i = k → G.Reachable (e (some i)) (e none) := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hi
        have h2 : G.Reachable (e (some i)) (e (par i)) := (adj i).reachable
        rcases hp : par i with _ | j
        · rw [hp] at h2; exact h2
        · rw [hp] at h2; exact h2.trans (ih _ (hi ▸ hrk i j hp) j rfl)
    have h2 : ∀ u, G.Reachable u (e none) := fun u => by
      rcases hu : e.symm u with _ | i
      · rw [← hu, e.apply_symm_apply]
      · rw [show u = e (some i) by rw [← hu, e.apply_symm_apply]]; exact h1 _ i rfl
    exact ⟨fun u v => (h2 u).trans (h2 v).symm⟩
  have tree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨conn, ?_⟩
    have h1 : Nat.card ι = Nat.card G.edgeSet := by
      refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨s(e (some i), e (par i)), adj i⟩) ⟨fun i j h => ?_, fun ⟨x, hx⟩ => ?_⟩)
      · rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact Option.some.inj (e.injective h1)
        · have := hrk j i (e.injective h1).symm
          have := hrk i j (e.injective h2)
          omega
      · induction x using Sym2.ind with
        | _ u v =>
          obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (SimpleGraph.mem_edgeSet G).1 hx
          · exact ⟨i, rfl⟩
          · exact ⟨i, Subtype.ext Sym2.eq_swap⟩
    rw [← h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, hn]
  exact ⟨e, G, tree, adj⟩

/-- **Light cut of a rooted forest.** -/
theorem unit_cut {β : ℝ} (hβ : 0 < β) (B : ℕ) : ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] (par : ι → Option ι) (rk : ι → ℕ), (∀ i j, par i = some j → rk j < rk i) → ∀ X₀ : Finset ι,
    ∃ X, X₀ ⊆ X ∧ ((X \ X₀).card : ℝ) * (B+1) ≤ β * Fintype.card ι ∧
      ∃ pc : ι → Option ι, (∀ i ∉ X, ∀ j ∉ X, par i = some j → pc i = pc j) ∧ ∀ p, (univ.filter fun i => i ∉ X ∧ pc i = p).card ≤ M := by
  obtain ⟨L, hL⟩ := exists_nat_ge (2*(B+1)/β)
  rw [div_le_iff₀ hβ] at hL
  refine ⟨L, fun {ι} _ par rk hrk X₀ => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card ι := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (hn ▸ h0)
    exact ⟨X₀, subset_rfl, by simp [← hn, h0], fun _ => none, fun i => isEmptyElim i, fun p => by rw [show (univ.filter fun i : ι => i ∉ X₀ ∧ none = p) = ∅ from eq_empty_of_isEmpty _]; exact Nat.zero_le _⟩
  obtain ⟨e, G, tree, adj⟩ := fo_tree hn par rk hrk
  obtain ⟨S, rep, h1, h2⟩ := LargeTrees.Struct.exists_cut tree L
  have mS (i : ι) : i ∈ X₀ ∪ univ.filter (fun i => e (some i) ∈ S) ↔ i ∈ X₀ ∨ e (some i) ∈ S := by rw [mem_union, mem_filter]; simp only [mem_univ, true_and]
  refine ⟨X₀ ∪ univ.filter fun i => e (some i) ∈ S, subset_union_left, ?_, fun i => e.symm (rep (e (some i))), fun i hi j hj hp => ?_, fun p => ?_⟩
  · have h3 : ((X₀ ∪ univ.filter fun i => e (some i) ∈ S) \ X₀).card ≤ S.card := by
      refine card_le_card_of_injOn (fun i => e (some i)) (fun i hi => ?_) fun i _ j _ h => Option.some.inj (e.injective h)
      obtain ⟨h4, h5⟩ := mem_sdiff.1 (mem_coe.1 hi)
      exact mem_coe.2 (((mS i).1 h4).resolve_left h5)
    have h3 : (((X₀ ∪ univ.filter fun i => e (some i) ∈ S) \ X₀).card : ℝ) ≤ S.card := by exact_mod_cast h3
    have h4 : (S.card : ℝ)*L ≤ 2*n := by
      have : S.card*L ≤ 2*n := by omega
      exact_mod_cast this
    have h5 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) S.card)
    have h6 := mul_le_mul_of_nonneg_right h4 hβ.le
    have h7 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ B+1 by positivity)
    rw [← hn]; linarith
  · show e.symm _ = e.symm _
    rw [h2.same _ (fun h => hi ((mS i).2 (.inr h))) _ (fun h => hj ((mS j).2 (.inr h))) (hp ▸ adj i)]
  · refine le_trans (card_le_card_of_injOn (fun i => e (some i)) (fun i hi => ?_) fun i _ j _ h => Option.some.inj (e.injective h)) (h2.size (e p))
    obtain ⟨-, h3, h4⟩ := mem_filter.1 (mem_coe.1 hi)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun h => h3 ((mS i).2 (.inr h)), ?_⟩)
    rw [← h4, e.apply_symm_apply]

/-- **Light cut, closed.** -/
theorem cut_close {β : ℝ} (hβ : 0 < β) : ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] (par : ι → Option ι) (rk : ι → ℕ), (∀ i j, par i = some j → rk j < rk i) → ∀ X₀ : Finset ι,
    ∃ X, X₀ ⊆ X ∧ (X.card : ℝ) ≤ 2 * X₀.card + β * Fintype.card ι + 1 ∧
      (∀ i ∉ X, ∀ j ∈ X, ∀ j' ∈ X, (par i = some j ∨ par j = some i) → (par i = some j' ∨ par j' = some i) → j = j') ∧
      ∃ pc : ι → Option ι, (∀ i ∉ X, ∀ j ∉ X, par i = some j → pc i = pc j) ∧ ∀ p, (univ.filter fun i => i ∉ X ∧ pc i = p).card ≤ M := by
  obtain ⟨M, hM⟩ := unit_cut (half_pos hβ) 0
  refine ⟨M, fun {ι} _ par rk hrk X₀ => ?_⟩
  obtain ⟨X₁, h1, h2, pc, h3, h4⟩ := hM par rk hrk X₀
  obtain ⟨e, G, tree, adj⟩ := fo_tree rfl par rk hrk
  obtain ⟨J, hJ⟩ : ∃ J, J = X₁.image fun i => e (some i) := ⟨_, rfl⟩
  have c1 := hull_card tree (A := {e none}) (by rw [card_singleton]; omega) (singleton_nonempty _) J
  have mX : ∀ i, i ∈ (univ.filter fun i => e (some i) ∈ hull G ({e none} ∪ J)) ↔ e (some i) ∈ hull G ({e none} ∪ J) := fun i => by simp
  have h5 : X₁ ⊆ univ.filter fun i => e (some i) ∈ hull G ({e none} ∪ J) := fun i hi => (mX i).2 (sub_hull _ (mem_union_right _ (hJ ▸ mem_image_of_mem _ hi)))
  have nb : ∀ i j, (par i = some j ∨ par j = some i) → G.Adj (e (some i)) (e (some j)) := fun i j h => by
    rcases h with h | h
    · have := adj i; rwa [h] at this
    · have := adj j; rw [h] at this; exact this.symm
  refine ⟨_, h1.trans h5, ?_, fun i hi j hj j' hj' h h' => ?_, pc, fun i hi j hj => h3 i (fun h => hi (h5 h)) j fun h => hj (h5 h), fun p => (card_le_card fun i hi => ?_).trans (h4 p)⟩
  · have c2 : (univ.filter fun i => e (some i) ∈ hull G ({e none} ∪ J)).card ≤ (hull G ({e none} ∪ J)).card :=
      card_le_card_of_injOn (fun i => e (some i)) (fun i hi => mem_coe.2 ((mX i).1 hi)) fun i _ j _ h => Option.some.inj (e.injective h)
    have c3 : J.card ≤ X₁.card := hJ ▸ card_image_le
    have c4 := card_sdiff_add_card_eq_card h1
    rw [card_singleton] at c1
    have c5 : ((univ.filter fun i => e (some i) ∈ hull G ({e none} ∪ J)).card : ℝ) ≤ 1 + 2*((X₁ \ X₀).card + X₀.card) := by exact_mod_cast (by omega)
    push_cast at h2
    linarith
  · have h6 := card_le_one.1 (hull_tight (G := G) ({e none} ∪ J) (e (some i)) fun h => hi ((mX i).2 h)) _ (prev_mem.2 ⟨(mX j).1 hj, nb i j h⟩) _ (prev_mem.2 ⟨(mX j').1 hj', nb i j' h'⟩)
    exact Option.some.inj (e.injective h6)
  · obtain ⟨-, h6, h7⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨mem_univ _, fun h => h6 (h5 h), h7⟩
end LargeTrees.LongChains
