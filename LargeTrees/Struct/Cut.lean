import Graceful.ComponentCover
import LargeTrees.Place.Closure

/-!
# Separators with bounded components

`Cut G X L rep`: `rep` is constant on the components of `G - X`, and every class has at most `L` vertices.
`exists_cut`: some `X` with `|X| L ≤ m+1`. `exists_sealed_cut`: a sealed one containing a given set.
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph RandomTree RandomTree.Prune Function LargeTrees.Place
open scoped Classical

variable {m L : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}

theorem below_mem {R : Rooted G z} {A : Finset (Fin (m+1))} (hA : ∀ v ∈ A, R.p v ∈ A) {a b : Fin (m+1)}
    (h : R.Below a b) (hb : b ∈ A) : a ∈ A := by
  induction h with
  | here => exact hb
  | @down i j _ _ he ih => exact ih (he ▸ hA j hb)

theorem cut_small (R : Rooted G z) : ∀ A : Finset (Fin (m+1)), z ∈ A → (∀ v ∈ A, R.p v ∈ A) →
    ∃ S ⊆ A, S.card*L ≤ A.card ∧ Small G (A \ S) L := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hz hA
    by_cases hc : A.card ≤ L
    · refine ⟨∅, empty_subset _, by simp, fun v hv => ⟨A \ ∅, Subset.rfl, hv, ?_, fun _ _ _ hj _ => hj⟩⟩
      rwa [sdiff_empty]
    let T := A.filter fun v => L ≤ (A.filter (R.Below v)).card
    have hzT : z ∈ T := mem_filter.2 ⟨hz, by
      rw [filter_true_of_mem fun i _ => Rooted.Below.all R i]; omega⟩
    obtain ⟨v, hv, hmax⟩ := exists_max_image T (rank G z) ⟨z, hzT⟩
    obtain ⟨hvA, hvL⟩ := mem_filter.1 hv
    let B := A.filter (R.Below v)
    -- pieces below `v`
    have pc {S' : Finset (Fin (m+1))} (hS' : ∀ x ∈ S', x = v ∨ ¬ R.Below v x) (hvS : v ∈ S') {w : Fin (m+1)}
        (hw : w ∈ A \ S') (hwv : R.Below v w) : ∃ C ⊆ A \ S', w ∈ C ∧ C.card ≤ L ∧ ClosedIn G (A \ S') C := by
      obtain ⟨hwA, hwS⟩ := mem_sdiff.1 hw
      rcases hwv.child with rfl | ⟨i, hiz, hi, hiw⟩
      · exact (hwS hvS).elim
      have hiA : i ∈ A := below_mem hA hiw hwA
      have hrk : rank G z v < rank G z i := by have := R.decrease i hiz; rwa [hi] at this
      have hvi : R.Below v i := .down .here hiz hi
      refine ⟨A.filter (R.Below i), fun x hx => ?_, mem_filter.2 ⟨hwA, hiw⟩, ?_, fun x hx y hy hxy => ?_⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hx
        refine mem_sdiff.2 ⟨h1, fun h3 => ?_⟩
        rcases hS' x h3 with rfl | h4
        · exact absurd h2.dep (not_le.2 hrk)
        · exact h4 (hvi.trans h2)
      · by_contra h1
        exact absurd (hmax i (mem_filter.2 ⟨hiA, by omega⟩)) (not_le.2 hrk)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hx
        obtain ⟨h3, h4⟩ := mem_sdiff.1 hy
        refine mem_filter.2 ⟨h3, Classical.byContradiction fun h5 => h4 ?_⟩
        rw [(h2.boundary hxy h5).2, hi]; exact hvS
    by_cases hvz : v = z
    · refine ⟨{v}, singleton_subset_iff.2 hvA, ?_, fun w hw => ?_⟩
      · rw [card_singleton, one_mul]; omega
      · exact pc (fun x hx => .inl (mem_singleton.1 hx)) (mem_singleton_self _) hw (hvz ▸ Rooted.Below.all R w)
    have hvB : v ∈ B := mem_filter.2 ⟨hvA, .here⟩
    have hnz : ¬ R.Below v z := fun h => by
      cases h with
      | here => exact hvz rfl
      | down _ h _ => exact h rfl
    obtain ⟨S', hS', hc', hs'⟩ := ih (A \ B) ⟨sdiff_subset, fun h => (mem_sdiff.1 (h hvA)).2 hvB⟩
      (mem_sdiff.2 ⟨hz, fun h => hnz (mem_filter.1 h).2⟩) (fun x hx => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
        refine mem_sdiff.2 ⟨hA x h1, fun h3 => h2 (mem_filter.2 ⟨h1, ?_⟩)⟩
        by_cases hxz : x = z
        · have h4 := (mem_filter.1 h3).2
          rw [hxz, R.top] at h4; exact (hnz h4).elim
        · exact .down (mem_filter.1 h3).2 hxz rfl)
    have hnB {x} (hx : x ∈ S') : ¬ R.Below v x := fun h =>
      (mem_sdiff.1 (hS' hx)).2 (mem_filter.2 ⟨(mem_sdiff.1 (hS' hx)).1, h⟩)
    refine ⟨insert v S', insert_subset hvA (hS'.trans sdiff_subset), ?_, fun w hw => ?_⟩
    · have h1 := card_insert_le v S'
      have h2 := card_sdiff_add_card_eq_card (filter_subset (R.Below v) A)
      have h3 : (insert v S').card*L ≤ (S'.card+1)*L := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul] at h3
      have h4 : (A \ B).card + B.card = A.card := h2
      have h5 : L ≤ B.card := hvL
      omega
    · by_cases h1 : R.Below v w
      · exact pc (fun x hx => (mem_insert.1 hx).imp id hnB) (mem_insert_self _ _) hw h1
      · obtain ⟨hwA, hwS⟩ := mem_sdiff.1 hw
        have sub : (A \ B) \ S' ⊆ A \ insert v S' := fun x hx => by
          obtain ⟨h2, h3⟩ := mem_sdiff.1 hx
          obtain ⟨h4, h5⟩ := mem_sdiff.1 h2
          refine mem_sdiff.2 ⟨h4, fun h6 => ?_⟩
          rcases mem_insert.1 h6 with rfl | h6
          exacts [h5 hvB, h3 h6]
        obtain ⟨C, hC, hwC, hCL, hcl⟩ := hs' w (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hwA, fun h => h1 (mem_filter.1 h).2⟩,
          fun h => hwS (mem_insert_of_mem h)⟩)
        refine ⟨C, hC.trans sub, hwC, hCL, fun x hx y hy hxy => ?_⟩
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hy
        refine hcl x hx y (mem_sdiff.2 ⟨mem_sdiff.2 ⟨h2, fun h4 => ?_⟩, fun h => h3 (mem_insert_of_mem h)⟩) hxy
        have h5 : ¬ R.Below v x := fun h =>
          (mem_sdiff.1 (mem_sdiff.1 (hC hx)).1).2 (mem_filter.2 ⟨(mem_sdiff.1 (mem_sdiff.1 (hC hx)).1).1, h⟩)
        exact h3 (((mem_filter.1 h4).2.boundary hxy.symm h5).1 ▸ mem_insert_self _ _)

/-- `rep` is constant on the components of `G - X`, classes have at most `L` vertices. -/
structure Cut (G : SimpleGraph (Fin (m+1))) (X : Finset (Fin (m+1))) (L : ℕ) (rep : Fin (m+1) → Fin (m+1)) : Prop where
  same : ∀ u ∉ X, ∀ v ∉ X, G.Adj u v → rep u = rep v
  size : ∀ k, (univ.filter fun v => v ∉ X ∧ rep v = k).card ≤ L

theorem Cut.mono {X X' : Finset (Fin (m+1))} {rep : Fin (m+1) → Fin (m+1)} (h : Cut G X L rep) (hX : X ⊆ X') :
    Cut G X' L rep where
  same u hu v hv := h.same u (fun h => hu (hX h)) v fun h => hv (hX h)
  size k := (card_le_card fun v hv => by
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_univ _, fun h => h1 (hX h), h2⟩).trans (h.size k)

theorem exists_cut (ht : G.IsTree) (L : ℕ) : ∃ S rep, S.card*L ≤ m+1 ∧ Cut G S L rep := by
  obtain ⟨R⟩ := rooted ht 0
  obtain ⟨S, _, h1, h2⟩ := cut_small (L:=L) R univ (mem_univ _) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_fin] at h1
  obtain ⟨Q⟩ := RandomTree.Supply.Box.partition_exists h2
  let rep : Fin (m+1) → Fin (m+1) := fun v => if h : ∃ i ∈ Q.ids, v ∈ Q.part i then h.choose else v
  have hr {v} (hv : v ∉ S) : rep v ∈ Q.ids ∧ v ∈ Q.part (rep v) := by
    have h := Q.cover v (mem_sdiff.2 ⟨mem_univ _, hv⟩)
    simp only [rep]; rw [dif_pos h]; exact h.choose_spec
  refine ⟨S, rep, h1, fun u hu v hv huv => Classical.byContradiction fun hne =>
    (Q.sep _ (hr hu).1 _ (hr hv).1 hne u (hr hu).2 v (hr hv).2).2 huv, fun k => ?_⟩
  rcases (univ.filter fun v => v ∉ S ∧ rep v = k).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨_, h3, h4⟩ := mem_filter.1 hw
    refine (card_le_card fun v hv => ?_).trans (Q.size k (h4 ▸ (hr h3).1))
    obtain ⟨_, h5, h6⟩ := mem_filter.1 hv
    exact h6 ▸ (hr h5).2

/-- A sealed separator containing `A`. -/
theorem exists_sealed_cut (ht : G.IsTree) (hL : 1 ≤ L) (A : Finset (Fin (m+1))) {k : ℕ} (hk : A.card*L + (m+1) ≤ k*L)
    (hm : 9*(2*k+1) ≤ m) : ∃ X rep, A ⊆ X ∧ Sealed G X ∧ X.card ≤ 2*k ∧ Cut G X L rep := by
  obtain ⟨S, rep, h1, h2⟩ := exists_cut ht L
  have hc : (A ∪ S).card ≤ k := by
    have h3 : (A ∪ S).card*L ≤ k*L := (Nat.mul_le_mul_right _ (card_union_le _ _)).trans (by rw [Nat.add_mul]; omega)
    exact Nat.le_of_mul_le_mul_right h3 hL
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => by rw [h] at hk; omega
  let w : ℕ → Fin (m+1) := fun j => if h : j < (A ∪ S).card then ((A ∪ S).equivFin.symm ⟨j, h⟩).1 else 0
  obtain ⟨X, f, h4, _, h5, _, _, h6⟩ := exists_sealed ht (a:=1) le_rfl w hk1 (by omega)
  have h7 : A ∪ S ⊆ X := fun v hv => by
    have h8 := ((A ∪ S).equivFin ⟨v, hv⟩).isLt
    have h9 := (h6 _ (h8.trans_le hc)).1
    simp only [w] at h9
    rw [dif_pos h8] at h9
    simpa using h9
  exact ⟨X, rep, subset_union_left.trans h7, h4, h5, h2.mono (subset_union_right.trans h7)⟩

end LargeTrees.Struct
