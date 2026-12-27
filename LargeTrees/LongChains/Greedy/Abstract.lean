import Mathlib

/-! Abstract greedy choice: items are treated one after the other; an option uses at most `r` resources (labels, lengths),
a resource blocks at most `r` options of an item. -/

namespace LargeTrees.LongChains
open Finset

private lemma greedy_step {O Z : Type} [DecidableEq O] [DecidableEq Z]
    (N r n : ℕ) (U : Finset Z) (C : ℕ → (ℕ → O) → Finset O) (R : ℕ → (ℕ → O) → O → Finset Z)
    (hC : ∀ i f g, (∀ j < i, f j = g j) → C i f = C i g)
    (hR : ∀ i f g, (∀ j < i, f j = g j) → R i f = R i g)
    (h1 : ∀ i < N, ∀ f : ℕ → O, (∀ j < i, f j ∈ C j f ∧ ∀ k < j, Disjoint (R j f (f j)) (R k f (f k))) → r * (U.card + r * N) < (C i f).card)
    (h2 : ∀ i f, ∀ o ∈ C i f, (R i f o).card ≤ r)
    (h3 : ∀ i f z, ((C i f).filter fun o => z ∈ R i f o).card ≤ r)
    (hn : n + 1 ≤ N) (f : ℕ → O)
    (hf : ∀ i < n, f i ∈ C i f ∧ Disjoint (R i f (f i)) U ∧ ∀ j < i, Disjoint (R i f (f i)) (R j f (f j))) :
    ∃ g : ℕ → O, ∀ i < n + 1,
      g i ∈ C i g ∧ Disjoint (R i g (g i)) U ∧ ∀ j < i, Disjoint (R i g (g i)) (R j g (g j)) := by
  obtain ⟨used, hused⟩ : ∃ used : Finset Z, used = U ∪ (range n).biUnion fun j => R j f (f j) :=
    ⟨_, rfl⟩
  have hbi : ((range n).biUnion fun j => R j f (f j)).card ≤ r * n := by
    calc
      ((range n).biUnion fun j => R j f (f j)).card ≤ (range n).card * r :=
        card_biUnion_le_card_mul (range n) (fun j => R j f (f j)) r fun j hj =>
          h2 j f (f j) (hf j (mem_range.1 hj)).1
      _ = r * n := by rw [card_range, Nat.mul_comm n r]
  have hused_card : used.card ≤ U.card + r * n := by
    rw [hused]
    exact (card_union_le U ((range n).biUnion fun j => R j f (f j))).trans
      (Nat.add_le_add_left hbi U.card)
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset O,
      bad = used.biUnion fun z => (C n f).filter fun o => z ∈ R n f o :=
    ⟨_, rfl⟩
  have hbad_le : bad.card ≤ used.card * r := by
    rw [hbad]
    exact card_biUnion_le_card_mul used (fun z => (C n f).filter fun o => z ∈ R n f o) r
      fun z _ => h3 n f z
  have hbad_lt : bad.card < (C n f).card := by
    have h1' : r * (U.card + r * N) < (C n f).card :=
      h1 n (by omega : n < N) f fun j hj => ⟨(hf j hj).1, (hf j hj).2.2⟩
    have hrn : r * n ≤ r * N := Nat.mul_le_mul (Nat.le_refl r) (by omega : n ≤ N)
    have hmul : used.card * r ≤ r * (U.card + r * N) := by
      rw [Nat.mul_comm used.card r]
      exact Nat.mul_le_mul (Nat.le_refl r) (hused_card.trans (Nat.add_le_add_left hrn U.card))
    exact lt_of_le_of_lt (hbad_le.trans hmul) h1'
  obtain ⟨o, hoC, ho_not⟩ := exists_mem_not_mem_of_card_lt_card hbad_lt
  have ho_disj_used : Disjoint (R n f o) used := by
    rw [disjoint_left]
    intro z hzR hz_used
    apply ho_not
    rw [hbad, mem_biUnion]
    exact ⟨z, hz_used, mem_filter.2 ⟨hoC, hzR⟩⟩
  rw [hused, disjoint_union_right, disjoint_biUnion_right] at ho_disj_used
  have ho_disj_U : Disjoint (R n f o) U := ho_disj_used.1
  have ho_disj_prev : ∀ j < n, Disjoint (R n f o) (R j f (f j)) :=
    fun j hj => ho_disj_used.2 j (mem_range.2 hj)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → O, g = Function.update f n o := ⟨_, rfl⟩
  have hg_lt : ∀ i ≤ n, ∀ j < i, g j = f j := fun i hi j hj => by
    rw [hg]
    exact Function.update_of_ne (by omega : j ≠ n) o f
  have hCg : ∀ i ≤ n, C i g = C i f := fun i hi => hC i g f (hg_lt i hi)
  have hRg : ∀ i ≤ n, R i g = R i f := fun i hi => hR i g f (hg_lt i hi)
  refine ⟨g, fun i hi => ?_⟩
  by_cases hin : i < n
  · have hgi : g i = f i := by
      rw [hg]
      exact Function.update_of_ne (by omega : i ≠ n) o f
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [hgi, hCg i (Nat.le_of_lt hin)]
      exact (hf i hin).1
    · rw [hgi, hRg i (Nat.le_of_lt hin)]
      exact (hf i hin).2.1
    · have hgj : g j = f j := hg_lt i (Nat.le_of_lt hin) j hj
      rw [hgi, hgj, hRg i (Nat.le_of_lt hin), hRg j (Nat.le_of_lt (lt_trans hj hin))]
      exact (hf i hin).2.2 j hj
  · have hin_eq : i = n := by omega
    rw [hin_eq]
    have hgn : g n = o := by
      rw [hg]
      exact Function.update_self n o f
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [hgn, hCg n le_rfl]
      exact hoC
    · rw [hgn, hRg n le_rfl]
      exact ho_disj_U
    · have hgj : g j = f j := hg_lt n le_rfl j hj
      rw [hgn, hgj, hRg n le_rfl, hRg j (Nat.le_of_lt hj)]
      exact ho_disj_prev j hj

/-- `C i f`: options of item `i` when the earlier choices are `f 0, …, f (i-1)`; `R i f o`: resources used by option `o`; `U`: resources already used. -/
theorem greedy_items {O Z : Type} [DecidableEq O] [DecidableEq Z] [Nonempty O] (N r : ℕ) (U : Finset Z) (C : ℕ → (ℕ → O) → Finset O) (R : ℕ → (ℕ → O) → O → Finset Z)
    (hC : ∀ i f g, (∀ j < i, f j = g j) → C i f = C i g) (hR : ∀ i f g, (∀ j < i, f j = g j) → R i f = R i g)
    (h1 : ∀ i < N, ∀ f : ℕ → O, (∀ j < i, f j ∈ C j f ∧ ∀ k < j, Disjoint (R j f (f j)) (R k f (f k))) → r*(U.card + r*N) < (C i f).card)
    (h2 : ∀ i f, ∀ o ∈ C i f, (R i f o).card ≤ r) (h3 : ∀ i f z, ((C i f).filter fun o => z ∈ R i f o).card ≤ r) :
    ∃ f : ℕ → O, ∀ i < N, f i ∈ C i f ∧ Disjoint (R i f (f i)) U ∧ ∀ j < i, Disjoint (R i f (f i)) (R j f (f j)) := by
  have aux : ∀ n ≤ N, ∃ f : ℕ → O, ∀ i < n,
      f i ∈ C i f ∧ Disjoint (R i f (f i)) U ∧ ∀ j < i, Disjoint (R i f (f i)) (R j f (f j)) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨o₀⟩ := ‹Nonempty O›
      exact ⟨fun _ => o₀, fun i hi => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨f, hf⟩ := ih (by omega : n ≤ N)
      exact greedy_step N r n U C R hC hR h1 h2 h3 hn f hf
  exact aux N le_rfl

end LargeTrees.LongChains
