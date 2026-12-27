import LargeTrees.ManyLeaves.PartialTree

/-!
# Class 2, large sites: parity leaves

**`State.halves`**: a site with an odd rest gets one leaf whose label is half its own; rank and length of the leaf are equal.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ} {p : Fin n → Fin n} {u v : Fin n} {C : Finset (Fin n)} {P : ℕ} {φ : Fin n → ℕ} {Δ : Finset ℕ} {lab lg : ℕ → ℕ}
  {H : Multiset ℕ}

theorem State.halves (h : State p u v C P φ Δ lab lg H)
    (hh : ∀ x ∈ C, x ≠ u → x ≠ v → Odd (demand p C x) → 2 ∣ φ x ∧ 0 < φ x ∧ φ x < 2 * P ∧ φ x ≠ P ∧
      (∀ y ∈ C, 2 * φ y ≠ φ x ∧ 2 * len s(φ y, φ (p y)) ≠ φ x) ∧ ∀ d ∈ Δ, 2 * d ≠ φ x ∧ 2 * (P - d) ≠ φ x) :
    ∃ (F : Finset (Fin n)) (φ' : Fin n → ℕ) (H' : Multiset ℕ), Disjoint C F ∧ (∀ x ∈ C, φ' x = φ x) ∧
      (∀ y ∈ F, ∃ x ∈ C, x ≠ u ∧ x ≠ v ∧ Odd (demand p C x) ∧ 2 * φ' y = φ x) ∧ State p u v (C ∪ F) P φ' Δ lab lg H' ∧
      (∀ x ∈ C, x ≠ u → x ≠ v → Even (demand p (C ∪ F) x)) ∧
      (∀ x ∈ C, demand p (C ∪ F) x ≤ demand p C x ∧ demand p C x ≤ demand p (C ∪ F) x + 1) ∧
      demand p (C ∪ F) u = demand p C u ∧ demand p (C ∪ F) v = demand p C v ∧ ∀ x ∈ F, demand p (C ∪ F) x = 0 := by
  classical
  let O := C.filter fun x => x ≠ u ∧ x ≠ v ∧ Odd (demand p C x)
  have hO : ∀ x ∈ O, x ∈ C ∧ x ≠ u ∧ x ≠ v ∧ Odd (demand p C x) := fun x hx => mem_filter.1 hx
  let W := O.image fun x => φ x / 2
  have mW : ∀ y, y ∈ W ↔ ∃ x ∈ O, 2 * y = φ x := fun y => by
    simp only [W, mem_image]
    refine ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, ?_⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, by omega⟩⟩
    obtain ⟨a1, a2, a3, a4⟩ := hO x hx
    have := (hh x a1 a2 a3 a4).1; omega
  have fact : ∀ y ∈ W, ∃ x ∈ O, 2 * y = φ x ∧ 0 < φ x ∧ φ x < 2 * P ∧ φ x ≠ P ∧
      (∀ y ∈ C, 2 * φ y ≠ φ x ∧ 2 * len s(φ y, φ (p y)) ≠ φ x) ∧ ∀ d ∈ Δ, 2 * d ≠ φ x ∧ 2 * (P - d) ≠ φ x := fun y hy => by
    obtain ⟨x, hx, e⟩ := (mW y).1 hy
    obtain ⟨a1, a2, a3, a4⟩ := hO x hx
    exact ⟨x, hx, e, (hh x a1 a2 a3 a4).2⟩
  have hfr : frees C φ W = W := filter_true_of_mem fun y hy z hz e => by
    obtain ⟨x, -, e', -, -, -, h1, -⟩ := fact y hy; exact (h1 z hz).1 (by rw [e, e'])
  have hnl : ∀ y ∈ W, y ∉ (C.erase v).val.map fun y => len s(φ y, φ (p y)) := fun y hy hm => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 hm
    obtain ⟨x, -, e', -, -, -, h1, -⟩ := fact y hy; exact (h1 z (mem_of_mem_erase (mem_def.2 hz))).2 (by rw [e, e'])
  have hdW : ∀ d ∈ Δ, d ∉ W ∧ P - d ∉ W := fun d hd => ⟨fun hy => by
    obtain ⟨x, -, e', -, -, -, -, h1⟩ := fact _ hy; exact (h1 d hd).1 e', fun hy => by
    obtain ⟨x, -, e', -, -, -, -, h1⟩ := fact _ hy; exact (h1 d hd).2 e'⟩
  have hl : ∀ d ∈ Δ, lab d ∉ W := fun d hd => by rcases h.hlab d hd with e | e <;> rw [e]; exacts [(hdW d hd).1, (hdW d hd).2]
  have hcard : ∀ x ∈ C, ((frees C φ W).filter fun y => 2 * y = φ x).card = if x ∈ O then 1 else 0 := fun x hx => by
    rw [hfr]
    split_ifs with hxO
    · rw [card_eq_one]
      obtain ⟨a1, a2, a3, a4⟩ := hO x hxO
      have a5 := (hh x a1 a2 a3 a4).1
      refine ⟨φ x / 2, ?_⟩
      ext y
      rw [mem_filter, mem_singleton, mW]
      exact ⟨fun ⟨_, e⟩ => by omega, fun e => ⟨⟨x, hxO, by omega⟩, by omega⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy e
      obtain ⟨x', hx', e'⟩ := (mW y).1 hy
      exact hxO (h.inj (hO x' hx').1 hx (e'.symm.trans e) ▸ hx')
  obtain ⟨F, φ', r1, r2, r3, r4, r5, r6, r7⟩ := h.fill W (fun y => 2 * y) (fun y hy => by
      obtain ⟨x, -, e, a1, a2, a3, -⟩ := fact y hy; omega) (by
      rw [hfr, filter_true_of_mem hnl]
      refine (Multiset.map_congr rfl fun y _ => ?_).trans (Multiset.map_id _)
      simp only [len_mk, id]; omega)
    (by rw [Multiset.filter_eq_nil.2 fun y hy hW => hnl y hW hy]; exact Multiset.nodup_zero)
    (fun d hd => ⟨⟨fun h1 => absurd h1 (hl d hd), fun h1 => by
      exfalso
      rcases h.hlg d hd with e | e | e
      · exact (hdW d hd).1 (e ▸ h1)
      · exact (hdW d hd).2 (e ▸ h1)
      · obtain ⟨x, -, e', -, a2, -⟩ := fact _ h1; omega⟩, fun _ => hdW d hd⟩)
    (fun y hy => by
      rw [hfr] at hy
      obtain ⟨x, hx, e⟩ := (mW y).1 hy; exact ⟨x, (hO x hx).1, e.symm⟩)
    (fun x hx => by
      rw [hcard x hx]
      split_ifs with hxO
      · exact (hO x hxO).2.2.2.pos
      · exact Nat.zero_le _)
  rw [filter_true_of_mem hl] at r5
  have r6' : ∀ x ∈ C, demand p (C ∪ F) x + (if x ∈ O then 1 else 0) = demand p C x := fun x hx => by rw [← hcard x hx]; exact r6 x hx
  refine ⟨F, φ', _, r1, r2, fun y hy => ?_, r5, fun x hx hu hv => ?_, fun x hx => ?_, ?_, ?_, r7⟩
  · obtain ⟨x, hx, e⟩ := (mW _).1 (r3 y hy)
    obtain ⟨a1, a2, a3, a4⟩ := hO x hx
    exact ⟨x, a1, a2, a3, a4, e⟩
  · have := r6' x hx
    split_ifs at this with hxO
    · have := (hO x hxO).2.2.2
      rw [Nat.odd_iff] at this; rw [Nat.even_iff]; omega
    · rw [add_zero] at this; rw [this, ← Nat.not_odd_iff_even]
      exact fun h1 => hxO (mem_filter.2 ⟨hx, hu, hv, h1⟩)
  · have := r6' x hx; split_ifs at this <;> omega
  · have := r6' u h.hu; rwa [if_neg fun hx => (hO u hx).2.1 rfl, add_zero] at this
  · have := r6' v h.hv; rwa [if_neg fun hx => (hO v hx).2.2.1 rfl, add_zero] at this

end LargeTrees.ManyLeaves
