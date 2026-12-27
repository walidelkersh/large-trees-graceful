import LargeTrees.LongChains.Finish.FillHoles

/-!
# Classes 3/4: holes of the placed rows

`Holes.sub`: if only some of the holes are kept, the inner packets of the others belong to the known part.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- **Some of the holes.** -/
theorem Holes.sub {V 𝓛 I : Type} [Fintype V] [Fintype I] {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛} (h : Holes a b S u ed) (p : I → Prop) :
    Holes a b (univ.filter fun v => ¬ ∃ i, p i ∧ ∃ j : Fin 6, v = u i j.succ.castSucc) (fun i : {i // p i} => u i.1) (fun i => ed i.1) := by
  have mS {v : V} : v ∈ (univ.filter fun v => ¬ ∃ i, p i ∧ ∃ j : Fin 6, v = u i j.succ.castSucc) ↔ ¬ ∃ i, p i ∧ ∃ j : Fin 6, v = u i j.succ.castSucc := by rw [mem_filter]; exact and_iff_right (mem_univ _)
  have inS {v : V} (hv : v ∈ S) : v ∈ (univ.filter fun v => ¬ ∃ i, p i ∧ ∃ j : Fin 6, v = u i j.succ.castSucc) := mS.2 fun ⟨i, _, j, e⟩ => h.inner.mapsTo (Set.mem_univ (i, j)) (e ▸ hv)
  -- packets of a hole that is not kept
  have oth {i : I} (hi : ¬ p i) (k : Fin 8) : u i k ∈ (univ.filter fun v => ¬ ∃ i, p i ∧ ∃ j : Fin 6, v = u i j.succ.castSucc) := by
    refine Fin.cases (inS (h.first i)) (fun k => ?_) k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · exact inS (h.last i)
    · refine mS.2 fun ⟨i', hi', j, e⟩ => hi ?_
      have := h.inner.injOn (Set.mem_univ (i, k)) (Set.mem_univ (i', j)) (by show u i k.succ.castSucc = _; rw [← e, Fin.succ_castSucc])
      rw [(Prod.mk.inj this).1]; exact hi'
  refine ⟨fun i j => h.ends i.1 j, fun i => inS (h.first i.1), fun i => inS (h.last i.1), fun x x' e => ?_, ⟨fun z _ => fun h1 => mS.1 h1 ⟨z.1.1, z.1.2, z.2, rfl⟩, fun z _ z' _ e => ?_, fun v hv => ?_⟩, ⟨fun z _ => fun h1 => ?_, fun z _ z' _ e => ?_, fun l hl => ?_⟩⟩
  · have := h.einj (a₁ := (x.1.1, x.2)) (a₂ := (x'.1.1, x'.2)) e
    exact Prod.ext (Subtype.ext (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · have := h.inner.injOn (Set.mem_univ (z.1.1, z.2)) (Set.mem_univ (z'.1.1, z'.2)) e
    exact Prod.ext (Subtype.ext (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · have := mt mS.2 hv
    rw [not_not] at this
    obtain ⟨i, hi, j, rfl⟩ := this
    exact ⟨(⟨i, hi⟩, j), Set.mem_univ _, rfl⟩
  · obtain ⟨⟨i, hi⟩, j⟩ := z
    -- one end of the link is an inner packet
    have h2 : ∃ k : Fin 6, u i k.succ.castSucc = u i j.castSucc ∨ u i k.succ.castSucc = u i j.succ := by
      refine Fin.cases ⟨0, .inr rfl⟩ (fun k => ⟨k, .inl rfl⟩) j
    obtain ⟨k, h2⟩ := h2
    have h3 : u i k.succ.castSucc ∈ (univ.filter fun v => ¬ ∃ i, p i ∧ ∃ j : Fin 6, v = u i j.succ.castSucc) := by
      rcases h.ends i j with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h2 with h2 | h2 <;> rw [h2]
      · exact h1.1 _ e1
      · rw [← e2]; exact h1.2
      · rw [← e2]; exact h1.2
      · exact h1.1 _ e1
    exact mS.1 h3 ⟨i, hi, k, rfl⟩
  · have := h.links.injOn (Set.mem_univ (z.1.1, z.2)) (Set.mem_univ (z'.1.1, z'.2)) e
    exact Prod.ext (Subtype.ext (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · obtain ⟨⟨i, j⟩, -, rfl⟩ := h.links.surjOn (show l ∈ {l | ¬ Ins a b S l} from fun h1 => hl ⟨fun v hv => inS (h1.1 v hv), inS h1.2⟩)
    by_cases hi : p i
    · exact ⟨(⟨i, hi⟩, j), Set.mem_univ _, rfl⟩
    · refine absurd ?_ hl
      dsimp only
      rcases h.ends i j with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨fun v hv => Sum.inr.inj (e1.symm.trans hv) ▸ oth hi _, e2 ▸ oth hi _⟩
      · exact ⟨fun v hv => Sum.inr.inj (e1.symm.trans hv) ▸ oth hi _, e2 ▸ oth hi _⟩

end LargeTrees.LongChains
