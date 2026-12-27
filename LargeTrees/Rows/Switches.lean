import LargeTrees.Rows.Tiling

/-!
# Rows: the two switches

`Lists and switches` in `completion.tex`. Two objects `s, t` of one label part and parity are
exchanged through a pivot `u` of that part and the two midpoints; two lengths through a common
parent `a` and a label switch between `a + s` and `a + t`.
-/

noncomputable section

namespace LargeTrees.Rows

variable {S : Type} [DecidableEq S] {O : Obj S}

/-- `x` and `m` lie in different label parts, `d` is a length, and `d` is their distance. -/
def Obj.Pair (O : Obj S) (x m d : S) : Prop :=
  O.part d = 2 ∧ ((O.part x = 0 ∧ O.part m = 1) ∨ (O.part x = 1 ∧ O.part m = 0)) ∧
    ((O.val x : ℤ) - O.val m).natAbs = O.val d

omit [DecidableEq S] in
theorem Obj.Pair.mem {x m d : S} (h : O.Pair x m d) : ({x} + {m} + {d} : Multiset S) ∈ O.T := by
  obtain ⟨hd, ⟨hx, hm⟩ | ⟨hx, hm⟩, hv⟩ := h
  · exact Obj.IsRow.mem ⟨hx, hm, hd, hv⟩
  · have h1 : O.IsRow m x d := ⟨hm, hx, hd, by omega⟩
    have h2 : ({x} + {m} + {d} : Multiset S) = {m} + {x} + {d} := by abel
    rw [h2]
    exact h1.mem

/-- Pivot data for exchanging `s` and `t`: `m₁, m₂` are the midpoints of `s, u` and `t, u`. -/
structure Obj.Pivot (O : Obj S) (s t u m₁ d₁ m₂ d₂ : S) : Prop where
  part_s : O.part s = O.part u
  part_t : O.part t = O.part u
  parts : (O.part u = 0 ∧ O.part m₁ = 1 ∧ O.part m₂ = 1) ∨
    (O.part u = 1 ∧ O.part m₁ = 0 ∧ O.part m₂ = 0)
  len₁ : O.part d₁ = 2
  len₂ : O.part d₂ = 2
  mid₁ : 2 * O.val m₁ = O.val s + O.val u
  mid₂ : 2 * O.val m₂ = O.val t + O.val u
  half₁ : 2 * O.val d₁ = ((O.val s : ℤ) - O.val u).natAbs
  half₂ : 2 * O.val d₂ = ((O.val t : ℤ) - O.val u).natAbs

omit [DecidableEq S] in
/-- **Label switch**, five objects. -/
theorem Obj.Pivot.switch {s t u m₁ d₁ m₂ d₂ : S} (h : O.Pivot s t u m₁ d₁ m₂ d₂) :
    ({u} + {m₁} + {d₁} + {m₂} + {d₂}) + {s} ∈ O.T ∧
      ({u} + {m₁} + {d₁} + {m₂} + {d₂}) + {t} ∈ O.T := by
  obtain ⟨hs, ht, hp, l1, l2, m1, m2, h1, h2⟩ := h
  have p1 : O.Pair s m₁ d₁ := ⟨l1, by rw [hs]; tauto, by omega⟩
  have p2 : O.Pair u m₂ d₂ := ⟨l2, by tauto, by omega⟩
  have p3 : O.Pair t m₂ d₂ := ⟨l2, by rw [ht]; tauto, by omega⟩
  have p4 : O.Pair u m₁ d₁ := ⟨l1, by tauto, by omega⟩
  constructor
  · convert O.T.add_mem p1.mem p2.mem using 1
    abel
  · convert O.T.add_mem p3.mem p4.mem using 1
    abel

omit [DecidableEq S] in
/-- **Length switch**: a parent `a` with labels `y₁, y₂` at distances `s, t`, and a label switch
`K` between `y₁` and `y₂`. -/
theorem length_switch {s t a y₁ y₂ : S} {K : Multiset S} (h1 : O.IsRow a y₁ s)
    (h2 : O.IsRow a y₂ t) (hK : K + {y₁} ∈ O.T ∧ K + {y₂} ∈ O.T) :
    ({a} + {y₁} + {y₂} + K) + {s} ∈ O.T ∧ ({a} + {y₁} + {y₂} + K) + {t} ∈ O.T := by
  constructor
  · convert O.T.add_mem h1.mem hK.2 using 1
    abel
  · convert O.T.add_mem h2.mem hK.1 using 1
    abel

end LargeTrees.Rows
