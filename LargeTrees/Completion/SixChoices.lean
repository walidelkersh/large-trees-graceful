import LargeTrees.Completion.Fans

/-! D.3 §§2–3. Six sequential choices, with one or two endpoint
labels at each end. A single estimate therefore serves both type
counts and endpoint-pair switches. The decomposition extends the
slot computation of Graceful/PathFamily.lean. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def sideBag (S : Finset (Fin n)) (x : Fin n) : Bag n :=
  ∑ z ∈ S, unitSlot (diff (gap z x))

def stripBag (L R : Finset (Fin n)) (x : Inside n) :=
  middle x + sideBag L (x 0) + sideBag R (x 5)

variable {a : ℝ} {H : Bag n} {L R : Finset (Fin n)} {U : Finset (Slot n)}

theorem strip_assemble (H : Bag n) (L R : Finset (Fin n)) (b c d e f g : Fin n) (hf : f ∉ R) :
    H + fan b L + fan c {b} + fan d {c} + fan e {d} + fan f {e} + fan g (insert f R) =
      H + stripBag L R ![b,c,d,e,f,g] := by
  simp only [fan,sum_insert hf,sum_singleton,stripBag,sideBag,middle,
    Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
  change _ = H + ((unitSlot (pos b) + (unitSlot (pos c) + (unitSlot (pos d) +
    (unitSlot (pos e) + (unitSlot (pos f) + unitSlot (pos g)))))) +
    (unitSlot (diff (gap b c)) + (unitSlot (diff (gap c d)) +
    (unitSlot (diff (gap d e)) + (unitSlot (diff (gap e f)) + unitSlot (diff (gap f g)))))) +
    (∑ z ∈ L, unitSlot (diff (gap z b))) + (∑ z ∈ R, unitSlot (diff (gap z g))))
  ac_rfl

theorem Fans.six (hs : Fans U a) (ha : 0 < a) (hh : H ≤ bag U) (hb : amount H ≤ 4)
    (hl : L.card ≤ 2) (hr : R.card ≤ 2) (hd : ∀ z ∈ R, pos z ∉ U) (v : Fin 6 → Fin 2) :
    Many ((a*n)^6) (fun x : Inside n => (∀ i, bit (x i) = v i) ∧ H + stripBag L R x ≤ bag U) := by
  have hpos : 0 ≤ a*n := by positivity
  refine (hs _ L (v 0) hh
    (by omega) (by omega)).step (k:=5) (fun x : Inside n => x 0) hpos ?_
  rintro b ⟨_,h₀,_,hb'⟩
  refine (hs _ {b} (v 1) hb'
    (by simp [amount_add,fan_amount]; omega) (by simp)).step (k:=4) (fun x : Inside n => x 1) hpos ?_
  rintro c ⟨_,hc,_,hc'⟩
  refine (hs _ {c} (v 2) hc'
    (by simp [amount_add,fan_amount]; omega) (by simp)).step (k:=3) (fun x : Inside n => x 2) hpos ?_
  rintro d ⟨_,h₂,_,hd'⟩
  refine (hs _ {d} (v 3) hd'
    (by simp [amount_add,fan_amount]; omega) (by simp)).step (k:=2) (fun x : Inside n => x 3) hpos ?_
  rintro e ⟨_,he,_,he'⟩
  refine (hs _ {e} (v 4) he'
    (by simp [amount_add,fan_amount]; omega) (by simp)).step (k:=1) (fun x : Inside n => x 4) hpos ?_
  rintro f ⟨_,hf,hfree,hf'⟩
  refine (hs _ (insert f R) (v 5) hf'
    (by simp [amount_add,fan_amount]; omega) ((card_insert_le f R).trans (by omega))).step (k:=0) (fun x : Inside n => x 5) hpos ?_
  rintro g ⟨_,hg,_,hg'⟩
  rw [pow_zero]
  refine Many.one (x:=![b,c,d,e,f,g]) ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i
    fin_cases i
    · exact h₀
    · exact hc
    · exact h₂
    · exact he
    · exact hf
    · exact hg
  rw [← strip_assemble H L R b c d e f g (fun hm => hd f hm hfree.1)]
  exact hg'

theorem strip_one (p : Pair n) (x : Inside n) :
    stripBag {p.1} {p.2} x = middle x + ends p x := by
  simp only [stripBag,sideBag,ends,sum_singleton,gap_symm p.2 (x 5),add_assoc]

theorem strip_two {p r : Pair n} (h₁ : p.1 ≠ r.1) (h₂ : p.2 ≠ r.2) (x : Inside n) :
    stripBag {p.1,r.1} {p.2,r.2} x = middle x + ends p x + ends r x := by
  simp only [stripBag,sideBag,ends,sum_insert (show p.1 ∉ ({r.1} : Finset _) by simpa using h₁),
    sum_insert (show p.2 ∉ ({r.2} : Finset _) by simpa using h₂),sum_singleton,
    gap_symm p.2 (x 5),gap_symm r.2 (x 5)]
  ac_rfl

end LargeTrees.Completion
