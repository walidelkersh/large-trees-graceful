import LargeTrees.Completion.PairLists
import LargeTrees.Completion.TypePatterns

/-! D.3 §§2–4. Count typed rows by first choosing a pair in the
corresponding class. Also keep a supply of unused pairs for the
three-label and length switches. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def PairSupply (U : Finset (Slot n)) (a : ℝ) :=
  ∀ H : Bag n, H ≤ bag U → amount H ≤ 64 →
    Many (a*n) (fun p => FreeAt U H (pair p))

variable {U : Finset (Slot n)} {m : Mode} {t : Form} {a c κ : ℝ}
  {ω : Colouring n} {A : Finset (Pair n)}

theorem form_grade (t : Form) : grade (formPart t) = 2 := by cases t <;> rfl

theorem LargePairs.form_many (h : LargePairs U m κ) (ht : active m t) :
    Many (κ*n) (fun s => s ∈ U ∧ part s = formPart t) := by
  refine ⟨group U (formPart t),?_,fun _ hs => mem_filter.mp hs⟩
  change κ*n ≤ (profile U (formPart t):ℝ)
  cases t
  · exact h.1 (by cases m <;> simp_all [active,live])
  · exact h.1 (by cases m <;> simp_all [active,live])
  · exact h.2 (by cases m <;> simp_all [active,live])
  · exact h.2 (by cases m <;> simp_all [active,live])

theorem mode_has_form (m : Mode) : ∃ t, active m t := by
  cases m
  · exact ⟨.e0,rfl⟩
  · exact ⟨.e0,rfl⟩
  exact ⟨.o1,rfl⟩

theorem LargePairs.pair_supply (h : LargePairs U m κ) (ha : 2*a ≤ κ) (hb : 64 ≤ a*n) :
    PairSupply U a := by
  intro H hh hsize
  obtain ⟨X,_,rfl⟩ := extract_bag hh
  rw [amount_bag] at hsize
  obtain ⟨t,ht⟩ := mode_has_form m
  have hh' : a*n + (X.card:ℝ) ≤ κ*n := by
    have hx : (X.card:ℝ) ≤ 64 := by exact_mod_cast hsize
    linarith only [hx,hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]
  rw [← mul_one (a*n)]
  refine ((h.form_many ht).avoid X hh').fibre pair zero_le_one ?_
  rintro s ⟨⟨hs,he⟩,hx⟩
  obtain ⟨p,rfl⟩ := pair_of_grade (s:=s) (by rw [he,form_grade])
  exact Many.one (x:=p) ⟨rfl,hs,by simp [bag_apply,hx]⟩

theorem Fans.typed (hf : Fans (poolSlots ω A) a) (ha : 0 < a)
    (hA : IsPairing (initE ω) A) (hk : a ≤ κ) (hl : LargePairs (poolSlots ω A) m κ)
    (ht : active m t) :
    Many ((a*n)^7) (fun z => z ∈ typeRows (poolSlots ω A) t) := by
  have h₁ := (hl.form_many ht).weaken (mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg (α:=ℝ) n))
  refine h₁.step pairTag (k:=6) (by positivity) ?_
  rintro s ⟨hs,he⟩
  obtain ⟨p,rfl⟩ := pair_of_grade (s:=s) (by rw [he,form_grade])
  apply (hf.through ha hA hs (typeBits t (bit p.1))).map (fun x => (p,x))
  · exact fun _ _ _ _ hxy => congrArg Prod.snd hxy
  exact fun _ hx => ⟨rfl,mem_type_pattern he hx.1 hx.2⟩

theorem Fans.dense_types (hf : Fans (poolSlots ω A) a) (ha : 0 < a)
    (hA : IsPairing (initE ω) A) (hk : a ≤ κ) (hl : LargePairs (poolSlots ω A) m κ)
    (hc : c ≤ a^7) : DenseTypes (poolSlots ω A) m c := by
  intro t ht
  exact (power_count n hc).trans ((hf.typed ha hA hk hl ht).card _ (fun _ hx => hx))

end LargeTrees.Completion
