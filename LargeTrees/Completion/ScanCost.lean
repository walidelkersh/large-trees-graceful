import LargeTrees.Completion.LineTests

/-! D.3 §3. A label determines its parameter. For distances,
one extra sign bit suffices as in Graceful/Pairs.oriented. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {D : Finset (Fin n)} {f : Fin n → Draw n} {I : Type}

def Light (D : Finset (Fin n)) (f : Fin n → Draw n) :=
  ∀ i, (D.filter fun x => f x = i).card ≤ 2

def scan (D : Finset (Fin n)) (S : Finset I) (F : I → Fin n → Draw n) : Scan n :=
  ⟨D,fun x => S.image fun i => F i x⟩

theorem light_of_sign (sign : Fin n → Bool)
    (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y → sign x = sign y → x = y) : Light D f := by
  intro i
  refine (card_code sign ?_).trans (by decide)
  intro x hx y hy he
  obtain ⟨hm,hi⟩ := mem_filter.mp hx
  obtain ⟨hm',hi'⟩ := mem_filter.mp hy
  exact h x hm y hm' (hi.trans hi'.symm) he

theorem light_of_inj (h : Set.InjOn f D) : Light D f := light_of_sign (fun _ => false) (fun _ hx _ hy he _ => h hx hy he)

theorem light_pos (D : Finset (Fin n)) : Light D (fun x => (false,x)) := light_of_inj (fun _ _ _ _ h => congrArg Prod.snd h)

theorem light_gap (D : Finset (Fin n)) (z : Fin n) : Light D (fun x => (true,gap z x)) := by
  apply light_of_sign (fun x => decide (z ≤ x))
  intro x _ y _ hh he
  have hg : gap z x = gap z y := congrArg Prod.snd hh
  have hi := RandomTree.Placement.oriented hg he
  exact Fin.ext (by omega)

theorem wide_scan (S : Finset I) (F : I → Fin n → Draw n)
    (hd : n ≤ 200*D.card) (hs : S.card ≤ 8) (h : ∀ i ∈ S, Light D (F i)) :
    Wide (scan D S F) := by
  refine ⟨hd,fun _ _ => card_image_le.trans (hs.trans (by decide)),?_⟩
  intro i
  let B := fun j => D.filter (fun x => F j x = i)
  have hB := card_biUnion_le_card_mul S B 2 (fun j hj => h j hj i)
  refine (card_le_card ?_).trans (hB.trans (Nat.mul_le_mul_right 2 hs))
  intro x hx
  obtain ⟨hm,hi⟩ := mem_filter.mp hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hm,he⟩⟩

theorem scan_mem {S : Finset I} (F : I → Fin n → Draw n) (x : Fin n) {i : I} (hi : i ∈ S) :
    F i x ∈ (scan D S F).asks x := mem_image.mpr ⟨i,hi,rfl⟩

theorem wide_tuple {k : ℕ} (F : Fin k → Fin n → Draw n) (hd : n ≤ 200*D.card)
    (hk : k ≤ 8) (h : ∀ i, Light D (F i)) :
    Wide (scan D univ F) := wide_scan _ F hd (by simpa using hk) (fun i _ => h i)

end LargeTrees.Completion
