import LargeTrees.Completion.Pools
/-!
D.3 §1, finite counts. A half-size inner box is enough for the probability
upper bounds. A central box of width ceil(n/20) works for the two lower bounds.
The signed deletion code adapts Dumas's Graceful/Pairs.lean, oriented, decode
and pair_bound, to six coordinates.
-/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
def small (n : ℕ) := (n+19)/20
def wide (n : ℕ) := (n+1)/2
def centralPoint (hn : 20 ≤ n) (j : Fin (small n)) : Fin n :=
  ⟨n/2+j.val, by have := j.isLt; unfold small at *; omega⟩
def widePoint (hn : 20 ≤ n) (j : Fin (wide n)) : Fin n :=
  ⟨n/4+j.val, by have := j.isLt; unfold wide at *; omega⟩
def dropAt {k : ℕ} (i : Fin (k+1)) (x : Fin (k+1) → Fin n) := x ∘ i.succAbove

def hits (f : Inside n → Fin n) (j : Fin n) :=
  (Omega n).filter fun x => f x = j

theorem centralPoint_mem (hn : 20 ≤ n) (j : Fin (small n)) : centralPoint hn j ∈ centralSet n := by
  have hj := j.isLt
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [centralPoint]
  unfold small at hj
  omega

theorem central_count (hn : 20 ≤ n) : small n ≤ (centralSet n).card := by
  have hi : Injective (centralPoint hn) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  simpa using card_le_card_of_injOn (s:=univ) _ (fun j _ => centralPoint_mem hn j) hi.injOn

theorem omega_count (hn : 20 ≤ n) : (wide n)^6 ≤ (Omega n).card := by
  let f := fun t : Fin 6 → Fin (wide n) => widePoint hn ∘ t
  have hi : Injective f := by
    intro a b h
    funext i
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (congrFun h i)))
  have hs (t : Fin 6 → Fin (wide n)) : f t ∈ Omega n := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i
    have h₁ := (t i.castSucc).isLt
    have h₂ := (t i.succ).isLt
    unfold wide at h₁ h₂
    simp only [f, comp_apply, widePoint, gap, RandomTree.Placement.length, RandomTree.distLabel]
    omega
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    card_le_card_of_injOn (s:=univ) f (fun t _ => hs t) hi.injOn

theorem omega_upper (n : ℕ) : (Omega n).card ≤ n^6 := by
  simpa only [Inside, Fintype.card_fun, Fintype.card_fin] using card_le_univ (Omega n)

theorem dropAt_eq {k : ℕ} {i : Fin (k+1)} {x y : Fin (k+1) → Fin n} (h : dropAt i x = dropAt i y) {j : Fin (k+1)} (hj : j ≠ i) : x j = y j := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrFun h t

theorem recover {k : ℕ} {i : Fin (k+1)} {x y : Fin (k+1) → Fin n} (h : dropAt i x = dropAt i y) (he : x i = y i) : x = y := by
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ he
  exact dropAt_eq h hj

theorem pos_upper (i : Fin 6) (j : Fin n) : (hits (fun x => x i) j).card ≤ n^5 := by
  have hi : Set.InjOn (dropAt (n:=n) i) ↑(hits (fun x => x i) j) := by
    intro x hx y hy h
    exact recover h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    card_le_card_of_injOn (dropAt i) (fun _ _ => mem_univ _) hi

theorem step_upper (i : Fin 6) (f : Inside n → Fin n) (hf : ∀ x y, dropAt i x = dropAt i y → f x = f y) (j : Fin n) :
    (hits (fun x => gap (f x) (x i)) j).card ≤ 2*n^5 := by
  let code := fun x : Inside n => (dropAt i x, decide (f x ≤ x i))
  have hi : Set.InjOn code ↑(hits (fun x => gap (f x) (x i)) j) := by
    intro x hx y hy h
    obtain ⟨he,ho⟩ := Prod.mk.inj h
    have hl := RandomTree.Placement.oriented
      (show gap (f x) (x i) = gap (f y) (y i) from
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) ho
    rw [hf x y he] at hl
    exact recover he (Fin.ext (by omega))
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool, Nat.mul_comm] using
    card_le_card_of_injOn code (fun _ _ => mem_univ _) hi

theorem end_upper (i : Fin 6) (a j : Fin n) : (hits (fun x => gap a (x i)) j).card ≤ 2*n^5 := step_upper i (fun _ => a) (fun _ _ _ => rfl) j

theorem mid_upper (i : Fin 5) (j : Fin n) : (hits (fun x => gap (x i.castSucc) (x i.succ)) j).card ≤ 2*n^5 := step_upper i.succ (fun x => x i.castSucc)
    (fun _ _ h => dropAt_eq h (by intro he; have := congrArg Fin.val he; simp at this)) j

theorem central_gap (hn : 20 ≤ n) (a : Fin n) (j : Fin (small n)) : 5*(gap a (centralPoint hn j)).val ≤ 4*n := by
  have h := (mem_filter.mp (centralPoint_mem hn j)).2
  change 5*((a.val:ℤ) - (centralPoint hn j).val).natAbs ≤ 4*n
  omega

theorem pos_lower (hn : 20 ≤ n) (j : Fin n) : (small n)^5 ≤ (hits (fun x => x 0) j).card := by
  let f := fun t : Fin 5 → Fin (small n) => Fin.cons (α:=fun _ => Fin n) j (centralPoint hn ∘ t)
  have hi : Injective f := by
    intro a b h
    funext i
    have hu := congrArg Fin.val (congrFun h i.succ)
    simp only [f, Fin.cons_succ, comp_apply, centralPoint] at hu
    exact Fin.ext (Nat.add_left_cancel hu)
  have hs (t : Fin 5 → Fin (small n)) : f t ∈ hits (fun x => x 0) j := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro i
    simp only [f, Fin.cons_succ, comp_apply]
    exact central_gap hn _ _
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    card_le_card_of_injOn (s:=univ) f (fun t _ => hs t) hi.injOn

theorem mid_lower (hn : 20 ≤ n) {j : Fin n} (hj : j ∈ lengthSet n) :
    (small n)^5 ≤ (hits (fun x => gap (x 0) (x 1)) j).card := by
  have hj' := (mem_filter.mp hj).2
  let a (u : Fin (small n)) : Fin n := ⟨u.val,by have := u.isLt; unfold small at *; omega⟩
  let b (u : Fin (small n)) : Fin n := ⟨u.val + j.val,by
    have := u.isLt; unfold small at *; omega⟩
  have he (u) : gap (a u) (b u) = j := by
    apply Fin.ext
    simp only [a,b,gap,RandomTree.Placement.length,RandomTree.distLabel]
    omega
  let f := fun t : Fin 5 → Fin (small n) =>
    Fin.cons (α:=fun _ => Fin n) (a (t 0)) (Fin.cons (α:=fun _ => Fin n) (b (t 0)) (fun i : Fin 4 => centralPoint hn (t i.succ)))
  have hi : Injective f := by
    intro t r h
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext (congrArg (@Fin.val n) (congrFun h 0))
    | succ k =>
      have hu := congrArg Fin.val (congrFun h k.succ.succ)
      simp only [f, Fin.cons_succ, centralPoint] at hu
      exact Fin.ext (Nat.add_left_cancel hu)
  have hs (t : Fin 5 → Fin (small n)) : f t ∈ hits (fun x => gap (x 0) (x 1)) j := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,he (t 0)⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change 5*(gap (a (t 0)) (b (t 0))).val ≤ 4*n
      rw [he]
      exact hj'.2
    | succ k =>
      simp only [f, Fin.cons_succ]
      exact central_gap hn _ _
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    card_le_card_of_injOn (s:=univ) f (fun t _ => hs t) hi.injOn

end LargeTrees.Completion
