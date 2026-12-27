import LargeTrees.Completion.Capacity
import LargeTrees.Completion.Layers

/-! D.3 §3. A partial switch leaves zero, one or two unused objects
in each state. Trading those objects in the preceding class makes
it an integral switch. Stable prices make their charges cancel without
that extra trade. The two arguments share the same pair of paths. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def Patch (U : Finset (Slot n)) (k l : ℕ) (s t : Slot n)
    (x y : Row n) (A : Bag n) :=
  A + unitSlot s + unitSlot t ≤ bag U ∧
  ∃ d e : Fin l → Slot n,
    A + unitSlot s = pathBag x.1 x.2 + extras d ∧
    A + unitSlot t = pathBag y.1 y.2 + extras e ∧
    ∀ i, part (d i) = part (e i) ∧ grade (part (d i)) + 1 = k ∧ d i ≠ e i

def Exchange (U : Finset (Slot n)) (m k b : ℕ) :=
  ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) = k → s ≠ t →
    Make U m b (fun H => Switch H s t)

variable {U V : Finset (Slot n)} {m k l b : ℕ} {x y : Row n}
  {A B : Bag n} {s t u : Slot n} {p : Price n}

theorem Patch.mono (h : Patch U k l s t x y A) (hv : U ⊆ V) : Patch V k l s t x y A := ⟨h.1.trans (bag_mono hv),h.2⟩

theorem Patch.size (h : Patch U k l s t x y A) : amount A = 13+l := by
  obtain ⟨d,e,hx,_,_⟩ := h.2
  have h' := congrArg amount hx
  rw [amount_add,amount_unit,amount_add,amount_path x,amount_extras] at h'
  omega

theorem Patch.legal (h : Patch U k l s t x y A) : x ∈ paths U ∧ y ∈ paths U := by
  obtain ⟨h,d,e,hx,hy,_⟩ := h
  rw [mem_paths_iff,mem_paths_iff]
  constructor
  · rw [hx] at h
    exact le_trans le_self_add (le_trans le_self_add h)
  rw [add_right_comm,hy] at h
  exact le_trans le_self_add (le_trans le_self_add h)

theorem extra_mem {d : Fin l → Slot n} (h : A + unitSlot s + unitSlot t ≤ bag U)
    (he : A + unitSlot s = B + extras d) (i : Fin l) : d i ∈ U := by
  rw [he] at h
  exact (unit_le_bag _).mp ((unit_le_extras d i).trans
    (le_trans le_add_self (le_trans le_self_add h)))

theorem Patch.prices (h : Patch U k l s t x y A) (hp : Stable U k p) :
    charge p (face x) - charge p (face y) = p s - p t := by
  obtain ⟨hx',hy'⟩ := h.legal
  obtain ⟨h,d,e,hx,hy,hm⟩ := h
  have hh : (∑ i, p (d i)) = ∑ i, p (e i) := by
    refine sum_congr rfl fun i _ => hp _ (extra_mem h hx i) _
      (extra_mem (by rw [add_right_comm]; exact h) hy i) (hm i).1 ?_
    exact (hm i).2.1 ▸ Nat.lt_succ_self _
  have hv := congrArg (worth p) hx
  have hw := congrArg (worth p) hy
  rw [← face_bag x (mem_filter.mp hx').2.2,worth_add,worth_add,worth_bag,
    worth_unit,worth_extras,hh] at hv
  rw [← face_bag y (mem_filter.mp hy').2.2,worth_add,worth_add,worth_bag,
    worth_unit,worth_extras] at hw
  linarith only [hv,hw]

theorem make_trade {d e : Fin l → Slot n}
    (h : ∀ i, Make U m b (fun H => Switch H (d i) (e i))) :
    Make U m (l*b) (fun H => Trade H (extras d) (extras e)) := by
  have ht := make_uniform univ (fun i H => Switch H (d i) (e i)) (fun i _ => h i)
  rw [card_univ,Fintype.card_fin] at ht
  apply ht.map
  rintro _ ⟨f,hf,rfl⟩
  unfold Trade extras
  rw [← sum_add_distrib,← sum_add_distrib]
  exact ⟨Tiled.sum (fun i hi => (hf i hi).1),Tiled.sum (fun i hi => (hf i hi).2)⟩

theorem Patch.finish (h : Patch U k l s t x y A) (he : ∀ j, j+1 = k → Exchange U m j b) :
    Make U m (l*b) (fun H => Switch (A+H) s t) := by
  obtain ⟨h,d,e,hx,hy,hm⟩ := h
  have hd (i) : Make U m b (fun H => Switch H (d i) (e i)) :=
    he _ (hm i).2.1 _ (extra_mem h hx i) _
      (extra_mem (by rw [add_right_comm]; exact h) hy i) (hm i).1 rfl (hm i).2.2
  apply (make_trade hd).map
  intro H hh
  constructor
  · rw [add_right_comm,hx,add_assoc,add_comm (extras d)]
    exact (Tiled.path _ _).add hh.1
  rw [add_right_comm,hy,add_assoc,add_comm (extras e)]
  exact (Tiled.path _ _).add hh.2

end LargeTrees.Completion
