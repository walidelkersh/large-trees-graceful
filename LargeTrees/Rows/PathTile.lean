import LargeTrees.Rows.Paths
import LargeTrees.Rows.Tiling

/-!
# Rows with repeated parents: path gadgets and the absorber

Objects are copies `pc c` with a centre `u c`, labels `lb y` and lengths `ln d`. The inside of a path from `s` to `t` is
tiled together with either end (`inside_start`, `inside_end`). `absorb`: any typed triple `t₀, t₁, t₂` is absorbed by one
copy `a`, one length `d₀`, the labels `t₀ ± d₀`, `a ± d₀`, `a ± t₂` and two paths.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ}

abbrev Md (C : Type) (m : ℕ) := C ⊕ Fin (m+1) ⊕ Fin (m+1)
def pc (c : C) : Md C m := .inl c
def lb (y : Fin (m+1)) : Md C m := .inr (.inl y)
def ln (d : Fin (m+1)) : Md C m := .inr (.inr d)

/-- Rows on copies, labels and lengths. -/
def med (u : C → Fin (m+1)) : Obj (Md C m) where
  part := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)
  val := Sum.elim (fun c => (u c).val) (Sum.elim Fin.val Fin.val)

/-- Distance as a length. -/
def dst (x a : Fin (m+1)) : Fin (m+1) := ⟨((a.val : ℤ) - x.val).natAbs, by omega⟩

variable {u : C → Fin (m+1)}

omit [Fintype C] in
theorem med_row {c : C} {y d : Fin (m+1)} (h : ((u c).val : ℤ) - y.val = d.val ∨ (y.val : ℤ) - (u c).val = d.val) :
    ({pc c} + {lb y} + {ln d} : Multiset (Md C m)) ∈ (med u).T :=
  Obj.IsRow.mem ⟨rfl, rfl, rfl, by
    show (((u c).val : ℤ) - y.val).natAbs = d.val
    omega⟩

/-- The inside of a path: its copies, its lengths, and the labels between the ends. -/
def ins (u : C → Fin (m+1)) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : Multiset (Md C m) :=
  ∑ j : Fin l, ({pc (e j)} + {ln (dst (lab u s e j) (u (e j)))}) + ∑ j ∈ Ico 1 l, {lb (lab u s e j)}

omit [Fintype C] in
theorem inside_start {s : Fin (m+1)} {l : ℕ} (hl : 0 < l) (e : Fin l → C) : ins u s e + {lb s} ∈ (med u).T := by
  have h : ins u s e + {lb s} = ∑ j : Fin l, ({pc (e j)} + {lb (lab u s e j)} + {ln (dst (lab u s e j) (u (e j)))}) := by
    simp only [ins, sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun j => ({lb (lab u s e j)} : Multiset (Md C m))) l, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hl]
    simp only [lab]
    abel
  rw [h]
  exact AddSubmonoid.sum_mem _ fun j _ => med_row (by simp only [dst]; omega)

omit [Fintype C] in
theorem inside_end {s : Fin (m+1)} {l : ℕ} (hl : 0 < l) (e : Fin l → C) (ho : ∀ j : Fin l, ok (lab u s e j) (u (e j))) :
    ins u s e + {lb (lab u s e l)} ∈ (med u).T := by
  have h0 : ∑ j ∈ range l, ({lb (lab u s e (j+1))} : Multiset (Md C m)) = ∑ j ∈ Ico 1 (l+1), {lb (lab u s e j)} := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun j _ => by rw [add_comm]
  have h : ins u s e + {lb (lab u s e l)} =
      ∑ j : Fin l, ({pc (e j)} + {lb (lab u s e (j+1))} + {ln (dst (lab u s e j) (u (e j)))}) := by
    simp only [ins, sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun j => ({lb (lab u s e (j+1))} : Multiset (Md C m))) l,
      h0, sum_Ico_succ_top hl]
    abel
  rw [h]
  refine AddSubmonoid.sum_mem _ fun j _ => med_row ?_
  have h1 : lab u s e (j+1) = nxt (lab u s e j) (u (e j)) := by simp only [lab, dif_pos j.2]
  have h2 := (nxt_iff (y:=lab u s e (j+1))).1 ⟨ho j, h1.symm⟩
  simp only [dst]
  omega

omit [Fintype C] in
/-- **Absorber of a triple.** -/
theorem absorb {t₀ a : C} {t₁ t₂ d₀ x₀ w x₂ : Fin (m+1)} {A B : Multiset (Md C m)}
    (h0 : ((u t₀).val : ℤ) - x₀.val = d₀.val ∨ (x₀.val : ℤ) - (u t₀).val = d₀.val)
    (h1 : ((u a).val : ℤ) - w.val = d₀.val ∨ (w.val : ℤ) - (u a).val = d₀.val)
    (h2 : ((u a).val : ℤ) - x₂.val = t₂.val ∨ (x₂.val : ℤ) - (u a).val = t₂.val)
    (hA : A + {lb t₁} ∈ (med u).T) (hA' : A + {lb x₀} ∈ (med u).T)
    (hB : B + {lb w} ∈ (med u).T) (hB' : B + {lb x₂} ∈ (med u).T) :
    A + B + ({pc a} + {ln d₀} + {lb x₀} + {lb w} + {lb x₂}) ∈ (med u).T ∧
      A + B + ({pc a} + {ln d₀} + {lb x₀} + {lb w} + {lb x₂}) + ({pc t₀} + {lb t₁} + {ln t₂}) ∈ (med u).T := by
  constructor
  · convert add_mem (add_mem hA' hB') (med_row h1) using 1
    abel
  · convert add_mem (add_mem hA hB) (add_mem (med_row h0) (med_row h2)) using 1
    abel

end LargeTrees.Rows
