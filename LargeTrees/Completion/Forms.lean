import Mathlib.Tactic.FinCases
import LargeTrees.Completion.Pins

/-! D.3 §2. Integer forms on the eight actual vertices. The first
free-coordinate calculation generalizes the signed recovery argument
of Dumas Graceful/Pairs.oriented. We use the left vertex as pivot
for a pinned internal increment. End increments are handled by
pinning their neighbouring label and restoring the two tests. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
variable {n : ℕ}

inductive Focus
  | all
  | label (i : Fin 6)
  | inner (e : Fin 5)
  deriving Fintype, DecidableEq

def dim : Focus → ℕ
  | .all => 6
  | _ => 5

def centre : Focus → Fin 6
  | .all => 0
  | .label i => i
  | .inner e => e.castSucc

def datum (x : Inside n) : Focus → Fin n
  | .all => x 0
  | .label i => x i
  | .inner e => gap (x e.castSucc) (x e.succ)

def window (f : Focus) (a : Fin n) (x : Inside n) := f = .all ∨ datum x f = a

def sane (p : Pair n) (a : Fin n) : Focus → Prop
  | .all => True
  | .label _ => a ≠ p.1 ∧ a ≠ p.2
  | .inner _ => 0 < a.val

abbrev Line := Fin 8 → ℤ
def point (j : Fin 8) : Line := fun i => if i = j then 1 else 0
def coord (i : Fin 6) := i.castSucc.succ
def step (e : Fin 7) := point e.castSucc - point e.succ
def form : Pin → Line
  | .inl i => point (coord i)
  | .inr e => step e
def binding : Focus → Line
  | .all => 0
  | .label i => point (coord i)
  | .inner e => step e.castSucc.succ

def onRow (p : Pair n) (x : Inside n) (L : Line) : ℤ :=
  ∑ i, L i * (vertices p x i).val

def reduceLine (f : Focus) (L : Line) : Line :=
  fun i => L i - L (coord (centre f)) * binding f i

abbrev FreeRank (f : Focus) (L : Line) :=
  ∃ j : Fin 6, reduceLine f L (coord j) ≠ 0

def pinNumber (p : Pair n) (x : Inside n) : Pin → Fin n
  | .inl i => x i
  | .inr e => edge p x e

variable {p : Pair n} {x y : Inside n} {a : Fin n}
  {f : Focus} {L : Line} {j : Fin 6}

theorem on_point (p : Pair n) (x : Inside n) (k : Fin 8) :
    onRow p x (point k) = (vertices p x k).val := by simp [onRow,point,ite_mul]

theorem on_sub (p : Pair n) (x : Inside n) (L R : Line) :
    onRow p x (L-R) = onRow p x L - onRow p x R := by simp only [onRow,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem on_add (p : Pair n) (x : Inside n) (L R : Line) :
    onRow p x (L+R) = onRow p x L + onRow p x R := by simp only [onRow,Pi.add_apply,add_mul,sum_add_distrib]

theorem on_reduce (p : Pair n) (x : Inside n) (f : Focus) (L : Line) :
    onRow p x (reduceLine f L) = onRow p x L -
      L (coord (centre f)) * onRow p x (binding f) := by simp only [onRow,reduceLine,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

theorem on_step (p : Pair n) (x : Inside n) (e : Fin 7) :
    onRow p x (step e) = (vertices p x e.castSucc).val - (vertices p x e.succ).val := by rw [step,on_sub,on_point,on_point]

theorem abs_gap (a b : Fin n) : ((a.val:ℤ)-b.val).natAbs = (gap a b).val := rfl

theorem on_form (p : Pair n) (x : Inside n) (r : Pin) :
    (onRow p x (form r)).natAbs = (pinNumber p x r).val := by
  cases r with
  | inl i => simp [form,pinNumber,on_point,coord,vertices_inside]
  | inr e => rw [form,pinNumber,on_step,abs_gap];rfl

theorem bind_label (p : Pair n) (x : Inside n) (i : Fin 6) :
    onRow p x (binding (.label i)) = (x i).val := by rw [binding,on_point,coord,vertices_inside]

theorem bind_inner (p : Pair n) (x : Inside n) (e : Fin 5) :
    onRow p x (binding (.inner e)) = (x e.castSucc).val - ((x e.succ).val:ℤ) := by
  rw [binding,on_step]
  have h₁ : e.castSucc.succ.castSucc = coord e.castSucc := by ext;simp [coord]
  have h₂ : e.castSucc.succ.succ = coord e.succ := by ext;simp [coord]
  rw [h₁,h₂,coord,coord,vertices_inside,vertices_inside]

theorem bind_value (p : Pair n) (x : Inside n) (f : Focus) :
    (onRow p x (binding f)).natAbs = if f = .all then 0 else (datum x f).val := by
  cases f with
  | all => simp [binding,onRow]
  | label i => simp [bind_label,datum]
  | inner e => simp [bind_inner,abs_gap,datum]

theorem bind_sign (hx : window f a x) (hy : window f a y)
    (he : decide (0 ≤ onRow p x (binding f)) = decide (0 ≤ onRow p y (binding f))) :
    onRow p x (binding f) = onRow p y (binding f) := by
  have h : (onRow p x (binding f)).natAbs = (onRow p y (binding f)).natAbs := by
    rw [bind_value,bind_value]
    by_cases hf : f = .all
    · simp [hf]
    rw [hx.resolve_left hf,hy.resolve_left hf]
  by_cases hx' : 0 ≤ onRow p x (binding f) <;> simp [hx'] at he <;> omega

theorem on_recover {L : Line} (hz : L (coord j) ≠ 0)
    (he : onRow p x L = onRow p y L)
    (hh : ∀ i, i ≠ j → L (coord i) ≠ 0 → x i = y i) : x j = y j := by
  let d := fun i : Fin 8 => L i * (vertices p x i).val - L i * (vertices p y i).val
  have hsum : ∑ i, d i = 0 := by
    unfold d
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr he
  rw [sum_eq_single_of_mem (coord j) (mem_univ _) ?_] at hsum
  · unfold d at hsum
    rw [← mul_sub,coord,vertices_inside,vertices_inside] at hsum
    have := (mul_eq_zero.mp hsum).resolve_left hz
    exact Fin.ext (by omega)
  intro k _ hk
  by_cases hl : L k = 0
  · simp [d,hl]
  have hm : vertices p x k = vertices p y k := by
    apply vertices_agree (z:=(p,x)) (w:=(p,y)) rfl
    intro i hi
    have hki : k = coord i := by ext;simp [coord];exact hi
    exact hh i (by rintro rfl;exact hk hki) (by rw [← hki];exact hl)
  simp [d,hm]

theorem binding_pivot (h : f ≠ .all) : binding f (coord (centre f)) = 1 := by
  cases f with
  | all => contradiction
  | label i => simp [binding,centre,point]
  | inner e => fin_cases e <;> decide

theorem reduced_pivot (h : f ≠ .all) (L : Line) : reduceLine f L (coord (centre f)) = 0 := by simp [reduceLine,binding_pivot h]

end LargeTrees.Completion
