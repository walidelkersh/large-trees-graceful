import LargeTrees.Completion.Codegree
import LargeTrees.Completion.Forms

/-! D.3 §2. Two signs and all coordinates except pivots determine
the entire tuple. Specialization of the signed coding idea in
Graceful/Pairs.decode and Graceful/Pairs.pair_bound. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def retained (f : Focus) (j : Fin 6) : Finset (Fin 6) :=
  if f = .all then {j}ᶜ else {centre f,j}ᶜ

variable {p : Pair n} {x y : Inside n} {a : Fin n} {b : ℕ}
  {f : Focus} {L : Line} {j : Fin 6} {S : Finset (Inside n)}

theorem retained_size (h : reduceLine f L (coord j) ≠ 0) :
    (retained f j).card = dim f - 1 := by
  unfold retained
  split
  next he => subst f; rw [card_compl,card_singleton]; rfl
  next he =>
    have hne : centre f ≠ j := by rintro rfl; exact h (reduced_pivot he _)
    rw [card_compl,card_pair hne]
    cases f <;> first | contradiction | rfl

theorem recover_binding (h : onRow p x (binding f) = onRow p y (binding f))
    (he : ∀ i, i ≠ centre f ∨ f = .all → x i = y i) : x = y := by
  funext i
  by_cases h' : i ≠ centre f ∨ f = .all
  · exact he _ h'
  push_neg at h'
  rw [h'.1]
  exact on_recover (by rw [binding_pivot h'.2];decide) h
    (fun j hj _ => he j (Or.inl hj))

theorem recover_reduced (h : reduceLine f L (coord j) ≠ 0)
    (hf : onRow p x (binding f) = onRow p y (binding f))
    (hl : onRow p x L = onRow p y L)
    (he : ∀ i ∈ retained f j, x i = y i) : x = y := by
  have hr : onRow p x (reduceLine f L) = onRow p y (reduceLine f L) := by
    rw [on_reduce,on_reduce,hf,hl]
  have hj := on_recover h hr (by
    intro i hi hc
    apply he
    by_cases h' : f = .all
    · simp [retained,h',hi]
    have hne : i ≠ centre f := by rintro rfl; exact hc (reduced_pivot h' _)
    simp [retained,h',hi,hne])
  apply recover_binding hf
  intro i hi
  by_cases hh : i = j
  · rw [hh]; exact hj
  apply he
  by_cases h' : f = .all
  · simp [retained,h',hh]
  simp [retained,h',hh,hi.resolve_right h']

theorem rank_bound (p : Pair n) (h : FreeRank f L)
    (hs : ∀ x ∈ S, window f a x ∧ (onRow p x L).natAbs = b) :
    S.card ≤ 4*n^(dim f - 1) := by
  obtain ⟨j,hj⟩ := h
  let code := fun x : Inside n =>
    (decide (0 ≤ onRow p x (binding f)),decide (0 ≤ onRow p x L),
      fun i : ↥(retained f j) => x i)
  have hi : Set.InjOn code S := by
    intro x hx y hy he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    obtain ⟨hl,hv⟩ := Prod.mk.inj hb
    apply recover_reduced hj (bind_sign (hs _ hx).1 (hs _ hy).1 ha) _ (fun i hm =>
      congrFun hv ⟨i,hm⟩)
    have hh := (hs _ hx).2.trans (hs _ hy).2.symm
    by_cases hx' : 0 ≤ onRow p x L <;> simp [hx'] at hl <;> omega
  apply (card_code code hi).trans
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe,retained_size hj]
  exact le_of_eq (by ring)

theorem zero_bound (p : Pair n) (h : FreeRank f L)
    (hs : ∀ x ∈ S, window f a x ∧ onRow p x L = 0) :
    S.card ≤ 4*n^(dim f - 1) := rank_bound (a:=a) (b:=0) p h fun x hx =>
    ⟨(hs _ hx).1,by rw [(hs _ hx).2];rfl⟩

theorem test_bound {r : Pin} (p : Pair n) (h : FreeRank f (form r))
    (hs : ∀ x ∈ S, window f a x ∧ (pinNumber p x r).val = b) :
    S.card ≤ 4*n^(dim f - 1) := rank_bound (a:=a) (b:=b) p h fun x hx =>
    ⟨(hs _ hx).1,by rw [on_form];exact (hs _ hx).2⟩

end LargeTrees.Completion
