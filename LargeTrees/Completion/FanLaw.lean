import LargeTrees.Completion.Fans

/-! D.3 §§2–3. At most four times n cubed scans suffice for all
neighbour sets of size at most three and either prescribed parity.
Each scan is independent of the subsequent pairing. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

abbrev FanCode (n : ℕ) := Bool × Fin n × Fin n × Fin n

def fanSet (v : FanCode n) : Finset (Fin n) :=
  if v.1 then {v.2.1,v.2.2.1,v.2.2.2} else ∅

variable {q a : ℝ} {S : Finset (Fin n)} {U : Finset (Slot n)} {H : Bag n}
  {x y z : Fin n}

theorem encode_fan (hn : 0 < n) (hs : S.card ≤ 3) : ∃ v : FanCode n, fanSet v = S := by
  interval_cases h : S.card
  · let t : Fin n := ⟨0,hn⟩
    exact ⟨(false,t,t,t), (card_eq_zero.mp h).symm⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact ⟨(true,x,x,x),by simp [fanSet]⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    exact ⟨(true,x,y,y),by simp [fanSet]⟩
  · obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp h
    exact ⟨(true,x,y,z),rfl⟩

theorem secure_fans (hq : 0 < q) (hq' : q < 1/10000)
    (ha : 0 < a) (ha' : a ≤ lineRate q) :
    Secure q (OnPools (fun _ U => Fans U a)) := by
  let I := fun n => Fin 2 × FanCode n
  have hi : ∀ᶠ n : ℕ in atTop, (Fintype.card (I n):ℝ) ≤ 4*(n:ℝ)^3 := by
    filter_upwards with n
    simp [I,FanCode,Fintype.card_prod]
    exact le_of_eq (by ring)
  apply (secure_filled (I:=I) (fun _ i => fanScan (fanSet i.2) i.1)
    3 hq hq' ha ha' hi).mono
  filter_upwards [eventually_ge_atTop 200] with n hn
  intro ω hw A _ H S j hh hb hs
  obtain ⟨v,rfl⟩ := encode_fan (by omega) hs
  exact Filled.fan_choices hn hh hb hs (hw (j,v) (fan_wide hn hs j))

theorem fan_one (x y : Fin n) :
    fan x {y} = unitSlot (pos x) + unitSlot (diff (gap y x)) := by simp [fan]

theorem fan_two (x : Fin n) (hyz : y ≠ z) :
    fan x {y,z} = unitSlot (pos x) + unitSlot (diff (gap y x)) +
      unitSlot (diff (gap z x)) := by simp [fan,hyz,add_assoc]

end LargeTrees.Completion
