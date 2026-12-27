import LargeTrees.Completion.Eliminate

/-! D.3 §2. Finite certification of the rank alternatives on the
eight vertices. A dependent collision would force either a zero
pinned step or a pinned label equal to a prescribed endpoint. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
variable {n : ℕ}

def forced : Focus → Finset Pin
  | .all => ∅
  | .label i => insert (.inl i) (if i = 0 then {.inr 0} else if i = 5 then {.inr 6} else ∅)
  | .inner e => {.inr e.castSucc.succ}

abbrev EqualUpToSign (L R : Line) :=
  (∀ i, L i = R i) ∨ (∀ i, L i = -R i)

abbrev Exceptional (f : Focus) (L : Line) :=
  (∃ e : Fin 5, f = .inner e ∧ EqualUpToSign L (binding f)) ∨
  (∃ i : Fin 6, f = .label i ∧
    (EqualUpToSign L (binding f - point 0) ∨ EqualUpToSign L (binding f - point 7)))

abbrev CheckRank (f : Focus) (L : Line) := FreeRank f L ∨ Exceptional f L

def coincide (i j : Fin 6) := point (coord i) - point (coord j)
def equalSteps (i j : Fin 7) (b : Bool) :=
  if b then step i - step j else step i + step j

variable {p : Pair n} {x : Inside n} {a : Fin n} {f : Focus} {L R : Line}

set_option maxHeartbeats 3000000

theorem free_form : ∀ (f : Focus) (r : Pin), r ∉ forced f → FreeRank f (form r) := by decide +kernel

theorem rank_labels : ∀ (f : Focus) (i j : Fin 6), i ≠ j → CheckRank f (coincide i j) := by decide +kernel

theorem rank_zero : ∀ (f : Focus) (i : Fin 7), CheckRank f (step i) := by decide +kernel

theorem rank_lengths : ∀ (f : Focus) (i j : Fin 7) (b : Bool), i ≠ j → CheckRank f (equalSteps i j b) := by decide +kernel

theorem EqualUpToSign.vanish (h : EqualUpToSign L R) (hz : onRow p x L = 0) : onRow p x R = 0 := by
  rcases h with h|h
  · rw [funext h] at hz;exact hz
  simp only [onRow,h,neg_mul,sum_neg_distrib,neg_eq_zero] at hz
  exact hz

theorem exception_impossible (h : Exceptional f L) (ha : sane p a f) (hx : window f a x) : onRow p x L ≠ 0 := by
  intro hz
  rcases h with ⟨e,rfl,he⟩|⟨i,rfl,he⟩
  · have hh := he.vanish hz
    have hv := bind_value p x (.inner e)
    simp [hh] at hv
    have hm := hx.resolve_left (by simp)
    rw [hm] at hv
    exact (show 0 < a.val from ha).ne hv
  have hm : x i = a := hx.resolve_left (by simp)
  obtain ⟨ha,hb⟩ := ha
  rcases he with he|he
  · have hh := he.vanish hz
    rw [on_sub,bind_label,on_point,hm] at hh
    change (a.val:ℤ) - p.1.val = 0 at hh
    exact ha (Fin.ext (by omega))
  have hh := he.vanish hz
  rw [on_sub,bind_label,on_point,hm] at hh
  change (a.val:ℤ) - p.2.val = 0 at hh
  exact hb (Fin.ext (by omega))

theorem collision_bound (p : Pair n) {S : Finset (Inside n)} (h : CheckRank f L)
    (ha : sane p a f) (hs : ∀ x ∈ S, window f a x ∧ onRow p x L = 0) :
    S.card ≤ 4*n^(dim f - 1) := by
  rcases h with h|h
  · exact zero_bound p h hs
  have he : S = ∅ := eq_empty_of_forall_not_mem fun x hx =>
    exception_impossible h ha (hs x hx).1 (hs x hx).2
  simp [he]

end LargeTrees.Completion
