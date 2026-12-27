import LargeTrees.Completion.PositionSums

/-! D.3 §2. Accumulation of the uniform local errors over an
arbitrary post-draw pairing. The bound uses only the number of
pairs, with no probability estimate for the set of pairings. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {ω : Colouring n} {p : Pair n} {q ε : ℝ} {A : Finset (Pair n)}

theorem sum_error {I : Type} {S : Finset I} {f g : I → ℝ} {k : ℕ} (he : 0 ≤ ε)
    (h : ∀ i ∈ S, |f i - g i| ≤ ε) (hk : S.card ≤ k) :
    |(∑ i ∈ S, f i) - ∑ i ∈ S, g i| ≤ k * ε := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) he

theorem Slices.label_error (h : Slices q ε n ω) (hp : AtEnds ω p) (hn : 0 < n)
    (he : 0 ≤ ε) (a : Fin n) :
    |slotSum q ω p (pos a) - labelTotal (targetAt q ω p) a| ≤ 6*(ε/n) := by
  rw [slot_label]
  have hh := sum_error (S:=univ) (k:=6)
    (f:=fun i => loadAt q ω p (.label i) a) (g:=fun i => targetAt q ω p (.label i) a)
    (by positivity : 0 ≤ ε/n) (fun i _ => h.fixed hp hn (by simp) a) (by simp)
  simpa [labelTotal] using hh

theorem Slices.edge_error (h : Slices q ε n ω) (hp : AtEnds ω p) (hn : 0 < n)
    (he : 0 ≤ ε) (d : Fin n) :
    |slotSum q ω p (diff d) - edgeTotal p (targetAt q ω p) d| ≤ 9*(ε/n) := by
  rw [slot_diff,edgeTotal,edgeTotal]
  have hc (a : Fin n) (i : Fin 6) := sum_error (k:=2)
    (f:=fun x => loadAt q ω p (.label i) x) (g:=fun x => targetAt q ω p (.label i) x)
    (by positivity : 0 ≤ ε/n) (fun x _ => h.fixed hp hn (by simp) x) (neighbours_le a d)
  have hi := sum_error (k:=5) (S:=univ)
    (f:=fun i => loadAt q ω p (.inner i) d) (g:=fun i => targetAt q ω p (.inner i) d)
    (by positivity : 0 ≤ ε/n) (fun i _ => h.fixed hp hn (by simp) d) (by simp)
  have h₁ := hc p.1 0
  have h₂ := hc p.2 5
  norm_num only [Nat.cast_ofNat,abs_le] at h₁ h₂ hi ⊢
  constructor <;> linarith only [h₁,h₂,hi]

theorem IsPairing.count_le (ha : IsPairing (initE ω) A) : A.card ≤ n := by
  have he : (initE ω).card ≤ n := by simpa using card_le_univ (initE ω)
  rw [ha.card] at he
  omega

theorem total_error (ha : IsPairing (initE ω) A) (hn : 0 < n)
    (he : 0 ≤ ε) (s : Slot n) (F : Pair n → ℝ)
    (h : ∀ p, AtEnds ω p → |slotSum q ω p s - F p| ≤ 9*(ε/n)) :
    |totalLoad q ω A s - ∑ p ∈ A, F p| ≤ 9*ε := by
  refine (sum_error (by positivity) (fun _ hp => h _ (ha.ends hp)) ha.count_le).trans ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact le_of_eq (by field_simp)

theorem Slices.total_label (ha : IsPairing (initE ω) A) (hn : 0 < n)
    (h : Slices q ε n ω) (he : 0 ≤ ε) (a : Fin n) :
    |totalLoad q ω A (pos a) - ∑ p ∈ A, labelTotal (targetAt q ω p) a| ≤ 9*ε := by
  apply total_error ha hn he
  intro p hp
  exact (h.label_error hp hn he a).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem Slices.total_diff (ha : IsPairing (initE ω) A) (hn : 0 < n)
    (h : Slices q ε n ω) (he : 0 ≤ ε) (d : Fin n) :
    |totalLoad q ω A (diff d) - ∑ p ∈ A, edgeTotal p (targetAt q ω p) d| ≤ 9*ε := total_error ha hn he _ _ (fun _ hp => h.edge_error hp hn he d)

end LargeTrees.Completion
