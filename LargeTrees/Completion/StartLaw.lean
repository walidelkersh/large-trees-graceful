import LargeTrees.Completion.LoadErrors
import LargeTrees.Completion.Regimes

/-! Younso D.3 §2. StartLaw from the product colouring, with
uniformity in edited pools and adversarial pairing. The concentration
input ultimately uses Graceful/Concentration.lean. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

def initialCap (q : ℝ) := 64 * weightCap q + 1

variable {q ε : ℝ} {ω : Colouring n} {A : Finset (Pair n)}

theorem initialCap_pos (hq : 0 < q) : 0 < initialCap q := by
  have := weightCap_pos hq
  unfold initialCap
  positivity

theorem start_of_concentration (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (he : 0 ≤ ε)
    (hbig : 128 ≤ ε*n) (ha : IsPairing (initE ω) A) (hc : CountOK q ε n (poolSlots ω A))
    (hs : Slices q ε n ω) (hk : Kernels q ε n ω) :
    Start (poolSlots ω A) ((9 + 642*cap q)*ε) (initialCap q) := by
  refine ⟨fun z => initialWeight q z.val,?_,?_⟩
  · rintro ⟨⟨p,x⟩,hx⟩
    obtain ⟨hm,hcl,_⟩ := pool_path_spec hx
    have hp := ha.ends ((pool_path p x).mp hx).1
    exact initial_bounds p x hp.central hm hcl hq hq' hn
  rintro ⟨s,h⟩
  rw [load_eq_total ha,abs_sub_comm]
  change |totalLoad q ω A s - 1| ≤ _
  cases s with
  | pair p =>
    have hp : p ∈ A := by simpa [poolSlots,resources] using h
    rw [total_pair q ω hp]
    apply (hs.pair (ha.ends hp) hn).trans
    have := cap_pos hq
    nlinarith
  | pos a =>
    exact pos_error hn hq hq' he hbig ha hc hs hk (by simpa [poolSlots,resources] using h)
  | diff d =>
    exact diff_error hn hq hq' he ha hc hs hk (by simpa [poolSlots,resources] using h)

theorem start_law (hq : 0 < q) (hq' : q < 1/10000) : StartLaw q (initialCap q) := by
  intro δ hδ
  have hp := cap_pos hq
  let ε := δ / (9 + 642*cap q)
  have he : 0 < ε := by unfold ε; positivity
  have heq : (9 + 642*cap q)*ε = δ := mul_div_cancel₀ δ (by positivity)
  have hh : ∀ᶠ n : ℕ in atTop, 128 ≤ ε*n :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop he).eventually
      (eventually_ge_atTop _)
  refine ((secure_count hq hq' he).and
    ((secure_slices hq hq' he).and (secure_kernels hq hq' he))).mono ?_
  filter_upwards [eventually_ge_atTop 20,hh] with n hn hn'
  rintro ω ⟨hc,hs,hk⟩ A ha
  rw [← heq]
  exact start_of_concentration hn hq hq' he.le hn' ha (hc A ha) hs hk

end LargeTrees.Completion
