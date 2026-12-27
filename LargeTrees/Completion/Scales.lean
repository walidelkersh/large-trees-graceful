import Graceful.GoodDraw
import LargeTrees.Completion.Mark

/-! D.3 §5. Constants for all positive supply and class densities.
We reuse Dumas's Graceful/GoodDraw.thinning_limit and the order of choices
from Graceful/Scales. The numerical bounds here are for rank fourteen. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Reserve (thinning_limit errorProb)
open RandomTree.Rounding Filter
open scoped Topology

def cut (β : ℝ) (n : ℕ) := ⌊β*n⌋₊

structure Rates (β γ a σ : ℝ) : Prop where
  pos : 0 < a
  bound : 4*a ≤ 1
  cost : 10000000*a ≤ β
  small : 0 < σ
  within : σ ≤ a
  room : 1000*σ ≤ γ*a
  lists : 100000*σ ≤ β*a^14

variable {a β γ σ C : ℝ} {U : Finset (Slot n)} {m : Mode}

theorem choose_rates (hβ : 0 < β) (hγ : 0 < γ) : ∃ a σ, Rates β γ a σ := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show (0:ℝ) < min (1/4) (β/10000000) by positivity)
  obtain ⟨hb,hc⟩ := lt_min_iff.mp ha'
  obtain ⟨s,hs,h'⟩ := exists_between
    (show (0:ℝ) < min a (min (γ*a/1000) (β*a^14/100000)) by positivity)
  simp only [lt_min_iff] at h'
  obtain ⟨h₁,h₂,h₃⟩ := h'
  exact ⟨a,s,ha,by linarith,by linarith,hs,h₁.le,by linarith,by linarith⟩

theorem cut_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (cut x n:ℝ) ≤ x*n := Nat.floor_le (by positivity)

theorem lt_cut_succ (x : ℝ) (n : ℕ) : x*n < (cut x n:ℝ) + 1 := Nat.lt_floor_add_one _

theorem cut_half (x : ℝ) (hn : 2 ≤ x*(n:ℝ)) : x*n/2 ≤ (cut x n:ℝ) := by linarith [lt_cut_succ x n]

theorem Rates.mark_scale (h : Rates β γ a σ) (hn : 10 ≤ σ*n)
    (ht : (3*(n:ℝ)+16)*errorProb (3*n) (σ*((3*n:ℕ):ℝ)) < 1) :
    MarkScale n (cut β n) (cut σ n) γ := by
  have hn' : (0:ℝ) < n := by
    by_contra! hz
    have hz' := le_antisymm hz (Nat.cast_nonneg _)
    rw [hz',mul_zero] at hn
    norm_num at hn
  have hn'' : 0 < n := Nat.cast_pos.mp hn'
  have ha := h.pos
  have hs := h.small
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) h.cost
  have haa := mul_le_mul_of_nonneg_right h.within hn'.le
  have hbb := mul_le_mul_of_nonneg_right h.cost hn'.le
  have h₀ := cut_half (n:=n) β (by linarith only [hn,haa,hbb])
  refine ⟨cut (β/28) n,a,σ*((3*n:ℕ):ℝ),ha,h.bound,by positivity,?_,?_,?_,?_,ht⟩
  · have he : 14*(cut (β/28) n:ℝ) ≤ cut β n := by
      linarith only [h₀,cut_le (β/28) (by positivity) n]
    exact_mod_cast he
  · have hm := cut_half (n:=n) (β/28) (by linarith only [hn,haa,hbb])
    push_cast
    linarith only [hn,cut_le σ hs.le n,mul_le_mul_of_nonneg_right h.lists hn'.le,
      mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ a^14 by positivity)]
  · push_cast
    linarith only [hn,cut_le σ hs.le n,mul_le_mul_of_nonneg_right h.room hn'.le]
  push_cast
  linarith only [h₀,haa,hbb,hn]

theorem mark_tail (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, (3*(n:ℝ)+16)*errorProb (3*n) (σ*((3*n:ℕ):ℝ)) < 1 := by
  have ht := (tendsto_order.mp (thinning_limit hσ 7)).2 1 zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  apply lt_of_le_of_lt _ (hN (3*n) (by omega))
  apply mul_le_mul_of_nonneg_right _ (by unfold errorProb; positivity)
  push_cast
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith

theorem eventual_scales (hβ : 0 < β) (hγ : 0 < γ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ L, MarkScale n (cut β n) L γ ∧ RoundScale n L C := by
  obtain ⟨a,σ,h⟩ := choose_rates hβ hγ
  have ht : Tendsto (fun n : ℕ => σ*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h.small
  have ht' : Tendsto (fun n : ℕ => (3:ℝ)*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 10),mark_tail h.small,
    ht'.eventually (eventually_ge_atTop (threshold 1 14 (2352*C) 1 (σ/1000)))]
    with n hn htail hlarge
  refine ⟨cut σ n,h.mark_scale hn htail,σ/1000,div_pos h.small (by norm_num),hlarge,?_⟩
  linarith only [hn,lt_cut_succ σ n]

theorem Stock.rich (hs : Stock U m (cut β n)) (hp : Supported m (profile U)) :
    Rich U m β := by
  refine ⟨hp,?_⟩
  intro j hj
  obtain ⟨t,ht,htj⟩ := type_exists m j hj
  have hh : cut β n < profile U j := by
    by_contra! h
    obtain ⟨X,hf,ht'⟩ := hs.typed t ht (group U j) h
    rw [← ht'.1] at htj
    obtain ⟨s,hx,he⟩ := profile_witness htj
    exact disjoint_left.mp hf.2 (mem_filter.mpr ⟨hf.1 hx,he⟩) hx
  exact (lt_cut_succ β n).le.trans (by exact_mod_cast hh)

theorem eventual_integral (hβ : 0 < β) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Finset (Slot n)) (m : Mode),
      U.card ≤ 3*n → Separated U → Balanced (profile U) → Supported m (profile U) →
      Stock U m (cut β n) → UniformMatching U (cut β n) C → Tiled (bag U) := by
  filter_upwards [eventually_ge_atTop 1,eventual_scales hβ hβ C] with n hn hscale
  intro U m hu hp hb hs ht hf
  obtain ⟨L,hM,hR⟩ := hscale
  exact ht.complete (ht.rich hs) hn hu hM hb hp hc hR hf

end LargeTrees.Completion
