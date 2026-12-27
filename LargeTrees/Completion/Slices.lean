import LargeTrees.Completion.Restore

/-! D.3 §2. Restored row loads, uniformly at every pair of sampled
endpoints. An endpoint cannot be an interior label, so the
singular boundary terms have zero weight, even when the far
endpoint is prescribed by the pairing. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

def AtEnds (ω : Colouring n) (p : Pair n) :=
  p.1 ∈ initE ω ∧ p.2 ∈ initE ω

def prior (f : Focus) (a : Fin n) := ((choices f a).card:ℝ)/(Omega n).card
def targetAt (q : ℝ) (ω : Colouring n) (p : Pair n) (f : Focus) (a : Fin n) :=
  restored q ω p a f * prior f a

def boost (f : Focus) (n : ℕ) : ℝ := if f = .all then 1 else n

def Slices (q ε : ℝ) : Event := fun n ω =>
  ∀ p, AtEnds ω p → ∀ f a, boost f n * |loadAt q ω p f a - targetAt q ω p f a| ≤ ε

variable {q δ ε : ℝ} {p : Pair n} {a : Fin n} {x : Inside n}
  {f : Focus} {ω : Colouring n}

theorem AtEnds.central (hp : AtEnds ω p) : Central p := ⟨(mem_filter.mp hp.1).1,(mem_filter.mp hp.2).1⟩

theorem endpoint_not_internal (ha : a ∈ initE ω) : a ∉ initP ω := by
  intro h
  have he := (mem_filter.mp ha).2.symm.trans (mem_filter.mp h).2
  exact (by decide : (0:Hue) ≠ 1) he

theorem AtEnds.sane_or_zero (hp : AtEnds ω p) (q : ℝ) (f : Focus) (a : Fin n) :
    sane p a f ∨ restored q ω p a f = 0 := by
  cases f with
  | all => exact .inl trivial
  | inner e =>
    by_cases h : 0 < a.val
    · exact .inl h
    exact .inr (lengthFactor_zero (a:=a) (fun ha => h (mem_filter.mp (mem_filter.mp ha).1).2.1))
  | label i =>
    by_cases h : a = p.1
    · subst a
      right
      rw [restored,labelFactor_zero (endpoint_not_internal hp.1),zero_mul]
    by_cases h' : a = p.2
    · subst a
      right
      rw [restored,labelFactor_zero (endpoint_not_internal hp.2),zero_mul]
    exact .inl ⟨h,h'⟩

theorem dim_boost (f : Focus) (n : ℕ) : boost f n * (n:ℝ)^dim f = (n:ℝ)^6 := by cases f <;> simp [dim,boost] <;> ring

theorem dim_succ (f : Focus) (n : ℕ) : (n:ℝ)^(dim f - 1)*n = (n:ℝ)^dim f := by cases f <;> norm_num [dim] <;> ring

theorem PinnedEstimates.slices (h : PinnedEstimates q δ n ω) (hn : 20 ≤ n) (hq : 0 < q)
    (hq' : q < 1/10000) (hd : 0 < δ) (hδ : 564 ≤ δ*n)
    (he : 128*(cap q)^2*δ ≤ ε) : Slices q ε n ω := by
  have ho := omega_pos hn
  have hb := cap_pos hq
  have he' : 0 ≤ ε := le_trans (by positivity) he
  intro p hp f a
  rw [load_restored,targetAt,prior,← mul_div_assoc,← sub_div,← mul_sub,abs_div,
    abs_mul,abs_of_pos ho,abs_of_nonneg (restored_bounds hn hq hq' ω p a f).1]
  rcases hp.sane_or_zero q f a with ha|hz
  case inr => simpa only [hz,zero_mul,zero_div,mul_zero] using he'
  have hc := h.count hp.central ha
  have hcnt : |observed q ω (pinned p f a) - (choices f a).card| ≤
      2*δ*(n:ℝ)^dim f := by
    have h' := mul_le_mul_of_nonneg_right hδ
      (show 0 ≤ (n:ℝ)^(dim f-1) by positivity)
    rw [mul_assoc,mul_comm (n:ℝ) _,dim_succ] at h'
    linarith only [hc,h']
  have h₀ : 0 ≤ boost f n := by unfold boost; split <;> positivity
  rw [← mul_div_assoc,div_le_iff₀ ho]
  calc
    _ ≤ boost f n * ((cap q)^2 * (2*δ*(n:ℝ)^dim f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (restored_bounds hn hq hq' ω p a f).2
        hcnt (abs_nonneg _) (sq_nonneg _)) h₀
    _ = 2*(cap q)^2*δ*(n:ℝ)^6 := by rw [← dim_boost f n]; ring
    _ ≤ 2*(cap q)^2*δ*(64*(Omega n).card) :=
      mul_le_mul_of_nonneg_left (n_le_omega hn) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right he ho.le]

theorem secure_slices (hq : 0 < q) (hq' : q < 1/10000) (he : 0 < ε) :
    Secure q (Slices q ε) := by
  have hh := cap_pos hq
  let δ := ε/(128*(cap q)^2)
  have hd : 0 < δ := by unfold δ; positivity
  have he' : 128*(cap q)^2*δ ≤ ε := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity)]
  apply (secure_pinned hq hq' hd).mono
  have hh' := (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually
    (eventually_ge_atTop 564)
  filter_upwards [eventually_ge_atTop 20,hh'] with n hn hδ
  exact fun _ hw => hw.slices hn hq hq' hd hδ he'

theorem Slices.fixed (h : Slices q ε n ω) (hp : AtEnds ω p) (hn : 0 < n)
    (hf : f ≠ .all) (a : Fin n) :
    |loadAt q ω p f a - targetAt q ω p f a| ≤ ε/n := by
  have h' := h p hp f a
  rw [boost,if_neg hf,mul_comm] at h'
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr h'

theorem prior_all (hn : 20 ≤ n) (a : Fin n) : prior .all a = 1 := by
  have h : choices .all a = Omega n := by ext; simp [choices,window]
  rw [prior,h,div_self (omega_pos hn).ne']

theorem Slices.pair (h : Slices q ε n ω) (hp : AtEnds ω p) (hn : 20 ≤ n) :
    |(∑ x ∈ Omega n, realized q ω p x) - 1| ≤ ε := by
  have h' := h p hp .all p.1
  rw [boost,if_pos rfl,one_mul,targetAt,prior_all hn,restored,mul_one,loadAt] at h'
  rw [show choices .all p.1 = Omega n by ext; simp [choices,window]] at h'
  exact h'

end LargeTrees.Completion
