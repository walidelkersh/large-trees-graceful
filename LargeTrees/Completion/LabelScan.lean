import LargeTrees.Completion.LabelPatch

/-! D.3 §3. For fixed terminals, ask for the two neighbours
and their two lengths. The uniform test uses one parameter.
All parameter intervals below use natural-number division. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

abbrev ScanPair := ∀ n, Fin n → Fin n → Scan n
def PairTests (T : ScanPair) (a : ℝ) : Event :=
  fun n ω => ∀ s u, Wide (T n s u) → Filled (T n s u) ω a

def labelBand (s u : Fin n) := band n ((s.val+u.val)/2+n/20) 0

def labelAsk (s u : Fin n) : Fin 4 → Fin n → Draw n :=
  ![fun z => (false,z), fun z => (false,reflect s u z),
    fun z => (true,gap s z), fun z => (true,gap u z)]

def labelScan : ScanPair := fun _ s u => scan (labelBand s u) univ (labelAsk s u)

variable {s u z : Fin n} {q a : ℝ}

theorem secure_pair_tests (T : ScanPair) (hq : 0 < q) (hq' : q < 1/10000)
    (ha : 0 < a) (ha' : a ≤ lineRate q) : Secure q (PairTests T a) := by
  have hcard : ∀ᶠ n : ℕ in atTop, (Fintype.card (Pair n):ℝ) ≤ 1*(n:ℝ)^2 := by
    filter_upwards with n
    simp [Pair,Fintype.card_prod,pow_two]
  apply (secure_filled (I:=Pair) (fun n p => T n p.1 p.2) 2 hq hq' ha ha' hcard).mono
  filter_upwards with n
  exact fun _ h s u => h (s,u)

theorem label_reflection (hn : 200 ≤ n) (hu : u ∈ centralSet n) (hz : z ∈ labelBand s u) :
    z.val + (reflect s u z).val = s.val + u.val ∧ s.val + u.val < 2*z.val := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
  obtain ⟨h₃,h₄,_⟩ := band_spec hz
  rw [reflect,asIndex_val _ (by omega)]
  omega

theorem label_distance (hu : u ∈ centralSet n) (hz : z ∈ labelBand s u) :
    5*(gap s z).val ≤ 4*n := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
  obtain ⟨h₃,h₄,_⟩ := band_spec hz
  change 5*((s.val:ℤ) - z.val).natAbs ≤ 4*n
  omega

theorem label_distinct (hne : s ≠ u) (h : s.val + u.val < 2*z.val) : gap s z ≠ gap u z := by
  intro he
  have hg := congrArg Fin.val he
  change ((s.val:ℤ) - z.val).natAbs = ((u.val:ℤ) - z.val).natAbs at hg
  exact hne (Fin.ext (by omega))

theorem label_wide (hn : 200 ≤ n) (hu : u ∈ centralSet n) (s : Fin n) : Wide (labelScan n s u) := by
  have hh := (mem_filter.mp hu).2
  refine wide_tuple _ (band_large hn (by omega) _) (by decide) ?_
  intro i
  fin_cases i
  · exact light_pos _
  · apply light_of_inj
    intro x hx y hy he
    have he' : reflect s u x = reflect s u y := congrArg Prod.snd he
    have h₁ := (label_reflection hn hu hx).1
    have h₂ := (label_reflection hn hu hy).1
    rw [he'] at h₁
    exact Fin.ext (by omega)
  · exact light_gap _ s
  exact light_gap _ u

end LargeTrees.Completion
