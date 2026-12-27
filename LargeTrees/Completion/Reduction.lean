import Graceful.Interval
import LargeTrees.Completion.Scales

/-! D.3, reduction to the two uniform inputs. A preliminary tiled
deletion is allowed for rare pair classes. The probability comparison
uses Dumas Graceful/Interval.prob_le and Pipeline.prob_split. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter RandomTree.Colour
open scoped Topology

abbrev Event := ∀ n : ℕ, (Draw n → Hue) → Prop

def HighProb (q : ℝ) (F : Event) :=
  Tendsto (fun n : ℕ => prob (poolProd n q) (fun ω => ¬ F n ω)) atTop (𝓝 0)

def Core (U : Finset (Slot n)) (β C : ℝ) :=
  ∃ V ⊆ U, Tiled (bag V) ∧ ∃ m : Mode,
    Supported m (profile (U \ V)) ∧ Stock (U \ V) m (cut β n) ∧
    UniformMatching (U \ V) (cut β n) C

def CoreGood (ρ β C : ℝ) : Event := fun n ω =>
  ∀ (E P D : Finset (Fin n)) (A : Finset (Pair n)),
    Permitted ω ρ E P D → IsPairing E A → BalancedParity E A P D →
      Core (resources A P D) β C

variable {q ρ β C : ℝ} {F G : Event}

theorem prob_nonneg {α : Type} [Fintype α] (p : Law α) (P : α → Prop) : 0 ≤ prob p P := by
  unfold prob mean
  exact sum_nonneg fun x _ => mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)

theorem HighProb.mono (h : HighProb q F) (hi : ∀ᶠ n : ℕ in atTop, ∀ ω, F n ω → G n ω) : HighProb q G := by
  unfold HighProb at *
  apply squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _ _) _ h
  filter_upwards [hi] with n hn
  exact RandomTree.Screen.prob_le _ (fun ω => mt (hn ω))

theorem HighProb.and (h : HighProb q F) (h' : HighProb q G) : HighProb q (fun n ω => F n ω ∧ G n ω) := by
  unfold HighProb at *
  have hh := h.add h'
  rw [zero_add] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _ _) _ hh
  filter_upwards with n
  exact RandomTree.Prune.prob_split _ _ _ _ (fun _ he => not_and_or.mp he)

theorem eventual_core (hβ : 0 < β) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Finset (Slot n)), U.card ≤ 3*n →
      Separated U → Balanced (profile U) → Core U β C → Tiled (bag U) := by
  filter_upwards [eventual_integral hβ hc] with n h
  rintro U hu hp hb ⟨V,hv,ht,m,hs,hstock,hf⟩
  have hr := h (U \ V) m ((card_le_card sdiff_subset).trans hu)
    (hp.mono sdiff_subset) (balanced_remove hv hb ht) hs hstock hf
  rw [← bag_sdiff_add hv]
  exact hr.add ht

theorem completion_of_core (hβ : 0 < β) (hc : 0 < C) (h : HighProb q (CoreGood ρ β C)) :
    HighProb q (fun _ ω => CompletionGood ρ ω) := by
  apply h.mono
  filter_upwards [eventual_core hβ hc] with n hn
  intro ω hw E P D A he ha hb
  rw [← bag_resources]
  exact hn _ (size_resources ha Subset.rfl) ha.separated (hb.profile ha)
    (hw E P D A he ha hb)

end LargeTrees.Completion
