import Mathlib

/-!
# Class 4: switching sites

Candidate `t` is the high label `M - t`; it is joined to a site with label `g t`, `g` monotone. The deficit of the edge is `t + g t`. **`switch_miss`**: below `X` at most `g T - g 0` deficits are missed (`T = X - g 0`), plus the blocked candidates.
`siteOf s t`: site that serves candidate `t` when site `j` serves `s j` candidates, one site after the other.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- **Loss of a monotone assignment.** -/
theorem switch_miss {g : ℕ → ℤ} (hg : Monotone g) (Bad : Finset ℕ) (X : ℤ) :
    (((Ico (g 0) X).filter fun h => ¬ ∃ t : ℕ, t ∉ Bad ∧ (t:ℤ) + g t = h).card : ℤ) ≤ g (X - g 0).toNat - g 0 + (Bad.filter (· < (X - g 0).toNat)).card := by
  obtain ⟨T, hT⟩ : ∃ T, T = (X - g 0).toNat := ⟨_, rfl⟩
  rw [← hT]
  have h0 := hg (Nat.zero_le T)
  rcases lt_or_le X (g 0) with hX | hX
  · rw [Ico_eq_empty (by omega), filter_empty, card_empty]; push_cast; omega
  -- candidates that surely hit a deficit below `X`
  obtain ⟨m, hm⟩ : ∃ m, m = ((T:ℤ) - (g T - g 0)).toNat := ⟨_, rfl⟩
  have hmT : m ≤ T := by omega
  let A := (range m).filter (· ∉ Bad)
  have inj : ∀ t t' : ℕ, (t:ℤ) + g t = t' + g t' → t = t' := fun t t' h => by
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · have := hg h1.le; omega
    · exact h1
    · have := hg h1.le; omega
  have h1 : (A.image fun t : ℕ => (t:ℤ) + g t).card = A.card := card_image_of_injective _ fun t t' h => inj t t' h
  have h2 : (A.image fun t : ℕ => (t:ℤ) + g t) ⊆ (Ico (g 0) X).filter fun h => ∃ t : ℕ, t ∉ Bad ∧ (t:ℤ) + g t = h := fun h hh => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hh
    obtain ⟨a1, a2⟩ := mem_filter.1 ht
    have a1 := mem_range.1 a1
    have a3 := hg (Nat.zero_le t); have a4 := hg (show t ≤ T by omega)
    exact mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, t, a2, rfl⟩
  have h3 := card_le_card h2
  have h4 := filter_card_add_filter_neg_card_eq_card (s := Ico (g 0) X) fun h => ∃ t : ℕ, t ∉ Bad ∧ (t:ℤ) + g t = h
  rw [Int.card_Ico, ← hT] at h4
  have h5 : m ≤ A.card + (Bad.filter (· < T)).card := by
    have : A.card + ((range m).filter fun t => ¬ t ∉ Bad).card = (range m).card := filter_card_add_filter_neg_card_eq_card (s := range m) (· ∉ Bad)
    rw [card_range] at this
    have h6 : ((range m).filter fun t => ¬ t ∉ Bad).card ≤ (Bad.filter (· < T)).card := card_le_card fun t ht => by
      obtain ⟨b1, b2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨not_not.1 b2, (mem_range.1 b1).trans_le hmT⟩
    omega
  rw [h1] at h3
  omega

/-- Site that serves candidate `t`. -/
def siteOf (s : ℕ → ℕ) (hs : ∀ j, 0 < s j) (t : ℕ) : ℕ := Nat.find (p := fun j => t < ∑ i ∈ range (j+1), s i) ⟨t, by
  have : ∑ i ∈ range (t+1), 1 ≤ ∑ i ∈ range (t+1), s i := sum_le_sum fun i _ => hs i
  rw [sum_const, card_range] at this; simp at this; omega⟩

variable {s : ℕ → ℕ} {hs : ∀ j, 0 < s j}

theorem siteOf_lt (t : ℕ) : t < ∑ i ∈ range (siteOf s hs t + 1), s i := Nat.find_spec (p := fun j => t < ∑ i ∈ range (j+1), s i) _
theorem siteOf_le {t j : ℕ} (h : t < ∑ i ∈ range (j+1), s i) : siteOf s hs t ≤ j := Nat.find_min' _ h
theorem siteOf_ge (t : ℕ) : ∑ i ∈ range (siteOf s hs t), s i ≤ t := by
  rcases h : siteOf s hs t with _ | j
  · simp
  · by_contra h1; push_neg at h1
    have := siteOf_le (hs := hs) h1; omega
theorem siteOf_mono : Monotone (siteOf s hs) := fun _ _ h => siteOf_le (h.trans_lt (siteOf_lt _))
theorem siteOf_mul {B : ℕ} (hB : ∀ j, B ≤ s j) (t : ℕ) : siteOf s hs t * B ≤ t := by
  refine le_trans ?_ (siteOf_ge (hs := hs) t)
  have := sum_le_sum fun i (_ : i ∈ range (siteOf s hs t)) => hB i
  rwa [sum_const, card_range, smul_eq_mul] at this

end LargeTrees.LongChains
