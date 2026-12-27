import LargeTrees.LongChains.Class4.LargeTree

/-!
# Class 4: proof of `class4_holds`

`start4` gives a start along a subsequence, `grace4` the constants; a late tree of the subsequence is then graceful.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset Filter SimpleGraph
open scoped Classical Topology

/-- **Class 4 holds**: no sequence of failure trees lies in Class 4. -/
theorem class4_holds : ∀ S, Failures S → ¬ Class4 S := by
  rintro S hF ⟨hg, X, hX, ⟨cX, cX0, hcX⟩, hu⟩
  have hT : ∀ j, (S.G j).IsTree := fun j => (hF.1 j).1
  obtain ⟨U₁, T_u, εb, εb0, hgr⟩ := grace4
  obtain ⟨far, d, φ, hφ, f, hf, ε₀, hε₀, hst⟩ := start4 hT hg U₁ (10^60*(3*U₁+1) + U₁ + 10) (T_u+2) 40000
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ε₀ εb := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min hε₀ εb0
  obtain ⟨N₁, hN₁⟩ := hst ε ε0 (by rw [hε]; exact min_le_left _ _)
  obtain ⟨δ, K, δ0, hgr⟩ := hgr (far := far) (d := d) (N₁ := N₁) cX0 ε0 (by rw [hε]; exact min_le_right _ _)
  obtain ⟨J₀, hJ₀⟩ := hu δ δ0
  obtain ⟨H₀, hgr⟩ := hgr (J := max 2 J₀) (le_max_left _ _)
  have hφ' := hφ.tendsto_atTop
  have e1 := hφ'.eventually (hcX.and ((hX.eventually (gt_mem_nhds δ0)).and hJ₀))
  have e2 : ∀ᶠ j in atTop, (⌈ε*(H₀+1)⌉₊ + 1 ≤ m (S.G (φ j))) ∧ (2*(2*H₀+1) + 16*f + 1)/ε ≤ meanLength (S.G (φ j)) :=
    ((hg.1.comp hφ').eventually_ge_atTop _).and ((hg.2.comp hφ').eventually_ge_atTop _)
  obtain ⟨j, ⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := (e1.and (e2.and (hN₁ δ K δ0))).exists
  have hm : 0 < m (S.G (φ j)) := by omega
  have mR : (0:ℝ) < m (S.G (φ j)) := by exact_mod_cast hm
  have a4 : ε*(H₀+1) ≤ m (S.G (φ j)) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈ε*(H₀+1)⌉₊ ≤ m (S.G (φ j)) by omega))
  have a5 : 2*(2*(H₀:ℝ)+1) + 16*f + 1 ≤ ε*meanLength (S.G (φ j)) := by have := (div_le_iff₀ ε0).1 a5; linarith only [this]
  obtain ⟨W, Q, E, hSc⟩ := scaled_of (ε := ε) (S.G (φ j)) hf (by linarith only [a5, Nat.cast_nonneg (α := ℝ) H₀])
  have hW : H₀ ≤ W := by
    have h1 : (H₀:ℝ) ≤ W := by linarith only [hSc.lo, a5, Nat.cast_nonneg (α := ℝ) f]
    exact_mod_cast h1
  obtain ⟨e, b, hsh, ⟨he, hb⟩, x, hxK, hSt⟩ := a6 W Q E hSc
  refine (hF.1 (φ j)).2 (hgr (hT _) hSc (hSc.q_large ε0 hm a4) hW hsh (by push_cast at he; linarith only [he]) (by push_cast at hb; linarith only [hb]) (Xx := X (φ j)) (x := x) (by push_cast; exact a1) ((div_le_iff₀ mR).1 a2.le) ?_ hxK hSt)
  exact (Nat.cast_le.2 (tailMass_anti _ _ (le_max_right 2 J₀))).trans a3

end LargeTrees.LongChains
