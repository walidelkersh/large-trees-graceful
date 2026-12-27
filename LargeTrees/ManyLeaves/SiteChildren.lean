import LargeTrees.BoundedSkeleton.RootedTrees

/-!
# Class 2, large sites: labels for the children of the sites

**`exists_group_labels`**: distinct multiples of `4 m₁` from `U = 4 m₁ B T` on, with residue `Y (p c)` modulo `B`; labels of
children of different sites are at least `4 m₁ B W` apart.
-/

open Finset

namespace LargeTrees.ManyLeaves

theorem exists_group_labels {V : Type*} [DecidableEq V] (A X : Finset V) (p : V → V) (hp : ∀ c ∈ A, p c ∈ X) (κ : V → ℕ)
    (hκ : Function.Injective κ) {m₁ B W T : ℕ} (hm : 0 < m₁) (hB : 0 < B) (hcop : Nat.Coprime (4 * m₁) B) (Y : V → ZMod B) :
    ∃ f₀ : V → ℤ, (∀ c ∈ A, (4 * m₁ : ℤ) ∣ f₀ c ∧ ((f₀ c : ℤ) : ZMod B) = Y (p c) ∧ (4 * m₁ * (B * T) : ℤ) ≤ f₀ c ∧
        f₀ c < 4 * m₁ * (B * (T + A.card + W * X.card))) ∧ Set.InjOn f₀ A ∧
      ∀ c ∈ A, ∀ c' ∈ A, p c ≠ p c' → (4 * m₁ * (B * W) : ℤ) ≤ |f₀ c - f₀ c'| := by
  have : NeZero B := ⟨hB.ne'⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨fun _ => 0, by simp⟩
  -- number of the site, then number of the child, increasing with the site
  obtain ⟨s₁, j, -, j2, j3⟩ := BoundedSkeleton.enum a₀ X κ hκ.injOn
  have hj : ∀ m ∈ X, ∀ m' ∈ X, j m = j m' → m = m' := fun m hm m' hm' e => by
    rcases lt_trichotomy (κ m) (κ m') with h | h | h
    · exact absurd e (j3 m hm m' hm' h).ne
    · exact hκ h
    · exact absurd e (j3 m' hm' m hm h).ne'
  obtain ⟨N, hN⟩ : ∃ N, ∀ c ∈ A, κ c < N := ⟨A.sup κ + 1, fun c hc => Nat.lt_succ_of_le (le_sup hc)⟩
  have key : ∀ c ∈ A, ∀ c' ∈ A, j (p c) < j (p c') → j (p c) * N + κ c < j (p c') * N + κ c' := fun c hc c' _ h => by
    have h1 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    have h2 := hN c hc
    rw [Nat.succ_mul] at h1; omega
  obtain ⟨s₂, i, -, i2, i3⟩ := BoundedSkeleton.enum a₀ A (fun c => j (p c) * N + κ c) fun c hc c' hc' e => by
    simp only at e
    rcases lt_trichotomy (j (p c)) (j (p c')) with h | h | h
    · exact absurd e (key c hc c' hc' h).ne
    · rw [h] at e; exact hκ (Nat.add_left_cancel e)
    · exact absurd e (key c' hc' c hc h).ne'
  have hi : ∀ c ∈ A, ∀ c' ∈ A, i c = i c' → c = c' := fun c hc c' hc' e => by rw [← (i2 c hc).2, ← (i2 c' hc').2, e]
  -- residue modulo `B`
  have hu : ∀ m, ((4 * m₁ : ℕ) : ZMod B) * ((((4 * m₁ : ℕ) : ZMod B)⁻¹ * Y m).val : ZMod B) = Y m := fun m => by
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ hcop, one_mul]
  obtain ⟨w, hw⟩ : ∃ w : V → ℕ, ∀ m, w m = (((4 * m₁ : ℕ) : ZMod B)⁻¹ * Y m).val := ⟨_, fun _ => rfl⟩
  have hwB : ∀ m, w m < B := fun m => by rw [hw]; exact ZMod.val_lt _
  obtain ⟨u, hu'⟩ : ∃ u : V → ℕ, ∀ c, u c = T + i c + W * j (p c) := ⟨_, fun _ => rfl⟩
  have hm' : (0 : ℤ) < 4 * m₁ := by positivity
  have far : ∀ c ∈ A, ∀ c' ∈ A, j (p c) < j (p c') → B * u c + w (p c) + B * W ≤ B * u c' + w (p c') := fun c hc c' hc' h => by
    have h1 := i3 c hc c' hc' (key c hc c' hc' h)
    have h2 : W * j (p c) + W ≤ W * j (p c') := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    have h3 : u c + 1 + W ≤ u c' := by rw [hu', hu']; omega
    have h4 := Nat.mul_le_mul_left B h3
    have h5 := hwB (p c)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h4; omega
  refine ⟨fun c => 4 * m₁ * ((B * u c + w (p c) : ℕ) : ℤ), fun c hc => ⟨dvd_mul_right _ _, ?_, ?_, ?_⟩, fun c hc c' hc' e => ?_,
    fun c hc c' hc' hne => ?_⟩
  · have := hu (p c)
    rw [← hw] at this
    push_cast at this ⊢
    rw [ZMod.natCast_self, zero_mul, zero_add, this]
  · refine mul_le_mul_of_nonneg_left ?_ hm'.le
    have : B * T ≤ B * u c := Nat.mul_le_mul_left _ (by rw [hu']; omega)
    exact_mod_cast this.trans (Nat.le_add_right _ _)
  · refine mul_lt_mul_of_pos_left ?_ hm'
    have h1 := (i2 c hc).1
    have h2 : W * j (p c) ≤ W * X.card := Nat.mul_le_mul_left _ (j2 _ (hp c hc)).1.le
    have h3 : B * (u c + 1) ≤ B * (T + A.card + W * X.card) := Nat.mul_le_mul_left _ (by rw [hu']; omega)
    have h4 := hwB (p c)
    rw [Nat.mul_succ] at h3
    have h5 : B * u c + w (p c) < B * (T + A.card + W * X.card) := by omega
    exact_mod_cast h5
  · have e1 : B * u c + w (p c) = B * u c' + w (p c') := by exact_mod_cast mul_left_cancel₀ hm'.ne' e
    rcases lt_trichotomy (j (p c)) (j (p c')) with h | h | h
    · have h1 := i3 c hc c' hc' (key c hc c' hc' h)
      have h3 : u c + 1 ≤ u c' := by
        have := Nat.mul_le_mul_left W h.le; rw [hu', hu']; omega
      have h4 := Nat.mul_le_mul_left B h3
      have h5 := hwB (p c)
      rw [Nat.mul_succ] at h4; omega
    · have h1 := hj _ (hp c hc) _ (hp c' hc') h
      rw [h1] at e1
      have h2 := Nat.eq_of_mul_eq_mul_left hB (Nat.add_right_cancel e1)
      rw [hu', hu', h1] at h2
      exact hi c hc c' hc' (by omega)
    · have h1 := i3 c' hc' c hc (key c' hc' c hc h)
      have h3 : u c' + 1 ≤ u c := by
        have := Nat.mul_le_mul_left W h.le; rw [hu', hu']; omega
      have h4 := Nat.mul_le_mul_left B h3
      have h5 := hwB (p c')
      rw [Nat.mul_succ] at h4; omega
  · simp only
    rw [← mul_sub, abs_mul, abs_of_pos hm']
    refine mul_le_mul_of_nonneg_left ?_ hm'.le
    rcases lt_or_gt_of_ne fun h => hne (hj _ (hp c hc) _ (hp c' hc') h) with h | h
    · have := far c hc c' hc' h
      have h6 : ((B * u c + w (p c) : ℕ) : ℤ) + B * W ≤ ((B * u c' + w (p c') : ℕ) : ℤ) := by exact_mod_cast this
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · have := far c' hc' c hc h
      have h6 : ((B * u c' + w (p c') : ℕ) : ℤ) + B * W ≤ ((B * u c + w (p c) : ℕ) : ℤ) := by exact_mod_cast this
      exact le_trans (by linarith) (le_abs_self _)

end LargeTrees.ManyLeaves
