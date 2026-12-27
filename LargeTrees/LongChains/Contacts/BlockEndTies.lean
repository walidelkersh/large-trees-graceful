import LargeTrees.LongChains.Class4.LongLengthSupply
import LargeTrees.LongChains.Contacts.BlockCoin

/-!
# Class 4: ties at the ends of the blocks are dropped

`lab4h` allows no tie `z` with `(H-z-T) % b % ℓ = 0`. **`tie_drop`**: dropping these ties costs at most `4 hi/ℓ` tied lengths up to every depth `hi`. `HTie.mono`, `LinkLab.mono`: the other hypotheses on ties survive.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

theorem mod_mod_few {b ℓ hi : ℕ} (hℓ : 0 < ℓ) (h1 : ℓ ≤ b) (h2 : b ≤ hi) : ((range hi).filter fun w => w % b % ℓ = 0).card * ℓ ≤ 4*hi := by
  have h3 : ((range hi).filter fun w => w % b % ℓ = 0).card ≤ (hi/b+1)*(b/ℓ+1) := by
    refine (card_le_card_of_injOn (t := range (hi/b+1) ×ˢ range (b/ℓ+1)) (fun w => (w/b, w%b/ℓ)) (fun w hw => ?_) fun w hw w' hw' h => ?_).trans (by rw [card_product, card_range, card_range])
    · have h4 := mem_range.1 (mem_filter.1 hw).1
      exact mem_coe.2 (mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right h4.le)), mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt _ (hℓ.trans_le h1)).le))⟩)
    · obtain ⟨h4, h5⟩ := Prod.mk.inj h
      have g1 := (mem_filter.1 hw).2; have g2 := (mem_filter.1 hw').2
      have g3 := Nat.div_add_mod' (w%b) ℓ; have g4 := Nat.div_add_mod' (w'%b) ℓ
      have g5 := Nat.div_add_mod' w b; have g6 := Nat.div_add_mod' w' b
      rw [h5] at g3; rw [h4] at g5; omega
  have h4 : (b/ℓ+1)*ℓ ≤ 2*b := by have := Nat.div_mul_le_self b ℓ; rw [add_mul]; omega
  have h5 : (hi/b+1)*b ≤ 2*hi := by have := Nat.div_mul_le_self hi b; rw [add_mul]; omega
  calc _ ≤ (hi/b+1)*(b/ℓ+1)*ℓ := Nat.mul_le_mul_right ℓ h3
    _ = (hi/b+1)*((b/ℓ+1)*ℓ) := mul_assoc _ _ _
    _ ≤ (hi/b+1)*(2*b) := Nat.mul_le_mul_left _ h4
    _ = 2*((hi/b+1)*b) := by ring
    _ ≤ 4*hi := by omega

theorem tie_drop {H I σ Ic σc T b ℓ : ℕ} (hI : I + 2*σ = H) (hIc : Ic + 2*σc = H) (hℓ : 0 < ℓ) (h1 : ℓ ≤ b) (h2 : b + σc ≤ T + 2*σ) {tg : Fin H → Option (Fin H)} (inj : ∀ d d' z, tg d = some z → tg d' = some z → d = d')
    (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) :
    ∃ tg' : Fin H → Option (Fin H), (∀ d z, tg' d = some z → tg d = some z) ∧ (∀ d z, tg' d = some z → T ≤ H - z.1 → (H - z.1 - T) % b % ℓ ≠ 0) ∧
      ∀ lo hi, hi ≤ H → (((Ioo lo hi).filter (Unt tg')).card : ℝ) ≤ ((Ioo lo hi).filter (Unt tg)).card + 4/ℓ*hi := by
  obtain ⟨B, hB⟩ : ∃ B : Fin H → Prop, B = fun d => ∃ z, tg d = some z ∧ T ≤ H - z.1 ∧ (H - z.1 - T) % b % ℓ = 0 := ⟨_, rfl⟩
  refine ⟨fun d => if B d then none else tg d, fun d z h => ?_, fun d z h g1 g2 => ?_, fun lo hi hH => ?_⟩
  · dsimp only at h; split_ifs at h; exact h
  · dsimp only at h; split_ifs at h with h3
    exact h3 (hB ▸ ⟨z, h, g1, g2⟩)
  obtain ⟨N, hN⟩ : ∃ N : Finset ℕ, N = (Ioo lo hi).filter fun x => ∃ h : H - x < H, B ⟨H-x, h⟩ := ⟨_, rfl⟩
  have e1 : (Ioo lo hi).filter (Unt fun d => if B d then none else tg d) ⊆ (Ioo lo hi).filter (Unt tg) ∪ N := fun x hx => by
    obtain ⟨g1, g2⟩ := mem_filter.1 hx
    by_cases g3 : ∃ h : H - x < H, B ⟨H-x, h⟩
    · exact mem_union_right _ (hN ▸ mem_filter.2 ⟨g1, g3⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨g1, fun h => ?_⟩)
      have g4 := g2 h
      dsimp only at g4
      rwa [if_neg fun g => g3 ⟨h, g⟩] at g4
  have e2 : N.card * ℓ ≤ 4*hi := by
    rcases N.eq_empty_or_nonempty with g | ⟨x₀, g⟩
    · rw [g, card_empty, zero_mul]; exact Nat.zero_le _
    have key : ∀ x ∈ N, ∃ z : Fin H, ∃ h : H - x < H, tg ⟨H-x, h⟩ = some z ∧ T ≤ H - z.1 ∧ (H - z.1 - T) % b % ℓ = 0 ∧ H - z.1 + 2*σ ≤ x + σc ∧ lo < x ∧ x < hi := fun x hx => by
      rw [hN] at hx
      obtain ⟨g1, h, g⟩ := mem_filter.1 hx
      rw [hB] at g
      obtain ⟨z, g2, g3, g4⟩ := g
      obtain ⟨t, g5, g6, -⟩ := htg _ z g2
      have g7 := mem_Ioo.1 g1
      dsimp only at g6
      exact ⟨z, h, g2, g3, g4, by omega, g7.1, g7.2⟩
    haveI : Nonempty (Fin H) := ⟨(key x₀ g).choose⟩
    choose! f hf using key
    obtain ⟨-, -, g3, -, g5, -, g6⟩ := hf x₀ g
    refine le_trans (Nat.mul_le_mul_right ℓ ?_) (mod_mod_few hℓ h1 (by omega : b ≤ hi))
    refine card_le_card_of_injOn (fun x => H - (f x).1 - T) (fun x hx => ?_) fun x hx x' hx' h => ?_
    · obtain ⟨-, -, -, g4, g5, -, g6⟩ := hf x hx
      exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (show H - (f x).1 - T < hi by omega), g4⟩)
    · obtain ⟨k1, k2, k3, -, -, -, k7⟩ := hf x hx; obtain ⟨k1', k2', k3', -, -, -, k7'⟩ := hf x' hx'
      dsimp only at h
      have k8 : f x = f x' := Fin.ext (by have := (f x).2; have := (f x').2; omega)
      rw [← k8] at k2'
      have k9 := congrArg Fin.val (inj _ _ _ k2 k2')
      dsimp only at k9; omega
  have e3 := (card_le_card e1).trans (card_union_le _ _)
  have ℓ0 : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have e4 : (N.card : ℝ) ≤ 4/ℓ*hi := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ℓ0]; exact_mod_cast e2
  have e5 : (((Ioo lo hi).filter (Unt fun d => if B d then none else tg d)).card : ℝ) ≤ ((Ioo lo hi).filter (Unt tg)).card + N.card := by exact_mod_cast e3
  linarith

theorem HTie.mono {H Kh M T θ₁ G : ℕ} {eHub : Fin Kh → ℤ} {g g' : Fin H → Option (Fin H)} {supOf : Fin H → ℤ} (h : HTie M T eHub g supOf θ₁ G) (sub : ∀ d z, g' d = some z → g d = some z) : HTie M T eHub g' supOf θ₁ G :=
  { th := h.th
    gt := h.gt
    g1 := h.g1
    tie := fun d d' y h1 h2 => h.tie d d' y (sub _ _ h1) (sub _ _ h2)
    top := h.top
    sup := fun d y h1 => h.sup d y (sub _ _ h1) }

end LargeTrees.LongChains
