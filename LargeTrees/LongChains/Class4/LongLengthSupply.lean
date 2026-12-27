import LargeTrees.LongChains.Contacts.PathLoads

/-!
# Class 4: supply of all long lengths by paths, contacts and main rows

`sb_len_eq`: load of a length by the paths. `Unt`: deficits without tied label (one per change of the site); `sum_unt` counts them.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

theorem sb_len_eq {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {B : SBun J E} {U I σ H j : ℕ} {Q : ℕ → ℕ} {η : ℕ → ℝ} (d : Fin H) : B.load U Q η I σ j (3, d) = B.bun.loadS U Q η I σ j (3, d) := by
  rw [SBun.load_len, loadS_len]
  split_ifs with h1
  · rw [load_c3]
    refine sum_congr rfl fun e _ => ?_
    show _ = be1 U Q η (B.a (B.l e)) (B.a (B.r e)) j (dfc I none none false d) (dfc I none none true d)
    rw [dfc_none, dfc_none]; unfold be1; ring
  · rfl

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St} {u b T I σ H m q L U mJ : ℕ} {Qf : ℕ → ℕ} {kf : ℕ → ℝ} {θ Bw ω X₀ X₁ : ℝ}
  {P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} {hu : 0 < u} {hb : 0 < b} {hH : 20*u*b + 2*T = H} {hw : BaseW (20*u) (baseW (20*u) X₀ X₁)}
  {n r : ℕ} {c p₀ : ℝ} {Bf : Option (Fin mJ) → ℝ} {Bg : Fin mJ → ℝ} {Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω} {D : ∀ k, Fam P H n r c p₀ (Bf k)} {C : ∀ j, Fam P H n r c p₀ (Bg j)} {tg : Fin H → Option (Fin H)}

/-- Deficit without tied label. -/
def Unt (tg : Fin H → Option (Fin H)) (x : ℕ) : Prop := ∀ h : H - x < H, tg ⟨H - x, h⟩ = none

/-- Constant part of the supply. -/
theorem sum_unt {lo hi : ℕ} {κ κu Eu E : ℝ} {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (hκ : 0 ≤ κ) {S : Finset ℕ} (hS : S ⊆ Ioo lo hi) (h : ∀ x ∈ S, 1 - κ ≤ f x) (cu : ((Ioo lo hi).card : ℝ) ≤ S.card + E + (κu*hi + Eu)) :
    (Ioo lo hi).card - (κ + κu)*hi - (E + Eu) ≤ ∑ x ∈ Ioo lo hi, f x := by
  have h1 : (1-κ)*S.card ≤ ∑ x ∈ S, f x := by rw [mul_comm, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ h
  have h2 := sum_le_sum_of_subset_of_nonneg hS fun x _ _ => f0 x
  have h3 : ((S.card : ℕ) : ℝ) ≤ hi := by exact_mod_cast (card_le_card hS).trans (by rw [Nat.card_Ioo]; omega)
  linarith [mul_le_mul_of_nonneg_left h3 hκ]

end LargeTrees.LongChains
