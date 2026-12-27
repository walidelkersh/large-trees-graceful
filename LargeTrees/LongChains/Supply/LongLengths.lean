import LargeTrees.LongChains.Lengths.Balance
import LargeTrees.LongChains.Rows.LongLengthsBelow
import LargeTrees.LongChains.Stage.SlotLoads

/-!
# Classes 3/4: the long lengths are supplied

`tgn_uwE`: target of the main rows plus the share of the bundles. **`supply_full`**: main rows and bundles together have almost the full load on every interval of long lengths.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- The bundles pay what the target leaves. -/
theorem tgn_uwE {N b : ℕ} (hb : 0 < b) {X₀ X₁ ε ζ : ℝ} (h : ε + ζ ≤ 1) (d : ℕ) : ζ ≤ itp b (tgn N X₀ X₁ ε ζ) d + ζ * itp b (uwE N X₀ X₁) d := by
  rw [← itp_mul, ← itp_add]
  have key : ∀ D, ζ ≤ tgn N X₀ X₁ ε ζ D + ζ * uwE N X₀ X₁ D := fun D => by
    unfold tgn uwE; split_ifs <;> linarith
  exact itp_ge hb (key _) (key _)

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St} {u b T H m q L : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {P₀ P₁ : Law (Fin (20*(u*b)))}
  {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} {hu : 0 < u} {hb : 0 < b} {hH : 20*u*b + 2*T = H} {hw : BaseW (20*u) w}

/-- **Supply of the long lengths.** `bd d`: load of the length `d` by the bundles. -/
theorem supply_full (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (hT : 0 < T) (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a)
    (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) {X₀ X₁ ε ζ κ : ℝ}
    (tgt : ∀ d < 20*(u*b), 16*(u*b) < d → itp b (Z.mnod m θ w u b) d + itp b (Z.anod m θ w u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζ) d)
    (hε : ε + ζ ≤ 1) (bd : ℕ → ℝ) {lo hi : ℕ} (hhi : hi + 16*(u*b) ≤ H) (hb1 : ∀ k, lo < k → k < hi → H - k < 20*(u*b) → ζ * itp b (uwE (20*u) X₀ X₁) (H-k) - κ ≤ bd (H-k)) (hb2 : ∀ k, lo < k → k < hi → 20*(u*b) ≤ H - k → ζ - κ ≤ bd (H-k)) :
    (ζ - κ) * (Ioo lo hi).card - (40*u+4)*Fintype.card Z.Ed/b ≤ ∑ k ∈ Ioo lo hi, (bd (H-k) + if h : H - k < H then Z.load hu hb hH hw hL m θ Zs F (3, ⟨H-k, h⟩) else 0) := by
  obtain ⟨S, hS⟩ : ∃ S, S = (Ioo lo hi).filter fun k => H - k < 20*(u*b) := ⟨_, rfl⟩
  have mS {k} : k ∈ S ↔ (lo < k ∧ k < hi) ∧ H - k < 20*(u*b) := by rw [hS, mem_filter, mem_Ioo]
  obtain ⟨ld, hld⟩ : ∃ ld : ℕ → ℝ, ld = fun d => if h : d < H then Z.load hu hb hH hw hL m θ Zs F (3, ⟨d, h⟩) else 0 := ⟨_, rfl⟩
  have l0 : ∀ d, 0 ≤ ld d := fun d => by rw [hld]; dsimp only; split_ifs; exacts [load_nn' hu hb hH hw hL _, le_rfl]
  have inj : Set.InjOn (fun k => H - k) (S : Set ℕ) := fun k hk k' hk' e => by
    have := mS.1 (mem_coe.1 hk); have := mS.1 (mem_coe.1 hk'); dsimp only at e; omega
  have g1 := bk_len_ge hu hb hH hw ok h0 h1 hs hL hT z1 z2 z3 (S := S.image fun k => H - k) fun d hd => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hd
    have := mS.1 hk; exact mem_Icc.2 (by omega)
  rw [sum_image inj, sum_image inj] at g1
  have g2 : ∑ k ∈ S, itp b (tgn (20*u) X₀ X₁ ε ζ) (H-k) - (40*u+4)*Fintype.card Z.Ed/b ≤ ∑ k ∈ S, ld (H-k) := by
    rw [hld]
    refine le_trans (sub_le_sub_right (le_of_eq (sum_congr rfl fun k hk => ?_)) _) g1
    have := mS.1 hk
    exact (tgt _ this.2 (by omega)).symm
  have g3 : ∑ k ∈ S, ld (H-k) ≤ ∑ k ∈ Ioo lo hi, ld (H-k) := sum_le_sum_of_subset_of_nonneg (hS ▸ filter_subset _ _) fun k _ _ => l0 _
  have g4 : (ζ - κ) * (Ioo lo hi).card ≤ ∑ k ∈ Ioo lo hi, (bd (H-k) + if k ∈ S then itp b (tgn (20*u) X₀ X₁ ε ζ) (H-k) else 0) := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun k hk => ?_
    have hk := mem_Ioo.1 hk
    split_ifs with h
    · have h2 := (mS.1 h).2
      have h3 := tgn_uwE (N := 20*u) hb (X₀ := X₀) (X₁ := X₁) hε (H-k)
      have h4 := hb1 k hk.1 hk.2 h2
      linarith
    · have h2 : 20*(u*b) ≤ H - k := not_lt.1 fun h2 => h (mS.2 ⟨hk, h2⟩)
      have := hb2 k hk.1 hk.2 h2; linarith
  rw [sum_add_distrib] at g4 ⊢
  have g5 : ∑ k ∈ Ioo lo hi, (if k ∈ S then itp b (tgn (20*u) X₀ X₁ ε ζ) (H-k) else 0) = ∑ k ∈ S, itp b (tgn (20*u) X₀ X₁ ε ζ) (H-k) := by
    rw [← sum_filter]; congr 1; ext k; rw [mem_filter, hS, mem_filter]; tauto
  rw [g5] at g4
  have g6 : ∑ k ∈ Ioo lo hi, ld (H-k) = ∑ k ∈ Ioo lo hi, (if h : H - k < H then Z.load hu hb hH hw hL m θ Zs F (3, ⟨H-k, h⟩) else 0) := by rw [hld]
  rw [← g6]; linarith

end LargeTrees.LongChains
