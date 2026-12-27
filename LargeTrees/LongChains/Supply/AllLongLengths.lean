import LargeTrees.LongChains.Boundary.LongLengths
import LargeTrees.LongChains.Stage.Stage
import LargeTrees.LongChains.Supply.LongLengths

/-!
# Classes 3/4: supply of all long lengths by the families

`bd_low`: lower bound for the load of all bundles at one deficit. **`fe_of`** (deficits up to `Te`, bundles only) and **`fl_of`** (deficits above `T₀`, bundles and main rows) are the hypotheses `fe`, `fl` of `cnt_of`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {R J₀ E₀ St J E : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype J] [DecidableEq J] [Fintype E] {Z : Bulk R J₀ E₀ St} {B : Bun J E} {u b T I σ H m q L U A mJ : ℕ} {Qf : ℕ → ℕ} {kf : ℕ → ℝ} {θ Bw ω X₀ X₁ : ℝ}
  {P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} {hu : 0 < u} {hb : 0 < b} {hH : 20*u*b + 2*T = H} {hw : BaseW (20*u) (baseW (20*u) X₀ X₁)}
  {n r : ℕ} {c p₀ : ℝ} {Bf : Option (Fin mJ) → ℝ} {Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω} {D : ∀ k, Fam P H n r c p₀ (Bf k)}

/-- Conditions on the scales for the lower bounds. -/
structure LowNum (u b T I σ H U A mJ : ℕ) (Qf : ℕ → ℕ) (X₀ X₁ : ℝ) : Prop where
  hI : I + 2*σ = H
  hσ : σ ≤ T
  A1 : 1 ≤ A
  U1 : 0 < U
  Q1 : ∀ j, 2*A ≤ Qf j ∧ Qf j ≤ 2^j*U
  mJ1 : 1 ≤ mJ
  X1 : 1 ≤ X₀
  X2 : X₀ < X₁
  hT : 2*(T-σ : ℕ) + (b:ℝ) ≤ X₀*b
  hUb : (U:ℝ) ≤ X₀*b
  top : I ≤ 2^mJ*U

omit [DecidableEq J] in
/-- **All bundles at one deficit.** -/
theorem bd_low (nu : LowNum u b T I σ H U A mJ Qf X₀ X₁) (ok : B.Ok A) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (k0 : ∀ j, 0 ≤ kf j) (hD : ∀ j x, (D (some j)).load (3, x) = B.loadS U Qf (eta U (bn kf X₀ X₁ U b)) I σ j (3, x))
    {x : ℕ} (hx : 2*σ + 4*(A*(Qf 0 + 1)) ≤ x) (hx' : x ≤ H) {y ϑ ι ε : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 8*A*ϑ ≤ 1) (hι : 2*A*ι ≤ 1)
    (h : ∀ j < mJ, x ≤ 6*(A*(2^j*U)) + 2*σ + 2 → (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) :
    (y * (itp b (uwE (20*u) X₀ X₁) (H-x) - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * B.len (-ι) ≤ ∑ j, dld (D (some j)) x := by
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast nu.A1
  have hσ := nu.hσ; have hI := nu.hI; have a1 := nu.A1
  have hA0 : 1 ≤ A*(Qf 0 + 1) := Nat.mul_pos nu.A1 (Nat.succ_pos _)
  have e1 : ∑ j, dld (D (some j)) x = ∑ j ∈ range mJ, ∑ e, be1 U Qf (eta U (bn kf X₀ X₁ U b)) (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false (H-x)) (dfc I (B.σ e) (B.τ e) true (H-x)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ e, be1 U Qf (eta U (bn kf X₀ X₁ U b)) (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false (H-x)) (dfc I (B.σ e) (B.τ e) true (H-x)))]
    exact sum_congr rfl fun j _ => dld_bd (hD j) nu.hI (by omega) hx'
  have e2 : B.len (-ι) = ∑ e, (1/((B.a (B.l e) : ℝ) + B.a (B.r e)) - ι) := by unfold Bun.len; exact sum_congr rfl fun e _ => (sub_eq_add_neg _ _).symm
  rw [e1, e2]
  refine bn_len_ge (T := T-σ) (fun e => B.a (B.l e)) (fun e => B.a (B.r e)) (fun e => ok.a1 _) (fun e => ok.a1 _) B.σ B.τ nu.U1 (fun j => (nu.Q1 j).2) nu.mJ1 k0 nu.X1 nu.X2 hb ?_ nu.hUb (by omega) (by omega) (by have := nu.top; omega) hy hϑ (by nlinarith) hι fun j hj hr => ?_
  · have := nu.hT; push_cast at this ⊢; linarith
  · obtain ⟨h1, h2⟩ := h j hj (by have := hr.1; omega)
    refine ⟨h1, h2, (nu.Q1 j).1, ?_⟩
    rcases hr.2 with rfl | hr
    · have : 2*(A*(Qf 0 + 1)) + 2 ≤ 4*(A*(Qf 0 + 1)) := by omega
      omega
    · -- `Qf j` is small against the deficit
      have h3 : (8*(A*Qf j) : ℝ) ≤ ((2^j*U : ℕ) : ℝ) := by
        have h4 : (0:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := Nat.cast_nonneg _
        calc (8*(A*Qf j) : ℝ) = 8*A*Qf j := by ring
          _ ≤ 8*A*(ϑ*((2^j*U : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1.2.1 (by positivity)
          _ = 8*A*ϑ*((2^j*U : ℕ) : ℝ) := by ring
          _ ≤ 1*((2^j*U : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hϑ1 h4
          _ = _ := one_mul _
      have h3' : 8*(A*Qf j) ≤ 2^j*U := by exact_mod_cast h3
      have h5 : 2*(A*(Qf j + 1)) = 2*(A*Qf j) + 2*A := by ring
      have h6 : 2*A*A ≤ A*Qf j := by have := Nat.mul_le_mul_left A (nu.Q1 j).1; calc 2*A*A = A*(2*A) := by ring
        _ ≤ _ := this
      have h7 : A ≤ A*A := Nat.le_mul_of_pos_left _ nu.A1
      have h8 : 2*A*A = 2*(A*A) := by ring
      omega

omit [DecidableEq J] in
/-- **Early deficits.** -/
theorem fe_of (nu : LowNum u b T I σ H U A mJ Qf X₀ X₁) (ok : B.Ok A) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (k0 : ∀ j, 0 ≤ kf j) (hD : ∀ j z, (D (some j)).load z = B.loadS U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z) (l0 : ∀ k z, 0 ≤ (D k).load z)
    {Te : ℕ} (hTe : Te ≤ 2*T) {y ϑ ι ε κe : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 8*A*ϑ ≤ 1) (hι : 2*A*ι ≤ 1) (hκ : 0 ≤ κe)
    (h : ∀ j < mJ, (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) (num : 1 - κe ≤ (y * (1 - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * B.len (-ι))
    (lo hi : ℕ) (g1 : 2*σ ≤ lo) (g2 : hi ≤ Te) : (1-κe)*(Ioo lo hi).card - (4*(A*(Qf 0 + 1)) : ℕ) ≤ ∑ x ∈ Ioo lo hi, (∑ j, dld (D (some j)) x + dld (D none) x) := by
  obtain ⟨S, hS⟩ : ∃ S, S = (Ioo lo hi).filter fun x => 2*σ + 4*(A*(Qf 0 + 1)) ≤ x := ⟨_, rfl⟩
  have d0 : ∀ k x, 0 ≤ dld (D k) x := fun k x => by unfold dld; split_ifs; exacts [l0 k _, le_rfl]
  have t0 : ∀ x, 0 ≤ ∑ j, dld (D (some j)) x + dld (D none) x := fun x => add_nonneg (sum_nonneg fun j _ => d0 _ _) (d0 _ _)
  have h1 : (Ioo lo hi).card ≤ S.card + 4*(A*(Qf 0 + 1)) := by
    have h2 := filter_card_add_filter_neg_card_eq_card (s := Ioo lo hi) fun x => 2*σ + 4*(A*(Qf 0 + 1)) ≤ x
    have h3 : ((Ioo lo hi).filter fun x => ¬ 2*σ + 4*(A*(Qf 0 + 1)) ≤ x).card ≤ (Ioo (2*σ) (2*σ + 4*(A*(Qf 0 + 1)))).card := card_le_card fun x hx => by
      obtain ⟨h4, h5⟩ := mem_filter.1 hx; have := mem_Ioo.1 h4; exact mem_Ioo.2 (by omega)
    rw [Nat.card_Ioo] at h3; rw [hS]; omega
  have h1' : ((Ioo lo hi).card : ℝ) ≤ S.card + (4*(A*(Qf 0 + 1)) : ℕ) := by exact_mod_cast h1
  have h2 : (1-κe)*S.card ≤ ∑ x ∈ S, (∑ j, dld (D (some j)) x + dld (D none) x) := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    rw [hS] at hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    have h3 := mem_Ioo.1 h3
    have h5 := bd_low (D := D) nu ok hb hH k0 (fun j x => hD j _) h4 (by omega) hy hϑ hϑ1 hι fun j hj _ => h j hj
    have h6 : itp b (uwE (20*u) X₀ X₁) (H-x) = 1 := by
      have h7 : 20*u ≤ (H-x)/b := (Nat.le_div_iff_mul_le hb).2 (by omega)
      have h8 : ∀ D, 20*u ≤ D → uwE (20*u) X₀ X₁ D = 1 := fun D hD => if_neg (by omega)
      exact le_antisymm (itp_leC hb (h8 _ h7).le (h8 _ (h7.trans (Nat.le_succ _))).le) (itp_ge hb (h8 _ h7).ge (h8 _ (h7.trans (Nat.le_succ _))).ge)
    rw [h6] at h5
    have := d0 none x; linarith
  have h3 := sum_le_sum_of_subset_of_nonneg (hS ▸ filter_subset _ _ : S ⊆ Ioo lo hi) fun x _ _ => t0 x
  have h4 : ((S.card : ℕ) : ℝ) ≤ (Ioo lo hi).card := by exact_mod_cast card_le_card (hS ▸ filter_subset _ _ : S ⊆ Ioo lo hi)
  have h5 : (0:ℝ) ≤ ((4*(A*(Qf 0 + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

omit [DecidableEq J] in
/-- **All other deficits up to the cut.** -/
theorem fl_of (nu : LowNum u b T I σ H U A mJ Qf X₀ X₁) (okB : B.Ok A) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L) (hT : 0 < T) (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a)
    (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) {ε ζ κ : ℝ}
    (tgt : ∀ d < 20*(u*b), 16*(u*b) < d → itp b (Z.mnod m θ (baseW (20*u) X₀ X₁) u b) d + itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζ) d)
    (hε : ε + ζ ≤ 1) (k0 : ∀ j, 0 ≤ kf j) (hD : ∀ j z, (D (some j)).load z = B.loadS U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z) (hDn : ∀ z, Z.load hu hb hH hw hL m θ Zs F z ≤ (D none).load z)
    {T₀ : ℕ} (hT₀ : 2*σ + 4*(A*(Qf 0 + 1)) ≤ T₀) {y ϑ ι ε₁ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 8*A*ϑ ≤ 1) (hι : 2*A*ι ≤ 1)
    (h : ∀ j < mJ, T₀ < 6*(A*(2^j*U)) + 2*σ + 2 → (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε₁) ∧ 1/(Qf j : ℝ) ≤ ι)
    (num : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ζ*w - κ ≤ (y * (w - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε₁) * (1 - 6*ϑ) * B.len (-ι)) (lo hi : ℕ) (g1 : T₀ ≤ lo) (g2 : hi + 16*(u*b) ≤ H) :
    (1-(1-ζ+κ))*(Ioo lo hi).card - (40*u+4)*Fintype.card Z.Ed/b ≤ ∑ x ∈ Ioo lo hi, (∑ j, dld (D (some j)) x + dld (D none) x) := by
  have w0 : ∀ d, 0 ≤ itp b (uwE (20*u) X₀ X₁) d ∧ itp b (uwE (20*u) X₀ X₁) d ≤ 1 := fun d => by
    have h2 : ∀ D, 0 ≤ uwE (20*u) X₀ X₁ D ∧ uwE (20*u) X₀ X₁ D ≤ 1 := fun D => by unfold uwE; split_ifs; exacts [⟨uw_nn _, uw_le _⟩, ⟨zero_le_one, le_rfl⟩]
    exact ⟨itp_ge hb (h2 _).1 (h2 _).1, itp_leC hb (h2 _).2 (h2 _).2⟩
  have low : ∀ k, lo < k → k < hi → ζ * itp b (uwE (20*u) X₀ X₁) (H-k) - κ ≤ ∑ j, dld (D (some j)) k := fun k h2 h3 =>
    (num _ (w0 _).1 (w0 _).2).trans (bd_low (D := D) nu okB hb hH k0 (fun j x => hD j _) (by omega) (by omega) hy hϑ hϑ1 hι fun j hj h4 => h j hj (by omega))
  have h2 := supply_full (hu := hu) (hb := hb) (hH := hH) (hw := hw) ok h0 h1 hs hL hT z1 z2 z3 tgt hε (fun d => ∑ j, dld (D (some j)) (H-d)) (lo := lo) (hi := hi) (κ := κ) g2
    (fun k h3 h4 _ => by have := low k h3 h4; dsimp only; rwa [Nat.sub_sub_self (by omega : k ≤ H)]) (fun k h3 h4 h5 => by
      have h6 := low k h3 h4
      have h7 : itp b (uwE (20*u) X₀ X₁) (H-k) = 1 := by
        have h7 : 20*u ≤ (H-k)/b := (Nat.le_div_iff_mul_le hb).2 (by rw [mul_assoc]; exact h5)
        have h8 : ∀ D, 20*u ≤ D → uwE (20*u) X₀ X₁ D = 1 := fun D hD => if_neg (by omega)
        exact le_antisymm (itp_leC hb (h8 _ h7).le (h8 _ (h7.trans (Nat.le_succ _))).le) (itp_ge hb (h8 _ h7).ge (h8 _ (h7.trans (Nat.le_succ _))).ge)
      rw [h7, mul_one] at h6; dsimp only; rwa [Nat.sub_sub_self (by omega : k ≤ H)])
  rw [show 1-(1-ζ+κ) = ζ-κ by ring]
  refine h2.trans (sum_le_sum fun k hk => ?_)
  have hk := mem_Ioo.1 hk
  dsimp only; rw [Nat.sub_sub_self (by omega : k ≤ H)]
  refine add_le_add le_rfl ?_
  unfold dld
  rw [dif_pos (show H - k < H by omega), dif_pos ⟨by omega, by omega⟩]
  exact hDn _

end LargeTrees.LongChains
