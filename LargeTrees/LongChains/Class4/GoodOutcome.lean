import LargeTrees.LongChains.Colouring.GoodOutcome
import LargeTrees.LongChains.Hubs.RowsAndBundles

/-!
# Class 4: one good outcome with hubs

**`good_outcome4`**, **`outc4_exists`**: `good_outcome2` with bundles in the main family (`place_plus`) and with repair lists and pools read off the projection `pj`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical
theorem good_outcome4 (ne re : ℕ) {ce pe εe r₁ : ℝ} (hre : 1 ≤ re) (hce : 1 ≤ ce) (hpe : 0 < pe) (hpe1 : pe ≤ 1) (hεe : 0 < εe) (hr₁ : 0 < r₁) : ∃ U₀ : ℕ, 1 ≤ U₀ ∧
    ∀ {q : ℝ}, 0 < q → q < 1/10000 → ∀ R, 1 ≤ R → ∃ ρ c₁ : ℝ, 0 < ρ ∧ 0 < c₁ ∧
    ∀ (n r : ℕ) {c p₀ ε r₀ εq : ℝ}, 1 ≤ r → 1 ≤ c → 0 < p₀ → p₀ ≤ 1 → 0 < ε → 0 < r₀ → 0 < εq → ∃ z : ℝ, 0 < z ∧ ∃ T₁ : ℕ, 1 ≤ T₁ ∧
    ∀ (hr1 : 1 ≤ r) (hp1 : p₀ ≤ 1) {U H cut N b j₀ m : ℕ}, U₀ ≤ U → T₁ ≤ H → T₁ ≤ b → T₁ ≤ 2^j₀*U → 3*H ≤ 4*cut → 20*N ≤ H → ∀ {K A₀ I A : Type} [Fintype A₀] [Fintype I] [DecidableEq I] [Fintype A] {P₀ : Tr2 H → Law A₀} {base : (Tr2 H → A₀) → Completion.Draw H → Hue}
      {col : Fin 4 × Fin H → (Tr2 H → A₀) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Pal cut q P₀ base col al → ∀ {P : I → Law A} {pj : (I → A) → (Tr2 H → A₀)}, (∀ F : (Tr2 H → A₀) → ℝ, mean (product P) (fun ω => F (pj ω)) = mean (product P₀) F) →
      ∀ (Dz : Fam P H n r c p₀ b) (De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (De' : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (Dl Dl' : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ)) (k : K) (X₁ X₀ : Finset ℕ)
      {Kh : ℕ} {S : Type} [Fintype S] (v : S → Dz.J) (hb : Dz.R → S → Option (Fin Kh)) (Y₀ : Finset (Fin Kh × Fin H)) (avB : Fin Kh × Fin H → (I → A) → Prop) (txB : Fin Kh × Fin H → Finset I) (pxB : Fin Kh × Fin H → ℝ), ∀ (eH : Fin Kh → ℤ) (B : PBun Dz v hb Y₀ avB txB pxB eH) (s0 : 0 ≤ c/b),
      Dz.Tame z → (∀ j, (De j).Free ∧ (De' j).Free ∧ (Dl j).Free ∧ (Dl' j).Free) →
      (∀ h ∈ X₁, (U₀ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₁ ≤ al (0, z) k) →
      (∀ h ∈ X₀, (T₁ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₀ ≤ al (0, z) k) →
      ∃ y : I → A, (Dz.plus v hb Y₀ avB txB pxB eH B hr1 hp1 y s0).Done (pin0 H) (ε*b) ∧ (∀ j < j₀, (De j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < j₀, (De' j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl j).Done y (ε*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl' j).Done y (ε*(2^j*U : ℕ))) ∧
        (∀ h ∈ X₁, r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x (pj y)).card) ∧ (∀ h ∈ X₀, r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x (pj y)).card) ∧ PoolGood cut R N ρ c₁ q εq (base (pj y)) := by
  have h9 : (0:ℝ) < 1/9 := by norm_num
  obtain ⟨ze, ze0, U₁, u1, a1⟩ := place_fams ne re hre hce hpe hpe1 hεe h9
  obtain ⟨U₂, a2⟩ := rep_lists hr₁ h9
  refine ⟨max U₁ U₂, u1.trans (le_max_left _ _), fun {q} hq hq' R hR => ?_⟩
  obtain ⟨ρ, c₁, hρ, hc₁, a3⟩ := pool_good hq hq' R hR h9
  refine ⟨ρ, c₁, hρ, hc₁, fun n r c p₀ ε r₀ εq hr hc hp hp1 hε hr₀ hεq => ?_⟩
  obtain ⟨z, z0, T₁, t1, b1⟩ := place_plus n r hr hc hp hp1 hε h9
  obtain ⟨T₂, -, b2⟩ := place_late n r hr hc hp hp1 hε h9
  obtain ⟨T₃, b3⟩ := rep_lists hr₀ h9
  obtain ⟨T₄, b4⟩ := a3 εq hεq
  refine ⟨z, z0, max (max T₁ T₂) (max T₃ T₄), t1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun hr1 hp1 {U H cut N b j₀ m} hU hH hb hj hcut hN K A₀ I A _ _ _ _ P₀ base col al pal P pj prj Dz De De' Dl Dl' k X₁ X₀ Kh S _ v hbb Y₀ avB txB pxB eH B s0 ht hf hX₁ hX₀ => ?_⟩
  have lift (Q : (Tr2 H → A₀) → Prop) : prob (product P) (fun y => Q (pj y)) = prob (product P₀) Q := prj fun g => if Q g then 1 else 0
  have c1 := b1 b (((le_max_left _ _).trans (le_max_left _ _)).trans hb) P H Kh Dz v hbb Y₀ avB txB pxB hr1 hp1 eH B ht
  have c2 (De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (hf : ∀ j, (De j).Free) : prob (product P) (fun y => ¬ ∀ j < j₀, (De j).Done y (εe*(2^j*U : ℕ))) ≤ 1/9 := by
    refine (prob_mono _ fun y hy => ?_).trans (a1 U ((le_max_left _ _).trans hU) j₀ P H De fun j => Fam.tame_of ze0.le (Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos _) ((u1.trans (le_max_left _ _)).trans hU))) hce (hf j))
    push_neg at hy; exact hy
  have c3 := b2 U j₀ (((le_max_right _ _).trans (le_max_left _ _)).trans hj) m P H
  have rep {r : ℝ} {X : Finset ℕ} (h : prob (product P₀) (fun ω => ∃ h ∈ X, (((RS h).filter fun x => RepOk col k h x ω).card : ℝ) < r^2/60*h) ≤ 1/9) :
      prob (product P) (fun y => ¬ ∀ h ∈ X, r^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x (pj y)).card) ≤ 1/9 := by
    refine (lift fun y => ¬ ∀ h ∈ X, r^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card).trans_le ?_
    refine (prob_mono _ fun y hy => ?_).trans h
    push_neg at hy; exact hy
  have c4 := rep (a2 _ le_rfl pal k X₁ (fun h hh => ⟨(le_max_right _ _).trans (hX₁ h hh).1.1, (hX₁ h hh).1.2⟩) fun h hh => (hX₁ h hh).2)
  have c5 := rep (b3 _ le_rfl pal k X₀ (fun h hh => ⟨((le_max_left _ _).trans (le_max_right _ _)).trans (hX₀ h hh).1.1, (hX₀ h hh).1.2⟩) fun h hh => (hX₀ h hh).2)
  have c6 := (lift fun y => ¬ PoolGood cut R N ρ c₁ q εq (base y)).trans_le (b4 H (((le_max_right _ _).trans (le_max_right _ _)).trans hH) pal hcut hN)
  have d := prob_nor (product P) c1 (prob_nor (product P) (c2 De fun j => (hf j).1) (prob_nor (product P) (c2 De' fun j => (hf j).2.1) (prob_nor (product P) (c3 Dl fun j => (hf j).2.2.1) (prob_nor (product P) (c3 Dl' fun j => (hf j).2.2.2) (prob_nor (product P) c4 (prob_nor (product P) c5 c6))))))
  by_contra hno
  push_neg at hno
  have d1 : prob (product P) (fun _ => True) ≤ 1/9 + (1/9 + (1/9 + (1/9 + (1/9 + (1/9 + (1/9 + 1/9)))))) := by
    refine le_trans (prob_mono _ fun y _ => ?_) d
    rintro ⟨h1, h2, h2', h3, h3', h4, h5, h6⟩
    exact hno y h1 h2 h2' h3 h3' h4 h5 h6
  have d2 : prob (product P) (fun _ => True) = 1 := by
    unfold prob; simp only [if_true]; exact constant _ _
  rw [d2] at d1; norm_num at d1

/-- **Good outcomes exist** for these constants, with hubs. -/
def Outc4 (ne re n r R U₀ T₁ : ℕ) (ce pe εe r₁ q ρ c₁ c p₀ ε r₀ εq zt : ℝ) : Prop := 0 < zt ∧
    ∀ (hr1 : 1 ≤ r) (hp1 : p₀ ≤ 1) {U H cut N b j₀ m : ℕ}, U₀ ≤ U → T₁ ≤ H → T₁ ≤ b → T₁ ≤ 2^j₀*U → 3*H ≤ 4*cut → 20*N ≤ H → ∀ {K A₀ I A : Type} [Fintype A₀] [Fintype I] [DecidableEq I] [Fintype A] {P₀ : Tr2 H → Law A₀} {base : (Tr2 H → A₀) → Completion.Draw H → Hue}
      {col : Fin 4 × Fin H → (Tr2 H → A₀) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Pal cut q P₀ base col al → ∀ {P : I → Law A} {pj : (I → A) → (Tr2 H → A₀)}, (∀ F : (Tr2 H → A₀) → ℝ, mean (product P) (fun ω => F (pj ω)) = mean (product P₀) F) →
      ∀ (Dz : Fam P H n r c p₀ b) (De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (De' : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (Dl Dl' : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ)) (k : K) (X₁ X₀ : Finset ℕ)
      {Kh : ℕ} {S : Type} [Fintype S] (v : S → Dz.J) (hb : Dz.R → S → Option (Fin Kh)) (Y₀ : Finset (Fin Kh × Fin H)) (avB : Fin Kh × Fin H → (I → A) → Prop) (txB : Fin Kh × Fin H → Finset I) (pxB : Fin Kh × Fin H → ℝ), ∀ (eH : Fin Kh → ℤ) (B : PBun Dz v hb Y₀ avB txB pxB eH) (s0 : 0 ≤ c/b),
      Dz.Tame zt → (∀ j, (De j).Free ∧ (De' j).Free ∧ (Dl j).Free ∧ (Dl' j).Free) →
      (∀ h ∈ X₁, (U₀ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₁ ≤ al (0, z) k) →
      (∀ h ∈ X₀, (T₁ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₀ ≤ al (0, z) k) →
      ∃ y : I → A, (Dz.plus v hb Y₀ avB txB pxB eH B hr1 hp1 y s0).Done (pin0 H) (ε*b) ∧ (∀ j < j₀, (De j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < j₀, (De' j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl j).Done y (ε*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl' j).Done y (ε*(2^j*U : ℕ))) ∧
        (∀ h ∈ X₁, r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x (pj y)).card) ∧ (∀ h ∈ X₀, r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x (pj y)).card) ∧ PoolGood cut R N ρ c₁ q εq (base (pj y))

theorem outc4_exists (ne re : ℕ) {ce pe εe r₁ : ℝ} (hre : 1 ≤ re) (hce : 1 ≤ ce) (hpe : 0 < pe) (hpe1 : pe ≤ 1) (hεe : 0 < εe) (hr₁ : 0 < r₁) : ∃ U₀ : ℕ, 1 ≤ U₀ ∧
    ∀ {q : ℝ}, 0 < q → q < 1/10000 → ∀ R, 1 ≤ R → ∃ ρ c₁ : ℝ, 0 < ρ ∧ 0 < c₁ ∧
    ∀ (n r : ℕ) {c p₀ ε r₀ εq : ℝ}, 1 ≤ r → 1 ≤ c → 0 < p₀ → p₀ ≤ 1 → 0 < ε → 0 < r₀ → 0 < εq → ∃ zt : ℝ, 0 < zt ∧ ∃ T₁ : ℕ, 1 ≤ T₁ ∧ Outc4 ne re n r R U₀ T₁ ce pe εe r₁ q ρ c₁ c p₀ ε r₀ εq zt := by
  obtain ⟨U₀, u0, h⟩ := good_outcome4 ne re hre hce hpe hpe1 hεe hr₁
  refine ⟨U₀, u0, fun hq hq' R hR => ?_⟩
  obtain ⟨ρ, c₁, h1, h2, h3⟩ := h hq hq' R hR
  refine ⟨ρ, c₁, h1, h2, fun n r c p₀ ε r₀ εq a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  obtain ⟨zt, z0, T₁, t1, h4⟩ := h3 n r a1 a2 a3 a4 a5 a6 a7
  exact ⟨zt, z0, T₁, t1, z0, h4⟩
end LargeTrees.LongChains
