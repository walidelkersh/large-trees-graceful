import LargeTrees.Completion.Main
import LargeTrees.LongChains.Gadgets.CentreChoices
import LargeTrees.LongChains.Gadgets.ParityGadget
import LargeTrees.LongChains.Pools.Sizes

/-!
# Classes 3/4: one good outcome of the palette

`pool_good`: the pools are good with high probability. **`good_outcome`**: one draw for which all families are placed, all repair lists are long and the pools are good.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion Filter RandomTree.Colour
open scoped Classical Topology

/-- Everything that the greedy steps and the holes need from the pools. -/
structure PoolGood {H : ℕ} (cut R N : ℕ) (ρ c₁ q ε : ℝ) (g : Completion.Draw H → Hue) : Prop where
  good : CompletionGood ρ g
  one : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => x ∈ Pl g ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut g) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card
  gad : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl g ∧ H - x ∈ Pl g ∧ H - 1 - x ∈ Pl g) ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut g) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card
  par : ∀ c < H, ∀ ε < 2, c₁*H ≤ ((range H).filter fun x : ℕ => x % 2 = ε ∧ (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl g ∧ H - x ∈ Pl g ∧ H - 1 - x ∈ Pl g) ∧ ((c:ℤ) - x).natAbs ∈ Dl cut g).card
  nE : ((initE g).card : ℝ) ≤ 2*(q*H) + ε*H
  nP : 6*(q*H) ≤ (initP g).card + ε*H
  nD : 7*(q*H) ≤ (initD g).card + ε*H

/-- Union bound for two events. -/
theorem prob_nor {B : Type} [Fintype B] (p : Law B) {U V : B → Prop} {x y : ℝ} (h1 : prob p (fun ω => ¬ U ω) ≤ x) (h2 : prob p (fun ω => ¬ V ω) ≤ y) : prob p (fun ω => ¬ (U ω ∧ V ω)) ≤ x + y := by
  refine le_trans (le_trans (mono p fun ω => ?_) (add p _ _).le) (add_le_add h1 h2)
  dsimp only
  by_cases hU : U ω <;> by_cases hV : V ω <;> simp [hU, hV]

/-- Union bound for two bad events. -/
theorem prob_or2 {B : Type} [Fintype B] (p : Law B) {U V : B → Prop} {x y : ℝ} (h1 : prob p U ≤ x) (h2 : prob p V ≤ y) : prob p (fun ω => U ω ∨ V ω) ≤ x + y := by
  refine le_trans (le_trans (mono p fun ω => ?_) (add p _ _).le) (add_le_add h1 h2)
  dsimp only
  by_cases hU : U ω <;> by_cases hV : V ω <;> simp [hU, hV]

/-- Events of the pools have the probability of the pool law. -/
theorem pal_prob {H cut : ℕ} {q : ℝ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}
    (pal : Pal cut q P base col al) (Q : (Completion.Draw H → Hue) → Prop) : prob (product P) (fun ω => Q (base ω)) = prob (poolProd H q) Q := pal.law fun g => if Q g then 1 else 0

theorem pool_good {q η : ℝ} (hq : 0 < q) (hq' : q < 1/10000) (R : ℕ) (hR : 1 ≤ R) (hη : 0 < η) : ∃ ρ c₁ : ℝ, 0 < ρ ∧ 0 < c₁ ∧ ∀ ε, 0 < ε → ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ {cut N : ℕ} {K A : Type} [Fintype A] {P : Tr2 H → Law A}
    {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Pal cut q P base col al → 3*H ≤ 4*cut → 20*N ≤ H →
    prob (product P) (fun ω => ¬ PoolGood cut R N ρ c₁ q ε (base ω)) ≤ η := by
  have h5 : 0 < η/5 := by positivity
  obtain ⟨hF, ρ, hρ, hG⟩ := bare_path_completion q hq hq'
  obtain ⟨c₁, p1, H₁, h1⟩ := one_lists hq (by linarith) R hR h5
  obtain ⟨c₂, p2, H₂, h2⟩ := gad_lists hq (by linarith) R hR h5
  obtain ⟨c₃, p3, H₃, h3⟩ := gad_par_lists hq (by linarith) h5
  refine ⟨ρ, min c₁ (min c₂ c₃), hρ, lt_min p1 (lt_min p2 p3), fun ε hε => ?_⟩
  have h4 := pool_counts hq hq' hε
  obtain ⟨H₄, h6⟩ := eventually_atTop.1 (hF.and ((hG.eventually (ge_mem_nhds h5)).and (h4.eventually (ge_mem_nhds h5))))
  refine ⟨max (max H₁ H₂) (max H₃ H₄), fun H hH cut N K A _ P base col al pal hc hN => ?_⟩
  obtain ⟨f1, f2, f3⟩ := h6 H ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have a1 := h1 H ((le_max_left _ _).trans ((le_max_left _ _).trans hH)) f1 pal hc hN
  have a2 := h2 H ((le_max_right _ _).trans ((le_max_left _ _).trans hH)) f1 pal hc hN
  have a3 := h3 H ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) f1 pal hc
  have a4 := (pal_good pal ρ).le.trans f2
  have a5 : prob (product P) (fun ω => ¬ (((initE (base ω)).card : ℝ) ≤ 2*(q*H) + ε*H ∧ 6*(q*H) ≤ (initP (base ω)).card + ε*H ∧ 7*(q*H) ≤ (initD (base ω)).card + ε*H)) ≤ η/5 :=
    (pal_prob pal fun g => ¬ (((initE g).card : ℝ) ≤ 2*(q*H) + ε*H ∧ 6*(q*H) ≤ (initP g).card + ε*H ∧ 7*(q*H) ≤ (initD g).card + ε*H)).le.trans f3
  have H0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have m1 : min c₁ (min c₂ c₃)*H ≤ c₁*H := mul_le_mul_of_nonneg_right (min_le_left _ _) H0
  have m2 : min c₁ (min c₂ c₃)*H ≤ c₂*H := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) H0
  have m3 : min c₁ (min c₂ c₃)*H ≤ c₃*H := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) H0
  refine (prob_mono _ fun ω hω => ?_).trans ((prob_or2 (product P) a4 (prob_or2 (product P) a5 (prob_or2 (product P) a1 (prob_or2 (product P) a2 a3)))).trans (by linarith))
  by_contra h
  rw [not_or, not_or, not_or, not_or, not_not, not_not] at h
  obtain ⟨g1, ⟨g2, g3, g4⟩, g5, g6, g7⟩ := h
  exact hω ⟨g1, fun C hC hC' => not_lt.1 fun h => g5 ⟨C, hC, hC', h.trans_le m1⟩, fun C hC hC' => not_lt.1 fun h => g6 ⟨C, hC, hC', h.trans_le m2⟩, fun c hc ε hε => not_lt.1 fun h => g7 ⟨c, hc, ε, hε, h.trans_le m3⟩, g2, g3, g4⟩
/-- Placing the families of the later scales. -/
theorem place_late (n r : ℕ) {c p₀ ε η : ℝ} (hr : 1 ≤ r) (hc : 1 ≤ c) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hε : 0 < ε) (hη : 0 < η) : ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∀ U j₀ : ℕ, U₀ ≤ 2^j₀*U → ∀ (m : ℕ) {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → Law A) (H : ℕ) (D : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ)), (∀ j, (D j).Free) → prob (product P) (fun y => ¬ ∀ j < m, j₀ ≤ j → (D j).Done y (ε*(2^j*U : ℕ))) ≤ η := by
  obtain ⟨z, z0, U₀, h1, h⟩ := place_fams n r hr hc hp hp1 hε hη
  refine ⟨U₀, h1, fun U j₀ hU m I A _ _ _ P H D hD => ?_⟩
  have e (j : ℕ) : 2^(j₀+j)*U = 2^j*(2^j₀*U) := by rw [pow_add]; ring
  have key {B B' : ℝ} (hB : B = B') (D : Fam P H n r c p₀ B) (y : I → A) (x : ℝ) : (hB ▸ D : Fam P H n r c p₀ B').Done y x ↔ D.Done y x := by subst hB; rfl
  have key' {B B' : ℝ} (hB : B = B') (D : Fam P H n r c p₀ B) (h : D.Free) : (hB ▸ D : Fam P H n r c p₀ B').Free := by subst hB; exact h
  have e' (j : ℕ) : ((2^(j₀+j)*U : ℕ) : ℝ) = ((2^j*(2^j₀*U) : ℕ) : ℝ) := congrArg _ (e j)
  refine (prob_mono _ fun y hy => ?_).trans (h _ hU m P H (fun j => (e' j ▸ D (j₀+j) : Fam P H n r c p₀ ((2^j*(2^j₀*U) : ℕ) : ℝ))) fun j => Fam.tame_of z0.le (Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos _) (h1.trans hU))) hc (key' (e' j) _ (hD _)))
  push_neg at hy
  obtain ⟨j, hj, hj', h2⟩ := hy
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj'
  refine ⟨i, by omega, fun h3 => h2 ?_⟩
  have h4 := (key (e' i) (D (j₀+i)) y _).1 h3
  rw [← e i] at h4; exact h4

set_option maxHeartbeats 1600000 in

/-- **Good outcome for two series of families** (Class 4: paths and contacts). -/
theorem good_outcome2 (ne re : ℕ) {ce pe εe r₁ : ℝ} (hre : 1 ≤ re) (hce : 1 ≤ ce) (hpe : 0 < pe) (hpe1 : pe ≤ 1) (hεe : 0 < εe) (hr₁ : 0 < r₁) : ∃ U₀ : ℕ, 1 ≤ U₀ ∧
    ∀ {q : ℝ}, 0 < q → q < 1/10000 → ∀ R, 1 ≤ R → ∃ ρ c₁ : ℝ, 0 < ρ ∧ 0 < c₁ ∧
    ∀ (n r : ℕ) {c p₀ ε r₀ εq : ℝ}, 1 ≤ r → 1 ≤ c → 0 < p₀ → p₀ ≤ 1 → 0 < ε → 0 < r₀ → 0 < εq → ∃ z : ℝ, 0 < z ∧ ∃ T₁ : ℕ, 1 ≤ T₁ ∧
    ∀ {U H cut N b j₀ m : ℕ}, U₀ ≤ U → T₁ ≤ H → T₁ ≤ b → T₁ ≤ 2^j₀*U → 3*H ≤ 4*cut → 20*N ≤ H → ∀ {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue}
      {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Pal cut q P base col al →
      ∀ (Dz : Fam P H n r c p₀ b) (De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (De' : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (Dl Dl' : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ)) (k : K) (X₁ X₀ : Finset ℕ),
      Dz.Tame z → (∀ j, (De j).Free ∧ (De' j).Free ∧ (Dl j).Free ∧ (Dl' j).Free) →
      (∀ h ∈ X₁, (U₀ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₁ ≤ al (0, z) k) →
      (∀ h ∈ X₀, (T₁ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₀ ≤ al (0, z) k) →
      ∃ y : Tr2 H → A, Dz.Done y (ε*b) ∧ (∀ j < j₀, (De j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < j₀, (De' j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl j).Done y (ε*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl' j).Done y (ε*(2^j*U : ℕ))) ∧
        (∀ h ∈ X₁, r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card) ∧ (∀ h ∈ X₀, r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card) ∧ PoolGood cut R N ρ c₁ q εq (base y) := by
  have h9 : (0:ℝ) < 1/9 := by norm_num
  obtain ⟨ze, ze0, U₁, u1, a1⟩ := place_fams ne re hre hce hpe hpe1 hεe h9
  obtain ⟨U₂, a2⟩ := rep_lists hr₁ h9
  refine ⟨max U₁ U₂, u1.trans (le_max_left _ _), fun {q} hq hq' R hR => ?_⟩
  obtain ⟨ρ, c₁, hρ, hc₁, a3⟩ := pool_good hq hq' R hR h9
  refine ⟨ρ, c₁, hρ, hc₁, fun n r c p₀ ε r₀ εq hr hc hp hp1 hε hr₀ hεq => ?_⟩
  obtain ⟨z, z0, T₁, t1, b1⟩ := place_one n r hr hc hp hp1 hε h9
  obtain ⟨T₂, -, b2⟩ := place_late n r hr hc hp hp1 hε h9
  obtain ⟨T₃, b3⟩ := rep_lists hr₀ h9
  obtain ⟨T₄, b4⟩ := a3 εq hεq
  refine ⟨z, z0, max (max T₁ T₂) (max T₃ T₄), t1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun {U H cut N b j₀ m} hU hH hb hj hcut hN K A _ P base col al pal Dz De De' Dl Dl' k X₁ X₀ ht hf hX₁ hX₀ => ?_⟩
  have c1 := b1 b (((le_max_left _ _).trans (le_max_left _ _)).trans hb) P H Dz ht
  have c2 (De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (hf : ∀ j, (De j).Free) : prob (product P) (fun y => ¬ ∀ j < j₀, (De j).Done y (εe*(2^j*U : ℕ))) ≤ 1/9 := by
    refine (prob_mono _ fun y hy => ?_).trans (a1 U ((le_max_left _ _).trans hU) j₀ P H De fun j => Fam.tame_of ze0.le (Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos _) ((u1.trans (le_max_left _ _)).trans hU))) hce (hf j))
    push_neg at hy; exact hy
  have c3 := b2 U j₀ (((le_max_right _ _).trans (le_max_left _ _)).trans hj) m P H
  have rep {r : ℝ} {X : Finset ℕ} (h : prob (product P) (fun ω => ∃ h ∈ X, (((RS h).filter fun x => RepOk col k h x ω).card : ℝ) < r^2/60*h) ≤ 1/9) :
      prob (product P) (fun y => ¬ ∀ h ∈ X, r^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card) ≤ 1/9 := by
    refine (prob_mono _ fun y hy => ?_).trans h
    push_neg at hy; exact hy
  have c4 := rep (a2 _ le_rfl pal k X₁ (fun h hh => ⟨(le_max_right _ _).trans (hX₁ h hh).1.1, (hX₁ h hh).1.2⟩) fun h hh => (hX₁ h hh).2)
  have c5 := rep (b3 _ le_rfl pal k X₀ (fun h hh => ⟨((le_max_left _ _).trans (le_max_right _ _)).trans (hX₀ h hh).1.1, (hX₀ h hh).1.2⟩) fun h hh => (hX₀ h hh).2)
  have c6 := b4 H (((le_max_right _ _).trans (le_max_right _ _)).trans hH) pal hcut hN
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

/-- **One good outcome.** Constants of the early scales first, then the pools, then the constants of the later scales and of the main rows. -/
theorem good_outcome (ne re : ℕ) {ce pe εe r₁ : ℝ} (hre : 1 ≤ re) (hce : 1 ≤ ce) (hpe : 0 < pe) (hpe1 : pe ≤ 1) (hεe : 0 < εe) (hr₁ : 0 < r₁) : ∃ U₀ : ℕ, 1 ≤ U₀ ∧
    ∀ {q : ℝ}, 0 < q → q < 1/10000 → ∀ R, 1 ≤ R → ∃ ρ c₁ : ℝ, 0 < ρ ∧ 0 < c₁ ∧
    ∀ (n r : ℕ) {c p₀ ε r₀ εq : ℝ}, 1 ≤ r → 1 ≤ c → 0 < p₀ → p₀ ≤ 1 → 0 < ε → 0 < r₀ → 0 < εq → ∃ z : ℝ, 0 < z ∧ ∃ T₁ : ℕ, 1 ≤ T₁ ∧
    ∀ {U H cut N b j₀ m : ℕ}, U₀ ≤ U → T₁ ≤ H → T₁ ≤ b → T₁ ≤ 2^j₀*U → 3*H ≤ 4*cut → 20*N ≤ H → ∀ {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue}
      {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Pal cut q P base col al →
      ∀ (Dz : Fam P H n r c p₀ b) (De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (Dl : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ)) (k : K) (X₁ X₀ : Finset ℕ),
      Dz.Tame z → (∀ j, (De j).Free ∧ (Dl j).Free) →
      (∀ h ∈ X₁, (U₀ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₁ ≤ al (0, z) k) →
      (∀ h ∈ X₀, (T₁ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₀ ≤ al (0, z) k) →
      ∃ y : Tr2 H → A, Dz.Done y (ε*b) ∧ (∀ j < j₀, (De j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl j).Done y (ε*(2^j*U : ℕ))) ∧
        (∀ h ∈ X₁, r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card) ∧ (∀ h ∈ X₀, r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card) ∧ PoolGood cut R N ρ c₁ q εq (base y) := by
  obtain ⟨U₀, u0, h⟩ := good_outcome2 ne re hre hce hpe hpe1 hεe hr₁
  refine ⟨U₀, u0, fun hq hq' R hR => ?_⟩
  obtain ⟨ρ, c₁, h1, h2, h3⟩ := h hq hq' R hR
  refine ⟨ρ, c₁, h1, h2, fun n r c p₀ ε r₀ εq hr hc hp hp1 hε hr₀ hεq => ?_⟩
  obtain ⟨z, z0, T₁, t1, h4⟩ := h3 n r hr hc hp hp1 hε hr₀ hεq
  refine ⟨z, z0, T₁, t1, fun g1 g2 g3 g4 g5 g6 _ _ _ _ _ _ _ pal Dz De Dl k X₁ X₀ ht hf hX₁ hX₀ => ?_⟩
  obtain ⟨y, y1, y2, -, y3, -, y4⟩ := h4 g1 g2 g3 g4 g5 g6 pal Dz De De Dl Dl k X₁ X₀ ht (fun j => ⟨(hf j).1, (hf j).1, (hf j).2, (hf j).2⟩) hX₁ hX₀
  exact ⟨y, y1, y2, y3, y4⟩

end LargeTrees.LongChains
