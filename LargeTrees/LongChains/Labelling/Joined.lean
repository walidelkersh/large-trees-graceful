import LargeTrees.LongChains.Colouring.AllFamilies
import LargeTrees.LongChains.Labelling.CountHypothesis
import LargeTrees.LongChains.Labelling.ForcedPartBounds
import LargeTrees.LongChains.Labelling.Main

/-!
# Classes 3/4: the labelling side, joined

`SideNum`: all inequalities between the constants of the finishing steps. **`side_of`**: roles of the packets (for the shapes `S` of the families), the state after the forced part, the families with one good outcome, and the supply of long lengths give the complete labelling with mirrored gadgets.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ}

theorem Fam.load_nn (D : Fam P H n r c p₀ b) (z : Fin 4 × Fin H) : 0 ≤ D.load z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _

theorem Fam.load_one (D : Fam P H n r c p₀ b) {z : Fin 4 × Fin H} (hz : z ∈ D.X₀) : D.load z ≤ 1 := (D.cap z hz).trans (D.p1 z hz)

/-- Every load is bounded by a constant. -/
theorem Fam.load_le (D : Fam P H n r c p₀ b) (hb : 0 < b) (hc : 0 ≤ c) (z : Fin 4 × Fin H) : D.load z ≤ 2*(r*c)^2 := by
  have h1 : D.load z ≤ ∑ _ρ : D.R, ∑ _q : D.Req, c*(2*(c/b)) := sum_le_sum fun ρ _ => sum_le_sum fun q _ => (D.spr ρ).one (div_nonneg hc hb.le) (D.ind ρ) q z
  rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h0 : 0 ≤ c*(2*(c/b)) := by positivity
  refine h1.trans ((mul_le_mul D.cR (mul_le_mul_of_nonneg_right (Nat.cast_le.2 D.cQ) h0) (by positivity) (by positivity)).trans_eq ?_)
  field_simp; ring
end

/-- Request map of a list of shapes. -/
abbrev fS {K : Type} (S : K → Shp) (ρ : (k : K) × (S k).R) : (S ρ.1).Req → Rq (S ρ.1).J := (S ρ.1).f ρ.2

/-- Errors of the families. -/
def erS (εe εD : ℝ) (b U j₀ mJ : ℕ) : Option (Fin mJ) → ℝ
  | none => εD*b
  | some j => (if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ)

/-- **Constants of the finishing steps.** `qB`, `qZ`: requests of a bundle, of a main row; `yc`: number of spike labels; `nI`, `nS`: holes, forced packets; `εB`: error of the late bundles, `nW`: packets of the rows that are not placed, `nF`: those lost to labels fixed in advance. -/
structure SideNum (u b T H σ U A n Nb sb mJ j₀ j₁ qB qZ X yc U₀ T₁ Te T₀ m nW W nF G₀ nT nI nS kB : ℕ) (Nw sw : ℕ → ℕ) (εe εD εB δe δl ηe ηl κe κl Ee E₀ C₁ r₀ r₁ ρ c₁ qh ε e₀ : ℝ) : Prop where
  σT : 2*σ + 2 ≤ T
  Tu : 3*T ≤ 2*(u*b)
  Uσ : U ≤ 2*σ + 1
  δe0 : 0 ≤ δe
  δl0 : 0 ≤ δl
  ηe0 : 0 ≤ ηe
  ηl0 : 0 ≤ ηl
  κe0 : 0 ≤ κe
  κl0 : 0 ≤ κl
  E0 : 0 ≤ E₀
  Ee0 : 0 ≤ Ee
  σ0 : 0 < 2*σ
  C0 : 0 ≤ C₁
  εe0 : 0 ≤ εe
  εD0 : 0 ≤ εD
  sw1 : ∀ j, 0 < sw j ∧ (sw j : ℝ) ≤ δe*(2^j*U : ℕ)
  sw2 : ∀ j, j₁ ≤ j → (sw j : ℝ) ≤ δl*(2^j*U : ℕ)
  sb1 : 0 < sb ∧ (sb : ℝ) ≤ δe*T ∧ (sb : ℝ) ≤ δl*T
  wide : ∀ j < mJ, 6*(A*(2^j*U)) + 2*σ + 2 < Nw j*sw j
  wideb : H < Nb*sb
  err : ∀ j < mJ, Nw j*((if j < j₀ then εe else εB)*(2^j*U : ℕ) + qB*(3 + if X ≤ 3*(A*(2^j*U)) + σ + 1 then yc else 0 : ℕ)) ≤ ηe*(2^j*U : ℕ)
  errl : ∀ j < mJ, j₁ ≤ j → Nw j*((if j < j₀ then εe else εB)*(2^j*U : ℕ) + qB*(3 + if X ≤ 3*(A*(2^j*U)) + σ + 1 then yc else 0 : ℕ)) ≤ ηl*(2^j*U : ℕ)
  errb : Nb*(εD*b + qZ*(3 + yc : ℕ)) ≤ ηe*T ∧ Nb*(εD*b + qZ*(3 + yc : ℕ)) ≤ ηl*T
  zero : ∀ j < j₁, 6*(A*(2^j*U)) + 2*σ + 2 ≤ T₀
  T0 : 3*T₀ + 6 ≤ 2*Te
  Te1 : 3*Te < 5*T
  U0 : U₀ ≤ 2*σ + 1
  T1 : T₁ ≤ Te
  m1 : (Te + 1 : ℝ) + (κl + 3*(2*δl + ηl))*H + (E₀ + C₁) ≤ m
  a1 : 2*(κe + 3*(2*δe + ηe)) ≤ r₁^2/240
  a2 : 2*Ee + 7 ≤ r₁^2/240*(2*σ)
  a3 : (2*yc : ℝ) ≤ r₁^2/240*X
  b1 : 2*(κl + 3*(2*δl + ηl)) ≤ r₀^2/240
  b2 : 2*(E₀ + C₁) + 3 + 2*yc ≤ r₀^2/240*Te
  nU1 : n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)))*W + nF ≤ nW
  nT1 : G₀ + 2*m + nW ≤ nT
  big : (((2*(kB+1)+3)*((2*(kB+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + nS) + 2*(kB+1+1)*((kB+1+1)*(3*nT+1))) : ℕ) : ℝ) < c₁*H
  n1 : 2*(qh*H) + ε*H + 2*(nW : ℕ) ≤ 2*nI + e₀
  n2 : (6*nI : ℝ) + ε*H ≤ 6*(qh*H) + e₀
  n3 : (7*nI : ℝ) + ε*H ≤ 7*(qh*H) + e₀
  n4 : ((3*(3*nT+1) + nS : ℕ) : ℝ) ≤ e₀
  n5 : (((kB+1)*(3*nT) + 1 + (4*H/5 - 16*(u*b)) : ℕ) : ℝ) ≤ e₀
  he : 3*e₀ ≤ ρ*H

/-- Bound for the packets of a row: `W` for the main rows, `Wb` for the bundles. -/
def wS {mJ : ℕ} (W Wb : ℕ) : Option (Fin mJ) → ℕ
  | none => W
  | some _ => Wb

/-- **Numbers for the labels fixed in advance**: `y₂` labels and lengths of depth between `X₂` and `6X₂`, below the window of the main rows. They only hit bundles of late scales; `εB`: error of these scales, `nF`: packets of the bundles lost.
The size of the main rows does not occur, so these labels may be chosen before the main rows. -/
structure FrzNum (U A σ T j₀ qB X₂ y₂ mJ n Wb nF : ℕ) (εD εB r₀ r₁ : ℝ) : Prop where
  e1 : εD ≤ εB
  up : 6*X₂ + 2 ≤ T
  lo : ∀ j < j₀, 6*(A*(2^j*U)) + 2*σ + 2 < X₂
  hi : ∀ j, X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 → εD*(2^j*U : ℕ) + ((qB:ℝ)+1)*y₂ ≤ εB*(2^j*U : ℕ)
  bl : (2*y₂ : ℝ) < r₀^2/240*X₂ ∧ (2*y₂ : ℝ) < r₁^2/240*X₂
  lost : n*(∑ j : Fin mJ, if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ else 0)*Wb ≤ nF

/-- Error of a scale with the labels fixed in advance. -/
theorem FrzNum.ce {U A σ T j₀ qB X₂ y₂ mJ n Wb nF : ℕ} {εD εB r₀ r₁ : ℝ} (f : FrzNum U A σ T j₀ qB X₂ y₂ mJ n Wb nF εD εB r₀ r₁) {εe : ℝ} {j r q h sp : ℕ} (hq : q ≤ qB+1) (hr : r ≤ q) (hh : h ≤ sp + if X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 then y₂ else 0) :
    (if j < j₀ then εe else εD)*(2^j*U : ℕ) + r*h ≤ (if j < j₀ then εe else εB)*(2^j*U : ℕ) + q*(sp : ℕ) := by
  have p0 : (0:ℝ) ≤ ((2^j*U : ℕ):ℝ) := Nat.cast_nonneg _
  have h1 : (r:ℝ)*h ≤ q*((sp + if X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 then y₂ else 0 : ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul hr hh
  by_cases g : X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2
  · have g1 : ¬ j < j₀ := fun g1 => absurd (f.lo j g1) (not_lt.2 g)
    rw [if_pos g, Nat.cast_add] at h1
    rw [if_neg g1, if_neg g1]
    have h2 := f.hi j g
    have h3 : (q:ℝ)*y₂ ≤ ((qB:ℝ)+1)*y₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)
    linarith
  · rw [if_neg g, add_zero] at h1
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ p0) h1
    split_ifs; exacts [le_rfl, f.e1]

/-- **Packets of all rows that are lost.** -/
theorem FrzNum.rows {U A σ T j₀ qB X₂ y₂ mJ n W Wb nF b yc : ℕ} {εe εD εB r₀ r₁ : ℝ} (f : FrzNum U A σ T j₀ qB X₂ y₂ mJ n Wb nF εD εB r₀ r₁) (hW : Wb ≤ W) (e0 : 0 ≤ εe) (d0 : 0 ≤ εD) {hit : Option (Fin mJ) → ℕ} (h0 : hit none ≤ 3 + yc)
    (h1 : ∀ j : Fin mJ, hit (some j) ≤ (3 + yc) + if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ else 0) :
    ∑ k, n*(erS εe εD b U j₀ mJ k + hit k)*(wS W Wb k : ℕ) ≤ n*((εD*b + (3 + yc : ℕ)) + ∑ j : Fin mJ, ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ)))*W + nF := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hW' : (Wb:ℝ) ≤ W := by exact_mod_cast hW
  have h2 : ∀ j : Fin mJ, n*(erS εe εD b U j₀ mJ (some j) + hit (some j))*(Wb:ℝ) ≤ n*((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) + (3 + yc : ℕ))*W + n*((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ else 0 : ℕ):ℝ)*Wb := fun j => by
    have h3 : (0:ℝ) ≤ (if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ) := mul_nonneg (by split_ifs <;> assumption) (Nat.cast_nonneg _)
    have h4 : (hit (some j) : ℝ) ≤ (3 + yc : ℕ) + ((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ else 0 : ℕ):ℝ) := by exact_mod_cast h1 j
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left h4 ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ))) n0) (Nat.cast_nonneg (α := ℝ) Wb)
    have h6 := mul_le_mul_of_nonneg_left hW' (mul_nonneg n0 (add_nonneg h3 (Nat.cast_nonneg (3 + yc))))
    refine h5.trans ?_
    rw [← add_assoc, mul_add (n:ℝ), add_mul _ _ (Wb:ℝ)]; exact add_le_add_right h6 _
  have h3 : n*(erS εe εD b U j₀ mJ none + hit none)*(W:ℝ) ≤ n*(εD*b + (3 + yc : ℕ))*W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.2 h0) _) n0) (Nat.cast_nonneg _)
  have h4 : ∑ j : Fin mJ, n*((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ else 0 : ℕ):ℝ)*Wb ≤ nF := by
    rw [← sum_mul, ← mul_sum]; exact_mod_cast f.lost
  rw [Fintype.sum_option]
  refine (add_le_add h3 (sum_le_sum fun j _ => h2 j)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, mul_add (n:ℝ) (εD*b + _), add_mul _ _ (W:ℝ), ← add_assoc]
  exact add_le_add_left h4 _

/-- Pairs blocked by them. -/
theorem FrzNum.pr {U A σ T j₀ qB X₂ y₂ mJ n Wb nF : ℕ} {εD εB r₀ r₁ : ℝ} (f : FrzNum U A σ T j₀ qB X₂ y₂ mJ n Wb nF εD εB r₀ r₁) (h : ℕ) : ∃ Bz : ℝ, ((if X₂ ≤ h then 2*y₂ else 0 : ℕ):ℝ) = Bz ∧ (Bz = 0 ∨ Bz < r₀^2/240*h ∧ Bz < r₁^2/240*h) := by
  refine ⟨_, rfl, ?_⟩
  split_ifs with g
  · have g : (X₂:ℝ) ≤ h := by exact_mod_cast g
    refine .inr ⟨?_, ?_⟩ <;> push_cast
    · exact f.bl.1.trans_le (mul_le_mul_of_nonneg_left g (by positivity))
    · exact f.bl.2.trans_le (mul_le_mul_of_nonneg_left g (by positivity))
  · exact .inl Nat.cast_zero

variable {V 𝓛 Γ Ix : Type} [Fintype V] [Fintype 𝓛] [Fintype Γ] [Fintype Ix] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
  {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {B : Bun J E}
  {u b' T σ U A I n r Nb sb mJ j₀ j₁ qB qZ X yc U₀ T₁ Te T₀ m nW W nF G₀ nT nS kB : ℕ} {Nw sw Qf : ℕ → ℕ} {η : ℕ → ℝ} {X₂ y₂ Wb : ℕ} {εB : ℝ} {c p₀ εe εD δe δl ηe ηl κe κl Ee E₀ r₀ r₁ ρ c₁ qh ε e₀ : ℝ}

/-- The lists are longer than twice the missing lengths and the blocked pairs. -/
theorem num_arith {h X yc bl Bz K : ℝ} {κ E r s : ℝ} (hbl : bl ≤ K + (if X ≤ h then 2*yc else 0) + Bz) (hB : Bz = 0 ∨ Bz < r^2/240*h) (hh : s ≤ h) (a1 : 2*κ ≤ r^2/240) (a2 : 2*E + K ≤ r^2/240*s) (hE : 0 < 2*E + K) (a3 : X ≤ h → 2*yc ≤ r^2/240*h) (hh0 : 0 ≤ h) :
    2*(κ*h + E) + bl < r^2/60*h := by
  have sq1 : 0 ≤ r^2/240 := by positivity
  have g1 := mul_le_mul_of_nonneg_right a1 hh0
  have g2 := a2.trans (mul_le_mul_of_nonneg_left hh sq1)
  have g4 : 0 < r^2/240*h := by linarith
  have g3 : (if X ≤ h then 2*yc else 0) ≤ r^2/240*h := by
    split_ifs with h5
    · exact a3 h5
    · exact g4.le
  have g5 : r^2/60*h = 4*(r^2/240*h) := by ring
  rw [g5]; rcases hB with hB | hB <;> linarith

set_option maxHeartbeats 1600000 in
/-- **The labelling side.** -/
theorem side_of (hb : 0 < b') (hH : 20*(u*b') + 2*T = H) (hI : I + 2*σ = H) (okB : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Qf j ≤ 2^j*U) (hc : 0 ≤ c)
    (nu : SideNum u b' T H σ U A n Nb sb mJ j₀ j₁ qB qZ X yc U₀ T₁ Te T₀ m nW W nF G₀ nT (Fintype.card Ix) nS kB Nw sw εe εD εB δe δl ηe ηl κe κl Ee E₀ (2*(r*c)^2) r₀ r₁ ρ c₁ qh ε e₀) (hNw : ∀ j, Nw j ≤ n) (hNb : Nb ≤ n) (hkB : 1 ≤ kB)
    -- the tree
    (hV : Fintype.card V = H) (fr : Frs H N a b t rk) (ga : Gads ctr sd) {S : Option (Fin mJ) → Shp} {pv : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).Req → 𝓛} {S₀ : Finset V} {q₀ : V → ℕ} (pk : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fS S) pv lk)
    {v : ℕ → Bool → V} {e : ℕ → 𝓛} {uh : Ix → Fin 8 → V} {ed : Ix → Fin 7 → 𝓛} {ow : Ix → (k : Option (Fin mJ)) × (S k).R} {γ₀ : Γ} {pt : V → Option (Prt ((k : Option (Fin mJ)) × (S k).R))}
    (R : Roles a b (fS S) pv S₀ v e m ctr sd hub uh ow γ₀ kB pt) {S₄ : Finset V} (ho : Holes a b S₄ uh ed)
    (hW : ∀ ρ, (univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ wS W Wb ρ.1) (hG : (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ G₀)
    -- the forced part
    (tS : t ∈ S₀) {y₀ o : ℕ} {Y Y₂ Z₂ : Finset ℕ} (f0 : Fst H σ X X₂ y₀ o Y Y₂ Z₂ a b S₀ q₀) (hY : Y.card ≤ yc) (hY₂ : Y₂.card + 2*Z₂.card ≤ y₂) (hWb : Wb ≤ W) (fz : FrzNum U A σ T j₀ qB X₂ y₂ mJ n Wb nF εD εB r₀ r₁) (hS : S₀.card ≤ nS) (mz : ∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H)
    -- the families and the outcome
    {Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω} {base : (Tr2 H → Ω) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → Ω) → Option (Option (Option (Fin mJ)))} {al : Fin 4 × Fin H → Option (Option (Fin mJ)) → ℝ} (pal : Pal (16*(u*b')) qh P base col al)
    (D : ∀ k : Option (Fin mJ), Fam P H n r c p₀ (szS b' U mJ k)) (y : Tr2 H → Ω) (hD : ∀ k, (D k).shp = S k) (hav : ∀ k x y, (D k).av x y → col x y = some (keyS mJ k)) (cq1 : Fintype.card (D none).Req ≤ qZ) (cq2 : ∀ j, Fintype.card (D (some j)).Req ≤ qB)
    (l1 : ∀ x, dld (D none) x ≠ 0 → T < x ∧ x ≤ H) (l2 : ∀ (j : Fin mJ) z, (D (some j)).load z = B.loadS U Qf η I σ j z) (x1 : (D none).X₀ = bkS u b' T H) (x2 : ∀ j : Fin mJ, (D (some j)).X₀ = univ.filter fun z => 0 < B.loadS U Qf η I σ j z)
    (w1 : (D none).W = winS H Nb sb) (w2 : ∀ j : Fin mJ, (D (some j)).W = winS H (Nw j) (sw j)) (y1 : ∀ k, (D k).Done y (erS εe εD b' U j₀ mJ k))
    (li1 : ∀ h, U₀ ≤ h → 2*h ≤ H → 3*h < 5*T → r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col (some none) h x y).card) (li2 : ∀ h, T₁ ≤ h → 2*h ≤ H → r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col (some none) h x y).card)
    (pg : PoolGood (16*(u*b')) (kB+1) N ρ c₁ qh ε (base y))
    -- the supply
    (fe : ∀ lo hi, 2*σ ≤ lo → hi ≤ Te → (1-κe)*(Ioo lo hi).card - Ee ≤ ∑ x ∈ Ioo lo hi, (∑ j, dld (D (some j)) x + dld (D none) x))
    (fl : ∀ lo hi, T₀ ≤ lo → hi + 16*(u*b') ≤ H → (1-κl)*(Ioo lo hi).card - E₀ ≤ ∑ x ∈ Ioo lo hi, (∑ j, dld (D (some j)) x + dld (D none) x)) :
    ∃ q, Full H a b q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H := by
  obtain rfl : S = fun k => (D k).shp := funext fun k => (hD k).symm
  have e1 := nu.σT; have e2 := nu.Tu; have e3 := nu.Uσ; have e4 := nu.Te1; have e5 := nu.T0
  have b0 : (0:ℝ) < b' := by exact_mod_cast hb
  have hs8 : 4*σ + 8 ≤ H := by omega
  have hI0 : 0 < I := by omega
  have er0 : ∀ k, 0 ≤ erS εe εD b' U j₀ mJ k := fun k => by
    cases k with
    | none => exact mul_nonneg nu.εD0 b0.le
    | some j => exact mul_nonneg (by split_ifs; exacts [nu.εe0, nu.εD0]) (Nat.cast_nonneg _)
  have hit2 : ∀ j : Fin mJ, (hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ (3 + if X ≤ 3*(A*(2^j.1*U)) + σ + 1 then yc else 0) + if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ else 0 := fun j =>
    (f0.hit_bd okB hU hQ hI hI0 (by rw [x2 j])).trans (by split_ifs <;> omega)
  have hit1 : (hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ 3 + yc := (f0.hit_bk hH (by omega) fz.up x1).trans (by omega)
  have ce2 : ∀ j : Fin mJ, erS εe εD b' U j₀ mJ (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ (if j.1 < j₀ then εe else εB)*(2^j.1*U : ℕ) + qB*(3 + if X ≤ 3*(A*(2^j.1*U)) + σ + 1 then yc else 0 : ℕ) := fun j =>
    fz.ce (Nat.le_succ _) (cq2 j) (hit2 j)
  have ce1 : erS εe εD b' U j₀ mJ none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card ≤ εD*b' + qZ*(3 + yc : ℕ) := add_le_add_left (by exact_mod_cast Nat.mul_le_mul cq1 hit1) _
  have sup : ∀ j : Fin mJ, ∀ x, dld (D (some j)) x ≠ 0 → 2*σ < x ∧ x ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 ∧ (j.1 = 0 ∨ 2^j.1*U + 2*σ ≤ x) := fun j x h => dld_bd_ne okB hU hQ (l2 j) hI h
  have im : (S₀.image q₀).card ≤ nS := card_image_le.trans hS
  have im1 := cnt_of (H := H) (a := a) (b := b) (base := base) (col := col) (D := D) (pv := pv) (y := y) (e := erS εe εD b' U j₀ mJ) (S₀ := S₀) (q₀ := q₀) (keyS_inj mJ) (fun k z => (D k).load_nn z) (fun j z => by
      by_cases hz : z ∈ (D (some j)).X₀
      · exact (D _).load_one hz
      · rw [l2 j]; rw [x2 j] at hz
        exact (not_lt.1 fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩)).trans zero_le_one) er0 (U := U) (j₁ := j₁) (bb := T) (sb := sb) (Nb := Nb) (Te := Te) (T₀ := T₀) (h₀ := 2*σ) (cut := 16*(u*b')) (x₀ := 2*T)
      (fun x hx hx' => by
        by_cases h : dld (D none) x = 0
        · rw [h]; exact zero_le_one
        · have h1 := (l1 x h).1
          unfold dld; split_ifs with h2
          · refine (D none).load_one ?_
            rw [x1]
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide)]
            dsimp only; omega
          · exact zero_le_one)
      (by unfold dld; split_ifs; exacts [(D none).load_le b0 hc _, nu.C0]) nu.C0 (by omega) (s := sw) (Nw := Nw) nu.δe0 nu.δl0 nu.ηe0 nu.ηl0 nu.κe0 nu.κl0 nu.E0 (fun j => hNw j) hNb nu.sw1 nu.sw2 nu.sb1
      (fun j i hi z => by rw [w2 j]; exact and_iff_right hi) (fun i hi z => by rw [w1]; exact and_iff_right hi)
      (fun j x h => by have h1 := sup j x h; have h2 := nu.wide j j.2; refine ⟨by omega, ?_⟩; rcases h1.2.2 with h3 | h3; · rw [h3]; omega
                       · omega)
      (fun x h => by have h1 := l1 x h; have h2 := nu.wideb; exact ⟨by omega, h1.1.le⟩)
      (fun j => (mul_le_mul_of_nonneg_left (ce2 j) (Nat.cast_nonneg _)).trans (nu.err j j.2)) (fun j hj => (mul_le_mul_of_nonneg_left (ce2 j) (Nat.cast_nonneg _)).trans (nu.errl j j.2 hj))
      ⟨(mul_le_mul_of_nonneg_left ce1 (Nat.cast_nonneg _)).trans nu.errb.1, (mul_le_mul_of_nonneg_left ce1 (Nat.cast_nonneg _)).trans nu.errb.2⟩
      (fun j hj x hx => by_contra fun h => by have h1 := sup j x h; have h2 := nu.zero j hj; omega) e5 f0.low fe fl nu.m1
  have sq0 : 0 ≤ r₀^2/240 := by positivity
  have sq1 : 0 ≤ r₁^2/240 := by positivity
  have pk' : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (famF D) pv lk := pk
  have R' : Roles a b (famF D) pv S₀ v e m ctr sd hub uh ow γ₀ kB pt := R
  refine label_main (Γ := Γ) (I := Ix) (cut := 16*(u*b')) (ι := keyS mJ) (k₀ := some none) (D := D) (pv := pv) (lk := lk) (S₀ := S₀) (q₀ := q₀) (v := v) (e := e) (m := m) (u := uh) (ed := ed) (ow := ow) (γ₀ := γ₀) (B := kB) (pt := pt) (S₄ := S₄) (y := y) (er := erS εe εD b' U j₀ mJ) (ρ := ρ) (c₁ := c₁) (qh := qh) (ε := ε) (h₀ := 2*σ) (W := wS W Wb) (G₀ := G₀) (nT := nT) (nW := nW) (e₀ := e₀) (N := N) (al := al) (base := base) (col := col) (P := P) (H := H) (t := t) (rk := rk) (hub := hub)
    (ν := fun h => if h ≤ Te then r₁^2/60 else r₀^2/60) (νc := fun h => if h ≤ Te then κe + 3*(2*δe + ηe) else κl + 3*(2*δl + ηl)) (E₁ := fun h => if h ≤ Te then Ee else E₀ + 2*(r*c)^2)
    (by omega) hV (by omega) (by omega) fr ga pal (keyS_inj mJ) hav (fun k => by cases k <;> simp [keyS]) pk' R' hkB ho
    (fun k x hx => ?_) tS f0.part (fun l hl => ?_) y1 pg im1 f0.low mz (fun h h1 h2 => ?_) (fun h h1 h2 => ?_) ?_ (fun ρ => le_trans (le_of_eq (by congr)) (hW ρ)) (le_trans (le_of_eq (by congr)) hG) nu.nT1 ?_ nu.n1 nu.n2 nu.n3 ?_ nu.n5 nu.he
  · -- hole ends are central
    cases k with
    | none =>
      rw [x1] at hx
      have h1 := (mem_filter.1 hx).2
      rw [if_neg (show ¬ (2 : Fin 4) = 0 by decide), if_neg (show ¬ (2 : Fin 4) = 1 by decide), if_pos (show (2 : Fin 4) = 2 by decide)] at h1
      dsimp only at h1
      exact mem_filter.2 ⟨mem_univ _, by omega, by omega⟩
    | some j =>
      rw [x2 j] at hx
      have h1 := (mem_filter.1 hx).2
      rw [loadS_c2] at h1; exact absurd h1 (lt_irrefl _)
  · -- forced lengths are long
    rcases f0.len l hl with h1 | h1
    · omega
    · have := f0.lz _ h1; have := fz.up; omega
  · -- lists
    dsimp only
    split_ifs with h3
    · have := nu.U0; exact li1 h (by omega) (by omega) (by omega)
    · have := nu.T1; exact li2 h (by omega) (by omega)
  · -- lists are long enough
    have h3 := f0.blk hs8 h1 (by omega)
    obtain ⟨Bz, eB, hB⟩ := fz.pr h
    have h3' : (((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card : ℝ) ≤ 3 + (if (X:ℝ) ≤ h then 2*(yc:ℝ) else 0) + Bz := by
      refine (Nat.cast_le.2 (h3.trans (Nat.add_le_add_left (show _ ≤ if X₂ ≤ h then 2*y₂ else 0 by split_ifs <;> omega) _))).trans ?_
      rw [Nat.cast_add, eB]
      refine add_le_add_right ?_ _
      have hY' : (Y.card : ℝ) ≤ yc := by exact_mod_cast hY
      by_cases h5 : X ≤ h
      · rw [if_pos h5, if_pos (Nat.cast_le.2 h5)]; push_cast; linarith
      · rw [if_neg h5, if_neg fun h6 => h5 (Nat.cast_le.1 h6)]; push_cast; linarith
    have h0 : ((2*σ : ℕ) : ℝ) ≤ h := by exact_mod_cast h1.le
    have hσ0 : (0:ℝ) < (2*σ : ℕ) := by exact_mod_cast nu.σ0
    dsimp only
    by_cases h4 : h ≤ Te
    · rw [if_pos h4, if_pos h4, if_pos h4]
      exact num_arith h3' (hB.imp_right And.right) h0 nu.a1 (by push_cast; linarith only [nu.a2]) (by linarith [nu.Ee0]) (fun h5 => nu.a3.trans (mul_le_mul_of_nonneg_left h5 sq1)) (Nat.cast_nonneg _)
    · rw [if_neg h4, if_neg h4, if_neg h4]
      have h5 : (Te:ℝ) ≤ h := by exact_mod_cast (not_le.1 h4).le
      have hy0 : (0:ℝ) ≤ yc := Nat.cast_nonneg _
      have h6 := nu.b2; have h7 := nu.E0; have h8 := nu.C0
      exact num_arith h3' (hB.imp_right And.left) h5 nu.b1 (by linarith) (by linarith) (fun _ => le_trans (by linarith) (mul_le_mul_of_nonneg_left h5 sq0)) (Nat.cast_nonneg _)
  · -- rows that are not placed
    refine le_trans ?_ nu.nU1
    exact fz.rows hWb nu.εe0 nu.εD0 (hit := fun k => (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) hit1 fun j => (hit2 j).trans (Nat.add_le_add_right (show _ ≤ 3 + yc by split_ifs <;> omega) _)
  · refine lt_of_le_of_lt (Nat.cast_le.2 ?_) nu.big; gcongr
  · refine le_trans (Nat.cast_le.2 ?_) nu.n4; gcongr

end LargeTrees.LongChains
