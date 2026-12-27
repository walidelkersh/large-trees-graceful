import LargeTrees.LongChains.Class4.LayoutStatement
import LargeTrees.LongChains.Class4.TreeUnits
import LargeTrees.LongChains.Class4.UnitRoles

/-!
# Class 4: interface between the tree side and the layout

**`HubK`**: the constants that depend on the number `k` of half sites (`Lay4K`, `hub_const`), all bounded by one number `B`.
**`Rdy`**: a tree split into units, with roles and rows, for which the layout theorem applies.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

/-- Weights of the bundles. -/
abbrev kq4 (j₀ : ℕ) (ρ₂ : ℝ) : ℕ → ℝ := tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4))

/-- Constants for `k` half sites. -/
structure HubK (U₁ Δt u N₁ W_row v₀ L c₁ : ℕ) (s ρ β ρ₂ X₀ X₁ η c βF : ℝ) (k : ℕ) (zt : ℝ) (B ℓ Bs r j₀ BL Xm X₂ q₂ Sc Bc : ℕ) : Prop where
  K4 : Lay4K U₁ 1 Δt u s ρ β ρ₂ X₀ X₁ η r W_row (3*U₁+3) (2*k+1) ℓ (N₁+U₁+2) c zt j₀ BL Xm
  zt0 : 0 < zt
  r1 : u ≤ r
  r2 : W_row + (9*W_row^2 + 4*v₀*(Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1))) + 3*W_row ≤ r
  r3 : 10000*((2*k+1+1)^4*(2*(2*ℓ)+7))*(Bs+1) ≤ r^2
  l3 : 3 ≤ ℓ
  x1 : Xm ≤ X₂
  x2 : X₂ + (N₁+2*U₁+2) + 2 ≤ 8*c₁*q₂
  x3 : 2*U₁ < X₂
  x4 : 10 ≤ η*X₂
  x5 : 20*((X₂:ℝ) + ((N₁+2*U₁+2 : ℕ):ℝ)) ≤ η/2*((8*c₁ : ℕ)*X₂)
  x6 : 4*(N₁+2*U₁+2+1) + 8*c₁*(q₂ + 2*3^(2*k)) + (U₁ + (N₁+U₁+2)) ≤ Sc
  x7 : Sc + 1 ≤ Bc
  big : ∀ b' T' H : ℕ, B ≤ b' → 2*b' ≤ T' → T' + N₁ ≤ 3*b' → 20*u*b' + 2*T' = H → ∀ nF nP : ℕ, (nF : ℝ) ≤ βF*b' → nP*Bc ≤ 2*⌈6*(X₁*b')⌉₊ →
    ∃ Dm NB X₃ : ℕ, 2*Dm + (N₁+2*U₁+2) + 1 ≤ X₃ ∧ X₃ + 2 ≤ T' ∧ 8*Dm + 8*(N₁+2*U₁+2) + 8 ≤ H ∧ 4*U₁ + 8 ≤ H ∧
      8*c₁*(q₂ + 50*(nF + (2*k+1)*((2*nP+2)*3^(2*k)+1)) + 2) + 800*NB ≤ Dm ∧
      256*((2*k+1+1)^4*(2*(2*ℓ)+6+1))*Bs + 768*((2*k+1+1)^4*(2*(2*ℓ)+6+1))*⌈6*(X₁*b')⌉₊ < Bs*(NB+1) ∧
      T' ≤ 3*(u*b') ∧ 2*⌈6*(X₁*b')⌉₊ + (U₁ + (N₁+U₁+2)) + 4 ≤ u*b' ∧ ℓ ≤ b' ∧ b' + (U₁ + (N₁+U₁+2)) ≤ T' ∧ Dm < T' ∧ (N₁+2*U₁+2) + 2 < T' ∧ N₁ < T' ∧
      (Sc:ℝ)/Bc + 4/ℓ ≤ ρ₂
  -- `B` dominates
  b1 : BL ≤ B
  b2 : 2*Bc ≤ B
  b3 : 1000*(X₁ + 1) ≤ zt*B
  b4 : 100*((k:ℝ) + 1) ≤ zt*B
  b5 : 24*c^2 ≤ zt*B

/-- **A tree with units, roles and rows.** -/
structure Rdy {n : ℕ} {G : SimpleGraph (Fin n)} {kq : ℕ → ℝ} {U₁ T_u u v₀ : ℕ} {ε₃ β ρ₂ X₀ X₁ η : ℝ} {BL N₁ W : ℕ} {e b : ℤ} (rp : UnitRows G kP kq U₁ T_u u v₀ 1 ε₃ β ρ₂ X₀ X₁ η BL N₁ W e b)
    (x : Fin n) (far : Bool) (y sp : Fin U₁ → Fin n) (Δt M B k : ℕ) (ω ω₂ c₄ q zt βF : ℝ)
    (Xs seed res Cs Tl : Finset rp.X) (π₀ : rp.X → ℕ) (tp : rp.X → rp.X) (Ps Hs w₀ : rp.X → Prop) (Kc : Option rp.X → Finset rp.X) (κ : Bool) : Prop where
  ti : TIn rp.U rp.a₀ x far y sp T_u W rp.x₀ rp.x₁ rp.y₁ rp.su Xs seed res
  ne : far = true → ∃ i, Att4 rp.U x far rp.su i
  par : ∀ i j, uPar rp.U i = some j → π₀ i % 2 = (π₀ j + (rp.U.C j).length) % 2
  ro : Rls (uPar rp.U) (Att4 rp.U x far rp.su) Xs seed res (fun i => decide (π₀ i % 2 = 1)) rp.x₁ Δt M B ⌈6*(X₁*rp.b')⌉₊ k ω ω₂ c₄ (q*zt) rp.H rp.X_cut rp.N_all Cs Tl tp Ps Hs w₀ Kc κ
  fa : rp.F_all = ∅
  tc : ∀ i, rp.Tc i → i ∈ Tl
  con : far = true → ∃ p : ℕ, p + 1 ≤ N₁ ∧ (∀ i < U₁, rp.ct_sp i = -1 - (p:ℤ)) ∧ ∀ i, Att4 rp.U x far rp.su i → rp.ct_u i = -1 - (p:ℤ)
  q1 : 10^60*(3*U₁+1) + U₁ + 10 ≤ rp.q_tip
  q2 : rp.q_tip ≤ N₁
  t3 : rp.T' + N₁ ≤ 3*rp.b'
  bb : B ≤ rp.b'
  cF : 2*(rp.X_cut.card : ℝ) ≤ βF*rp.b'
  xs : (Xs.card : ℝ) ≤ zt*rp.b'/2

end LargeTrees.LongChains
