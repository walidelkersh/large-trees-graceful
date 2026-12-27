import LargeTrees.LongChains.Layout.Bundles
import LargeTrees.LongChains.Layout.PathRows
import LargeTrees.LongChains.Layout.Roles
/-!
# Class 4: the path rows as fork bundles without forks

The layout builder `Dsg` places bundles given by a fork structure `Fk C E`. Class 4 needs only paths of three packets, so it uses `kP`: no gadget centres, a path of three packets.
**`Lay.Rl.toPath`**: the layout conditions for `kP.bun` give the conditions for `pathB.bun`, the form that `lay4` takes.
-/
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Path of three packets, no gadget centres. -/
def kP : Fk Empty Empty := ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, 3, fun _ => 1, fun x => x.1.elim⟩

theorem kP_ok : kP.Ok 1200 where
  ac1 c := c.elim
  ap1 _ := ⟨le_rfl, by norm_num [kP]⟩
  flt x := x.1.elim
  gap x := x.1.elim
  fs c := c.elim
  par c := c.elim
  es e := e.elim
  einj e := e.elim

variable {X R Γ Ix J₁ : Type} [Fintype X] {F : UF X} {n : ℕ → ℕ} {mJ : ℕ}

omit [Fintype X] in
/-- Same packets in both descriptions. -/
theorem kP_boV {𝔹 : Type} {cu : 𝔹 → Empty → X} {pu : 𝔹 → X} {po : 𝔹 → ℕ} (r : 𝔹) (v : F.P) :
    (∃ i σ, boV F kP cu pu po r i σ = v ∧ (σ ≠ none → kP.bun.ce i)) ↔ ∃ i σ, paV F pu po r i σ = v ∧ (σ ≠ none → pathB.bun.ce i) := by
  constructor
  · rintro ⟨c | ⟨⟨p, hp⟩, h0⟩, σ, h, -⟩
    · exact c.elim
    have hp' : p < 3 := hp
    obtain ⟨i, hi⟩ : ∃ i, pps i = p := by
      interval_cases p
      exacts [⟨some false, rfl⟩, ⟨none, rfl⟩, ⟨some true, rfl⟩]
    exact ⟨i, none, by subst hi; exact h, fun h => absurd rfl h⟩
  · rintro ⟨i, σ, h, -⟩
    exact ⟨.inr ⟨⟨pps i, Nat.lt_succ_of_le (pps_lt i)⟩, fun ⟨x, _⟩ => x.1.elim⟩, none, h, fun h => absurd rfl h⟩

theorem Lay.Rl.toPath {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {cu : (j : Fin mJ) × Fin (n j) → Empty → X} {pu : (j : Fin mJ) × Fin (n j) → X} {po : (j : Fin mJ) × Fin (n j) → ℕ} {rp : ℕ → X × ℕ} {m' : ℕ} {hu : Ix → X} {cr : Ix → R} {γ₀ : Γ} {kB : ℕ}
    (rl : Y.Rl F ctr sd kP.bun (boV F kP cu pu po) rp m' hu cr γ₀ kB) : Y.Rl F ctr sd pathB.bun (paV F pu po) rp m' hu cr γ₀ kB :=
  { rl with
    bst := fun v r => (rl.bst v r).trans (kP_boV r v)
    cb := fun γ r i σ h => by
      obtain ⟨i, -, h2, -⟩ := rl.cb γ r i σ h
      rcases i with c | p
      · exact c.elim
      · cases h2 }

end LargeTrees.LongChains
