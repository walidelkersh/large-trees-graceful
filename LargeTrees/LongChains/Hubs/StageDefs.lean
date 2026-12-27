import LargeTrees.LongChains.Colouring.RowFamilies
import LargeTrees.LongChains.Ties.DecidingTrials

/-!
# Class 4: the hub stage of the colouring

`HubSt`: what the later stages need of the first three (gadgets, reserved slots, heavy hub pairs), with abstract outcome types.
**`hub_stage`**: such a colouring exists.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Colouring of the reserved slots and of the hub pairs. `Fr z`: slot `z` is free in the pool; `Ev z`: free, not reserved, not used by a hub pair. -/
structure HubSt {H K_hub : ℕ} (cut : ℕ) (q : ℝ) (t : ℕ → ℝ) (rsvP : Fin H → ℝ) (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop)
    (tBig : Fin K_hub × Fin H → ℝ) (s0 s3 : Fin H → ℝ) {A0 A : Type} [Fintype A0] [Fintype A] (P0 : Tr2 H → Law A0) (base : (Tr2 H → A0) → Completion.Draw H → Hue)
    (rsv : Fin 4 × Fin H → (Tr2 H → A0) → Option Unit) (P : IBig H K_hub → Law A) (f : A → A0) (sel : Fin K_hub × Fin H → (IBig H K_hub → A) → Prop)
    (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) (Fr : Fin 4 × Fin H → (Tr2 H → A0) → Prop) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) : Prop where
  pal : Pal cut q P0 base rsv fun z _ => if z.1 = 0 then rsvP z.2 else 0
  bmn : ∀ F : (Tr2 H → A0) → ℝ, mean (product P) (fun ω => F fun i => f (ω (.inl i))) = mean (product P0) F
  tx : TxOK eHub bigOK txB
  sdep : ∀ p, Depends (txB p) fun ω => ch (sel p ω)
  smn : ∀ p, mean (product P) (fun ω => ch (sel p ω)) = tBig p
  sok : ∀ p ω, sel p ω → bigOK p.1 p.2 ∧ (∀ x ∈ cl3 p.2, Fr (0, x) (fun i => f (ω (.inl i))) ∧ rsv (0, x) (fun i => f (ω (.inl i))) = none) ∧ Fr (3, hubD eHub p) (fun i => f (ω (.inl i)))
  sdis : ∀ p p' ω, p ≠ p' → sel p ω → sel p' ω → Disjoint (cl3 p.2) (cl3 p'.2) ∧ hubDist (eHub p.1) p.2 ≠ hubDist (eHub p'.1) p'.2
  rdep : ∀ y, Depends (gamP cut eHub txB (0, y)) fun ω => ch (rsv (0, y) (fun i => f (ω (.inl i))) = some ())
  rfr : ∀ z ω, rsv z ω = some () → Fr z ω
  edep : ∀ z, Depends (gamP cut eHub txB z) fun ω => ch (Ev z ω)
  emn : ∀ z, freeP cut q t z - (if z.1 = 0 then rsvP z.2 + s0 z.2 else if z.1 = 3 then s3 z.2 else 0) ≤ mean (product P) fun ω => ch (Ev z ω)
  efr : ∀ z ω, Ev z ω → Fr z fun i => f (ω (.inl i))
  ersv : ∀ x ω, Ev (0, x) ω → rsv (0, x) (fun i => f (ω (.inl i))) = none
  esel : ∀ z ω, Ev z ω → ∀ p ∈ hubLoc eHub z, ¬ sel p ω
  etied : ∀ d : Fin H, cut < d.1 → ∀ ω, (∀ p ∈ hubLoc eHub (3, d), ¬ sel p ω) → Ev (3, d) ω
  f0 : ∀ x ω, Fr (0, x) ω → base ω (false, x) = 2
  f1 : ∀ x ω, Fr (1, x) ω → Val H x ∧ ∀ y : Fin H, y.1 ∈ cell H (1, x) → base ω (false, y) = 2
  f2 : ∀ x ω, Fr (2, x) ω → base ω (false, x) = 0
  f3 : ∀ d ω, Fr (3, d) ω → d.1 ≤ cut → base ω (true, d) ≠ 1
  fdis : ∀ z z' ω, z.1 ≠ 3 → z'.1 ≠ 3 → z ≠ z' → Fr z ω → Fr z' ω → Disjoint (cell H z) (cell H z')

end LargeTrees.LongChains
