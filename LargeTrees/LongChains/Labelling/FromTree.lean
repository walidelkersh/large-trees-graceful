import LargeTrees.LongChains.Labelling.Joined
import LargeTrees.LongChains.Supply.AllLongLengths

/-!
# Classes 3/4: labelling side = numbers + tree data

`SupNum`: constants of the supply. **`lab_all`**: main rows `Z`, bundles `B`, the roles of the packets, the forced part and constants with `StageNum`, `FamNum`, `LowNum`, `SupNum`, `SideNum`, `Outc` give the complete labelling. No random object is left in the statement.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

theorem Fam.card_shp {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ} (D : Fam P H n r c p₀ b) {S : Shp} (h : D.shp = S) [Fintype S.Req] : Fintype.card D.Req = Fintype.card S.Req := by
  subst h; exact Fintype.card_congr (Equiv.refl _)

/-- **Constants of the supply.** -/
structure SupNum {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] (B : Bun J E) (U A σ T mJ Te T₀ : ℕ) (Qf : ℕ → ℕ) (kf : ℕ → ℝ) (X₀ X₁ ζ κ κe : ℝ) : Prop where
  Te2 : Te ≤ 2*T
  T0 : 2*σ + 4*(A*(Qf 0 + 1)) ≤ T₀
  early : ∃ y ϑ ι ε : ℝ, (0 ≤ y ∧ 0 ≤ ϑ ∧ 8*A*ϑ ≤ 1 ∧ 2*A*ι ≤ 1) ∧ (∀ j < mJ, (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) ∧
    1 - κe ≤ (y * (1 - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * B.len (-ι)
  late : ∃ y ϑ ι ε : ℝ, (0 ≤ y ∧ 0 ≤ ϑ ∧ 8*A*ϑ ≤ 1 ∧ 2*A*ι ≤ 1) ∧ (∀ j < mJ, T₀ < 6*(A*(2^j*U)) + 2*σ + 2 → (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) ∧
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ζ*w - κ ≤ (y * (w - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * B.len (-ι)

variable {V 𝓛 Γ Ix : Type} [Fintype V] [Fintype 𝓛] [Fintype Γ] [Fintype Ix] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
  {R J₀ E₀ St J E : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype J] [DecidableEq J] [Fintype E] {Z : Bulk R J₀ E₀ St} {B : Bun J E}
  {ne re n r Rk U₀ T₁ mJ j₀ j₁ s₁ Nb sb X yc Te T₀ m' nW Wr nF G₀ nT nS kB : ℕ} {Nw sw Qf : ℕ → ℕ} {ce εe c₁ ρ c εD εB εq δe δl ηe ηl κe κs e₀ : ℝ}
  {X₂ y₂ Wb I σ u b' T m q L g U A : ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {P₀ P₁ : Law (Fin (20*(u*b')))}

set_option maxHeartbeats 1600000 in
/-- **The labelling side: numbers and tree data suffice.** -/
theorem lab_all (hu : 0 < u) (hb : 0 < b') (hH : 20*u*b' + 2*T = H) (hI : I + 2*σ = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (bal : Z.Bal g) (okB : B.Ok A) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L)
    (nu : StageNum Z B u b' T H I σ m q L g U A Qf kf ff θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD)
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b') ≤ a.1 ∧ a.1 ≤ 11*(u*b')) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b') ≤ a.1 ∧ a.1 ≤ 11*(u*b')) (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁)
    (hE : ∀ x : Fin H, T + 9*(u*b') ≤ x.1 → x.1 ≤ T + 11*(u*b') → Fintype.card Z.An * mean P₀ (fun a => ch ((a:ℕ) = x-T)) + p₀ ≤ uProb q' x)
    (fn : FamNum Z B ne re n r u b' I σ q L U A mJ j₀ s₁ Nb Nw Qf kf ff ce pe c p₀ P₀ P₁) (ln : LowNum u b' T I σ H U A mJ Qf X₀ X₁) (pn : SupNum B U A σ T mJ Te T₀ Qf kf X₀ X₁ ζD κs κe)
    (sn : SideNum u b' T H σ U A n Nb sb mJ j₀ j₁ (Fintype.card J + Fintype.card E) r X yc U₀ T₁ Te T₀ m' nW Wr nF G₀ nT (Fintype.card Ix) nS kB Nw sw εe εD εB δe δl ηe ηl κe (1-ζD+κs) ((4*(A*(Qf 0 + 1)) : ℕ) : ℝ) ((40*u+4)*Fintype.card Z.Ed/b') (2*(r*c)^2) r₀ r₁ ρ c₁ q' εq e₀)
    {zt : ℝ} (go : Outc ne re n r (kB+1) U₀ T₁ ce pe εe r₁ q' ρ c₁ c p₀ εD r₀ εq zt) (hr : r₀ ≤ r₁) (g1 : U₀ ≤ U) (g2 : T₁ ≤ H) (g3 : T₁ ≤ b') (g4 : T₁ ≤ 2^j₀*U) (g6 : 20*N ≤ H) (hkB : 1 ≤ kB)
    -- the tree
    (hV : Fintype.card V = H) (fr : Frs H N a b t rk) (ga : Gads ctr sd) {fx : R → J₀ → Option ℤ} (ct : Cts u b' T H fx (fun _ => none) p₀ c zt) {S : Option (Fin mJ) → Shp} (hS : S = shpS Z hL fx q B (bn kf X₀ X₁ U b') mJ)
    {pv : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).Req → 𝓛} {S₀ : Finset V} {q₀ : V → ℕ} (pk : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fS S) pv lk)
    {v : ℕ → Bool → V} {e : ℕ → 𝓛} {uh : Ix → Fin 8 → V} {ed : Ix → Fin 7 → 𝓛} {ow : Ix → (k : Option (Fin mJ)) × (S k).R} {γ₀ : Γ} {pt : V → Option (Prt ((k : Option (Fin mJ)) × (S k).R))}
    (Ro : Roles a b (fS S) pv S₀ v e m' ctr sd hub uh ow γ₀ kB pt) {S₄ : Finset V} (ho : Holes a b S₄ uh ed)
    (hW : ∀ ρ, (univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ wS Wr Wb ρ.1) (hG : (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ G₀)
    -- the forced part
    (tS : t ∈ S₀) {y₀ o : ℕ} {Y Y₂ Z₂ : Finset ℕ} (f0 : Fst H σ X X₂ y₀ o Y Y₂ Z₂ a b S₀ q₀) (hY : Y.card ≤ yc) (hY₂ : Y₂.card + 2*Z₂.card ≤ y₂) (hWb : Wb ≤ Wr) (fz : FrzNum U A σ T j₀ (Fintype.card J + Fintype.card E) X₂ y₂ mJ n Wb nF εD εB r₀ r₁) (hS₀ : S₀.card ≤ nS) (mz : ∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) :
    ∃ q, Full H a b q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H := by
  have hH' : 20*(u*b') + 2*T = H := by rw [← mul_assoc]; exact hH
  have b0 : (0:ℝ) < b' := by exact_mod_cast hb
  have hT0 : 0 < T := by have := sn.σT; omega
  have k0 : ∀ j, 0 ≤ kf j := fun j => (nu.all j).1.1
  have QU : ∀ j, Qf j ≤ 2^j*U := fun j => (nu.all j).2.1.2
  obtain ⟨Zs, F, hZ, hF, z0, z1, z2, z3, tgt, le1, Ω, fΩ, P, base, col, pal, tr⟩ := stage (mJ := mJ) hu hb hH hI hw ok bal okB h0 h1 hs hL nu hP₀ hP₁ hp hE
  obtain ⟨D, y, hD, hav, l1, l2, x1, x2, w1, w2, y1, y2, li1, li2, pg⟩ := fams_out (N := N) (sw := sw) (sb := sb) hu hb hH hI hw ok okB h0 h1 hs hL nu fn hP₀ z0 hZ hF go hr sn.εe0 g1 g2 g3 g4 (by have := sn.Tu; omega) g6 le1 pal tr ct
  rw [← hS] at hD
  refine side_of (S := S) hb hH' hI okB ln.U1 QU (zero_le_one.trans (fn.ce1.trans fn.cc)) sn fn.n2 fn.n3 hkB hV fr ga pk Ro ho hW hG tS f0 hY hY₂ hWb fz hS₀ mz pal D y hD hav (D none).cQ (fun j => ?_) (fun x h => bk_dld hH' l1.2 h) l2 x1 x2 w1 w2 (fun k => ?_) li1 li2 pg ?_ ?_
  · -- requests of a bundle
    letI : Fintype (shpS Z hL fx q B (bn kf X₀ X₁ U b') mJ (some j)).Req := inferInstanceAs (Fintype (RowQ E J Empty 0 1))
    refine ((D (some j)).card_shp ((hD _).trans (congrFun hS _))).trans_le (le_of_eq ?_)
    show Fintype.card (RowQ E J Empty 0 1) = _
    simp only [RowQ, Fintype.card_sum, Fintype.card_prod, Fintype.card_empty, zero_mul, add_zero]
  · cases k with
    | none => exact y1
    | some j => exact y2 j
  · obtain ⟨y', ϑ, ι, ε', ⟨a1, a2, a3, a4⟩, a5, a6⟩ := pn.early
    exact fe_of (D := D) ln okB hb hH k0 l2 (fun k z => (D k).load_nn z) pn.Te2 a1 a2 a3 a4 sn.κe0 a5 a6
  · obtain ⟨y', ϑ, ι, ε', ⟨a1, a2, a3, a4⟩, a5, a6⟩ := pn.late
    exact fl_of (D := D) (hu := hu) (hb := hb) (hH := hH) (hw := hw) ln okB ok h0 h1 hs hL hT0 z1 z2 z3 tgt nu.o3 k0 l2 l1.1 pn.T0 a1 a2 a3 a4 a5 a6

end LargeTrees.LongChains
