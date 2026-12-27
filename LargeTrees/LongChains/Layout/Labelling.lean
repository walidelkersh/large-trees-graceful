import LargeTrees.LongChains.Labelling.FromTree
import LargeTrees.LongChains.Layout.Balance
import LargeTrees.LongChains.Layout.Packing

/-!
# Classes 3/4: labelling of a layout

**`lay_all`**: a layout (`Lay.Ok`, `Tlt.Ok`, `Lay.Rl`, `Lay.Fo`) of a packet forest with the constants of `lab_all` has a complete labelling that continues given labels `q₀` of the forced part (`Fst`; links of main packets to it: `Cts` for `conF`). No statement about links, marks or variables is left.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

variable {X R Γ Ix C E J₀ St : Type} [Fintype X] [Fintype R] [Fintype Γ] [Fintype Ix] [Fintype C] [Fintype E] [Fintype J₀] [Fintype St] {F : UF X} {K : Fk C E} {n : ℕ → ℕ} {mJ : ℕ} {fx : R → J₀ → Option ℤ}

variable {H N : ℕ} {ne re nn r Rk U₀ T₁ j₀ j₁ s₁ Nb sb X' yc Te T₀ m' nW Wr nF G₀ nT nS kB : ℕ} {Nw sw Qf : ℕ → ℕ} {ce εe c₁ ρ c εD εB εq δe δl ηe ηl κe κs e₀ : ℝ}
  {I σ u b' T' m q L g U A : ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K' C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {P₀ P₁ : Law (Fin (20*(u*b')))}

set_option maxHeartbeats 1600000 in
/-- **Labelling of a layout.** -/
theorem lay_all {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (bn kf X₀ X₁ U b' j)) K.J} {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} (hL : 0 < L) {Z : Bulk R J₀ (EM J₀) St} (hZ : Z = Y.bulk T ctr jv sn q hL)
    -- numbers
    (hu : 0 < u) (hb : 0 < b') (hH : 20*u*b' + 2*T' = H) (hI : I + 2*σ = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (hK : K.Ok A) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω)
    (nu : StageNum Z K.bun u b' T' H I σ m q L (2*g) U A Qf kf ff θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K' C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD)
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b') ≤ a.1 ∧ a.1 ≤ 11*(u*b')) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b') ≤ a.1 ∧ a.1 ≤ 11*(u*b')) (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁)
    (hE : ∀ x : Fin H, T' + 9*(u*b') ≤ x.1 → x.1 ≤ T' + 11*(u*b') → Fintype.card Z.An * mean P₀ (fun a => ch ((a:ℕ) = x-T')) + p₀ ≤ uProb q' x)
    (fn : FamNum Z K.bun ne re nn r u b' I σ q L U A mJ j₀ s₁ Nb Nw Qf kf ff ce pe c p₀ P₀ P₁) (ln : LowNum u b' T' I σ H U A mJ Qf X₀ X₁) (pn : SupNum K.bun U A σ T' mJ Te T₀ Qf kf X₀ X₁ ζD κs κe)
    (sn' : SideNum u b' T' H σ U A nn Nb sb mJ j₀ j₁ (Fintype.card K.J + Fintype.card (E ⊕ Fin (K.n-1))) r X' yc U₀ T₁ Te T₀ m' nW Wr nF G₀ nT (Fintype.card Ix) nS kB Nw sw εe εD εB δe δl ηe ηl κe (1-ζD+κs) ((4*(A*(Qf 0 + 1)) : ℕ) : ℝ) ((40*u+4)*Fintype.card Z.Ed/b') (2*(r*c)^2) r₀ r₁ ρ c₁ q' εq e₀)
    {zt : ℝ} (go : Outc ne re nn r (kB+1) U₀ T₁ ce pe εe r₁ q' ρ c₁ c p₀ εD r₀ εq zt) (hr : r₀ ≤ r₁) (g1 : U₀ ≤ U) (g2 : T₁ ≤ H) (g3 : T₁ ≤ b') (g4 : T₁ ≤ 2^j₀*U) (g6 : 20*N ≤ H) (hkB : 1 ≤ kB)
    -- the layout
    (hV : ∑ x, F.len x = H) (hcon : ∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N) (ga : Gads ctr sd) (ok : Y.Ok F ctr sd) (tk : T.Ok Y F ctr sd) (hn : Y.n₁ = q+14+14*L)
    {cu : (j : Fin mJ) × Fin (bn kf X₀ X₁ U b' j) → C → X} {pu : (j : Fin mJ) × Fin (bn kf X₀ X₁ U b' j) → X} {po : (j : Fin mJ) × Fin (bn kf X₀ X₁ U b' j) → ℕ} (fo : Y.Fo F cu pu po)
    {rp : ℕ → X × ℕ} {hh : Ix → X} {cr : Ix → R} {γ₀ : Γ} (rl : Y.Rl F ctr sd K.bun (boV F K cu pu po) rp m' hh cr γ₀ kB)
    (hj : Nam Y F jv) (hsn : ∀ x x' c i i' e e', Y.base x = some c → Y.base x' = some c → Y.zk x = some i → Y.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e')
    (hq : ∀ β, (univ.filter fun x => T.tq x ∧ Y.hf x = β).card = g) (hl : ∀ β, (univ.filter fun x => T.tl x ∧ Y.hf x = β).card = g)
    (w1 : ∀ c, (univ.filter fun v : F.P => Y.base v.1 = some c).card ≤ Wr) (w2 : 3 * Fintype.card K.J ≤ Wr) (w3 : (univ.filter fun v : F.P => Y.st v = .g).card ≤ G₀)
    -- the forced part
    {X₂ y₂ : ℕ} {S₀ : Finset F.P} (hS : S₀ = univ.filter fun v => Y.st v = .z) {q₀ : F.P → ℕ} {y₀ o : ℕ} {Y₁ Y₂ Z₂ : Finset ℕ} (tS : Y.st (F.pk F.x₀ 0) = .z) (l0 : 1 < F.len F.x₀) (f0 : Fst H σ X' X₂ y₀ o Y₁ Y₂ Z₂ F.la F.lb S₀ q₀) (hY : Y₁.card ≤ yc) (hY₂ : Y₂.card + 2*Z₂.card ≤ y₂) (hS₀ : S₀.card ≤ nS)
    (fz : FrzNum U A σ T' j₀ (Fintype.card K.J + Fintype.card (E ⊕ Fin (K.n-1))) X₂ y₂ mJ nn (3 * Fintype.card K.J) nF εD εB r₀ r₁) (mz : ∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H)
    (hfx : fx = conF F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) S₀ q₀) (ct : Cts u b' T' H fx (fun _ => none) p₀ c zt) :
    ∃ q, Full H F.la F.lb q ∧ (∀ v ∈ S₀, q v = q₀ v) ∧ ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H := by
  haveI : Nonempty F.Lk := by
    obtain ⟨l, -⟩ := UF.lk_of (F := F) (.inl ⟨F.x₀, 0, l0, rfl, rfl⟩); exact ⟨l⟩
  have nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u := fun γ σ u h => (rl.nbs γ σ u h).1
  have hm : Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) := ok.marks ga hL hn hj hsn
  have hZ' : ∀ ρ, Z.D ρ = rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ := fun ρ => by rw [hZ]; rfl
  have okZ : Z.Ok := by rw [hZ]; exact Lay.bulk_ok ok tk.toWk hj nbs
  have bal : Z.Bal (2*g) := by rw [hZ]; exact Lay.bal ok tk ga hj nbs rl.cm hm hq hl
  have bp : BunPk F.la F.lb K.bun (boV F K cu pu po) (boL F K cu pu po) := fo.pk hK rl.conb
  have memS : ∀ {v : F.P}, v ∈ S₀ ↔ Y.st v = .z := by rw [hS]; simp
  have pk := Lay.pack (Z := Z) (fx := fx) ok tk.toWk rl hj hm hZ' bp memS hfx
  have e1 : Fintype.card F.P = H := by rw [← hV, Fintype.card_sigma]; exact sum_congr rfl fun x _ => Fintype.card_fin _
  have Ro := Lay.roles (Z := Z) (fx := fx) (B := K.bun) ok ga rl hkB hm hZ' hn
  rw [← hS] at Ro
  have ho := Lay.holes ok rl
  have hW := Lay.row_card (Z := Z) (fx := fx) (q := q) (hL := hL) (B := K.bun) ok (fun v r => exists_congr fun i => exists_congr fun σ => fo.st_iff hK v r i σ) rl.hb w1
  have hG := Lay.free_card (Z := Z) (fx := fx) (q := q) (hL := hL) (B := K.bun) ok rl.hz w3
  have fr : Frs H N F.la F.lb (F.pk F.x₀ 0) fun v => F.rk v.1 * (∑ x, F.len x) + v.2.1 := UF.frs hcon
  exact lab_all (Z := Z) (B := K.bun) (a := F.la) (b := F.lb) (ctr := ctr) (sd := sd) (S := shpS Z hL fx q K.bun (bn kf X₀ X₁ U b') mJ) (uh := hoV Y F hh) (ed := hoE Y F hh) (v := rsV F rp)
    (ow := fun i => ⟨none, cr i⟩) (pt := Y.pt Z hL fx q K.bun) (S₀ := S₀) hu hb hH hI hw okZ bal hK.bun_ok h0 h1 hs hL nu hP₀ hP₁ hp hE fn ln pn sn' go hr g1 g2 g3 g4 g6 hkB e1 fr ga ct rfl pk Ro ho (fun ρ => cdl (hW ρ)) (cdl hG) (memS.2 tS) f0 hY hY₂ w2 fz hS₀ mz

end LargeTrees.LongChains
