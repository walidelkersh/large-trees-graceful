import LargeTrees.LongChains.Class4.LabellingFromTree
import LargeTrees.LongChains.Contacts.BlockCoin
import LargeTrees.LongChains.Hubs.AllFamilies
import LargeTrees.LongChains.Hubs.LongLengthSupply
import LargeTrees.LongChains.Labelling.FromTree

/-!
# Class 4 with hubs: labelling side = numbers + tree data

`hub_far`: rows, links and bundles use no length above the window. `colH_tied`: a tied label and its length have the same public colour. **`lab_all4h`**: version of `lab_all` with paths and contacts at the boundary and links to big and small hubs: colouring `stage_hub`, families `fams_out4h`, labelling `side_of4h`, supply `fe4C`, `fl4h`.
New: the coin `coin T b' ℓ` keeps main rows and contacts apart; no tie at the last depth of a block (`tcn`); the last part of the conclusion says what stands next to a contact head.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

section
variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

theorem hub_far {H u b T m q L Kh : ℕ} {θ Bw ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} {oN : ℕ} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)
    {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w Bw ω) (hL : 0 < L) (hb' : Hbs oN Z u b T H gb eHub fx) {d : Fin H} (hd : T + 20*(u*b) + oN ≤ d.1) :
    Z.lm hu hb hH hw hL m θ Zs F gb fx (3, d) + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, d) = 0 := by
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  unfold Bulk.lm
  rw [bk_far hu hb hH hw hL (strip_ok ok) h0 h1 hs (by omega), zero_add, lnT_sum]
  refine sum_eq_zero fun ρ _ => sum_eq_zero fun i _ => ?_
  by_cases h : (∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a
  · refine le_antisymm ((lnT_le hu hb hH hw ok h0 h1 hs hb' d ρ i h).trans ?_) (add_nonneg (pr_nn _) (sum_nonneg fun p _ => by split_ifs; exacts [pr_nn _, le_rfl]))
    split_ifs with h2
    · obtain ⟨g1, g2⟩ := eLk_rng (by omega) hb' h
      exact (den_out (by omega) _ _).le
    · exact le_rfl
  · exact lnT_no hu hb hH hw ok h0 h1 hs d ρ i h
end

/-- Labels whose long length is used by the main rows. -/
theorem bk_dldC {I₀ Ω : Type} [Fintype I₀] [DecidableEq I₀] [Fintype Ω] {H : ℕ} {P : I₀ → Law Ω} {n r : ℕ} {c p₀ b₁ : ℝ} {u b T oN : ℕ} (hH : 20*(u*b) + 2*T = H) {D : Fam P H n r c p₀ b₁} (hD : ∀ d : Fin H, T + 20*(u*b) + oN ≤ d.1 → D.load (3, d) = 0) {x : ℕ} (h : dldC D x ≠ 0) : T < x + oN ∧ x ≤ H := by
  unfold dldC at h
  split_ifs at h with h2
  · refine ⟨?_, h2.2⟩
    exact not_le.1 fun h3 => h (hD _ (by dsimp only; omega))
  · exact absurd rfl h

section
variable {H Kh cut : ℕ} {q : ℝ} {K : Type} {rsvP : Fin H → ℝ} {aPub : Fin 4 × Fin H → K → ℝ} {aMain : Fin 4 × Fin H → ℝ} {C : K → Prop} {g cz : Fin H → Option (Fin H)} {Mc : ℕ} {eHub : Fin Kh → ℤ} {bigOK : Fin Kh → Fin H → Prop} {tBig : Fin Kh × Fin H → ℝ}
  {A₀ A : Type} [Fintype A₀] [Fintype A] {P₀ : Tr2 H → Law A₀} {base : (Tr2 H → A₀) → Completion.Draw H → Completion.Hue} {cr : Fin 4 × Fin H → (Tr2 H → A₀) → Option Unit} {P : IC2 H Kh → Law A} {pj : (IC2 H Kh → A) → (Tr2 H → A₀)}
  {co : Fin 4 × Fin H → (IC2 H Kh → A) → Option (Option K)} {sel : Fin Kh × Fin H → (IC2 H Kh → A) → Prop} {av : Fin 4 × Fin H → (IC2 H Kh → A) → Prop} {txB : Fin Kh × Fin H → Finset (IC2 H Kh)} {tx0 : Fin 4 × Fin H → Finset (IC2 H Kh)}
  (pal : HPal cut q rsvP aPub aMain C g cz Mc eHub bigOK tBig P₀ base cr P pj co sel av txB tx0) (hOK : ∀ a y, bigOK a y → hubDist (eHub a) y < H) {y : IC2 H Kh → A}

include pal hOK in
theorem colH_iff {z : Fin 4 × Fin H} {o : Option K} : colH eHub co sel av y z = some (some o) ↔ co z y = some o := by
  refine ⟨fun h => ?_, colH_pub pal hOK⟩
  unfold colH at h
  split_ifs at h with h1
  · simp at h
  · rcases h2 : co z y with _ | o'
    · rw [h2] at h; cases h
    · rw [h2] at h; exact Option.some.inj h

include pal hOK in
theorem colH_tied {d z : Fin H} (h : g d = some z) {k : K} (hk : C k) : colH eHub co sel av y (0, z) = some (some (some k)) ↔ colH eHub co sel av y (3, d) = some (some (some k)) := by
  rw [colH_iff pal hOK, colH_iff pal hOK]; exact pal.tie d z h k hk y
end

variable {V 𝓛 Γ Ix : Type} [Fintype V] [Fintype 𝓛] [Fintype Γ] [Fintype Ix] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
  {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}
  {ne re n r U₀ T₁ mJ j₀ j₁ s₁ Nb sb X yc Te T₀ m' nW Wr nF G₀ nT nS kB : ℕ} {Nw sw Qf : ℕ → ℕ} {ce εe c₁ ρ c εD εB εq δe δl ηe ηl κs κt κu Eu e₀ : ℝ}
  {y₂ : ℕ → ℕ} {X₂ X₃ Wb nF₀ zs I σ u b' T m q L g U U₁ : ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {P₀ P₁ : Law (Fin (20*(u*b')))}

set_option maxHeartbeats 1600000 in
/-- **The labelling side of Class 4 with hubs: numbers and tree data suffice.** -/
theorem lab_all4h {Kh Ic σc σf oN : ℕ} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} {i₀ i₁ : J₀} {e₁ : E₀} {p₂ pm pb : ℝ} (hu : 0 < u) (hb : 0 < b') (hH : 20*u*b' + 2*T = H) (hI : I + 2*σ = H) (hIc : Ic + 2*σc = H) (hσc : σ ≤ σc) (hσf : σc ≤ σf) (hσT : 2*σc + 2 ≤ T) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (fit : (Z.ph (HLk gb fx) i₀ i₁ e₁).Fit (Z.ndH u b' T m θ X₀ X₁ gb eHub fx) u b' m T H θ X₀ X₁ Ae Ce τ e₃ κ e) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L)
    (h01 : i₀ ≠ i₁) (nu : GenNum (Z.ph (HLk gb fx) i₀ i₁ e₁) u b' T H m q L g 208 θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD) (s4 : S4Num u b' T I σc U Qf kf ff X₀ X₁ kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD p₀ pe)
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b') ≤ a.1 ∧ a.1 ≤ 11*(u*b')) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b') ≤ a.1 ∧ a.1 ≤ 11*(u*b')) (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁)
    (hE : ∀ x : Fin H, T + 9*(u*b') ≤ x.1 → x.1 ≤ T + 11*(u*b') → Fintype.card Z.An * mean P₀ (fun a => ch ((a:ℕ) = x-T)) + p₀ ≤ uProb q' x)
    (fn : FamNum Z pathB.bun ne re n r u b' I σ q L U 2 mJ j₀ s₁ Nb Nw Qf (fun j => 2*kf j) ff ce pe c p₂ P₀ P₁) (ln : LowNum u b' T I σ H U 2 mJ Qf X₀ X₁) (pn : Sup4Num U σ T I mJ Te T₀ Qf kf X₀ X₁ ζD κs κt)
    (sn : SideNum u b' T H σ U 2 n Nb sb mJ j₀ j₁ 5 r X yc U₀ T₁ Te T₀ m' nW Wr nF G₀ nT (Fintype.card Ix) nS kB Nw sw εe εD εB δe δl ηe ηl (κs+κu) (1-ζD+(κt+p₀/2)+κu) (((4*(2*(Qf 0 + 1)) : ℕ) : ℝ) + Eu) ((40*u+4)*Fintype.card Z.Ed/b' + Eu) (2*(r*c)^2) r₀ r₁ ρ c₁ q' εq e₀)
    {zt : ℝ} (go : Outc4 ne re n r (kB+1) U₀ T₁ ce pe εe r₁ q' ρ c₁ c p₂ εD r₀ εq zt) (hr : r₀ ≤ r₁) (g1 : U₀ ≤ U) (g2 : T₁ ≤ H) (g3 : T₁ ≤ b') (g4 : T₁ ≤ 2^j₀*U) (g6 : 20*N ≤ H) (hkB : 1 ≤ kB)
    -- numbers of the hubs
    (x0 : 12 ≤ X₀) (hW₀ : 0 < tw (20*u) X₀ X₁) (T3 : T + oN ≤ 3*b') (x4 : X₁ ≤ 16*u) (few : Fintype.card (HLk gb fx) * ((4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b') ≤ 1/100) (err : Fintype.card (HLk gb fx) * plE (20*u) m X₀ X₁ Bw ω / b' ≤ p₀/2)
    (q2 : q' ≤ 1/10^6) (r2 : r₀ ≤ 1/50) (r3 : r₁ ≤ 1/50) (pk0 : p₀ ≤ 1/1000) (p20 : 0 ≤ p₂) (hp1 : p₂ ≤ 1) (ppm : p₂ ≤ pm) (ppb : p₂ ≤ pb) (hpm : pm + Kh*pb ≤ p₀/2) (ct0 : lo + 208*pe ≤ 942/1000) (hpe1 : 208*pe ≤ 1/10) (ct1 : ζL + ζL*la + 3*ρ₀ ≤ 1) (L1 : ζL ≤ 1) (hla : la ≤ 100*p₀)
    (hre200 : 600 ≤ re) (hrK : (160 + 20*Kh)*u ≤ r) (hc13 : ((13 + oN : ℕ) : ℝ) ≤ c) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hK : 24000*(Kh+1)^2 + 2*(2*ℓ) ≤ r) {Bs θ₁ G₁ : ℕ} (hr2 : 10000*((Kh+1)^4*(2*(2*ℓ)+7))*(Bs+1) ≤ r^2)
    (hQ : Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1))) + 3*Fintype.card J₀ ≤ r) (hfar : ∀ j < j₀, 2*σc + 2*(6*(2*(2^j*U))) ≤ T) (bwN : ((sb:ℝ) ≤ δe*(T-oN : ℕ) ∧ (sb : ℝ) ≤ δl*(T-oN : ℕ)) ∧ Nb*(εD*b' + r*(3 + yc + zs : ℕ)) ≤ ηe*(T-oN : ℕ) ∧ Nb*(εD*b' + r*(3 + yc + zs : ℕ)) ≤ ηl*(T-oN : ℕ))
    -- the finer windows
    (eU : U = 2*U₁) (s1 : ∀ j, (sw j : ℝ) ≤ δe*(2^j*U₁ : ℕ)) (s2 : ∀ j, j₁ ≤ j → (sw j : ℝ) ≤ δl*(2^j*U₁ : ℕ)) {ee : ℕ → ℝ} (eee : ∀ j, ee j = (if j < j₀ then εe else εB)*(2^j*U : ℕ) + (5:ℕ)*(5 + if X ≤ 3*(2*(2^j*U)) + σ + 1 then yc else 0 : ℕ))
    (er1 : ∀ j < mJ, Nw j*(ee j + ee j) ≤ ηe*(2^j*U₁ : ℕ)) (er2 : ∀ j < mJ, j₁ ≤ j → Nw j*(ee j + ee j) ≤ ηl*(2^j*U₁ : ℕ))
    -- the tree
    (hV : Fintype.card V = H) (fr : Frs H N a b t rk) (ga : Gads ctr sd) {S : Option (Fin mJ) → Shp} (hS : S = shpH Z hL gb eHub fx q (bn kf X₀ X₁ U b') mJ)
    {pv : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).Req → 𝓛} {S₀ : Finset V} {q₀ : V → ℕ} (pk : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fS S) pv lk)
    {v : ℕ → Bool → V} {e : ℕ → 𝓛} {uh : Ix → Fin 8 → V} {ed : Ix → Fin 7 → 𝓛} {ow : Ix → (k : Option (Fin mJ)) × (S k).R} {γ₀ : Γ} {pt : V → Option (Prt ((k : Option (Fin mJ)) × (S k).R))}
    (Ro : Roles a b (fS S) pv S₀ v e m' ctr sd hub uh ow γ₀ kB pt) {S₄ : Finset V} (ho : Holes a b S₄ uh ed)
    (hW : ∀ ρ, (univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ wS Wr Wb ρ.1) (hG : (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ G₀)
    -- the contacts
    {tg : Fin H → Option (Fin H)} (inj : ∀ d d' z, tg d = some z → tg d' = some z → d = d') (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) (tgc : ∀ d z, tg d = some z → 16*(u*b') < d.1)
    (tcn : ∀ d z, tg d = some z → T ≤ H - z.1 → (H - z.1 - T) % b' % ℓ ≠ 0) (κu0 : 0 ≤ κu) (un : ∀ lo hi : ℕ, 2*σ ≤ lo → (hi:ℝ) ≤ 6*(X₁*b') → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ κu*hi + Eu)
    (hbs : Hbs oN Z u b' T H gb eHub fx) {supOf : Fin H → ℤ} (geo : HTie (20*(u*b')) T eHub tg supOf θ₁ G₁) (good : ∀ ρ i e, fx ρ i = some e → LinkLab H eHub tg supOf (2*(2*ℓ)+6) Bs e) (deg : ∀ e : ℤ, 2*((univ.filter fun p : R × J₀ => fx p.1 p.2 = some e).card * (c*(2*(c/b')))) ≤ zt) {hd : Fin H → V} {lc : Fin H → 𝓛} {cn : Fin H → ℤ} (Tr : ConTree a b S₀ q₀ tg ctr sd hub pt hd lc cn)
    {rs : Fin H → Bool → V} (Rs : RsvT a b ctr sd hub pt tg hd rs) {Lg : V → Prop} (lg1 : ∀ d z σ, tg d = some z → Lg (rs z σ)) (lg2 : ∀ (ρ : (k : Option (Fin mJ)) × (S k).R), ρ.1 ≠ none → ∀ i σ, Act (fS S ρ) i σ → Lg (pv ρ i σ))
    -- the forced part
    (tS : t ∈ S₀) {o : ℕ} {Y₀ Y Y₂ Z₂ : Finset ℕ} (f0 : FstD H σ X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀) (hY : Y.card + 2 ≤ yc) (oY : σc = σ ∨ ∀ w ∈ Y, w < σc ∨ H < w + σc) (hWb : Wb ≤ Wr) (fz : FrzD U 2 σf T j₀ 5 X₂ X₃ mJ n Wb nF₀ y₂ εD εB r₀ r₁) (hZs : (Z₂.filter fun z => z + X₃ < H).card ≤ zs) (hnF : nF₀ + n*zs*Wr + zs ≤ nF) (hS₀ : S₀.card ≤ nS) (mz : ∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) :
    ∃ q, Full H a b q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ (∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H) ∧
      ∀ d z, tg d = some z → (∃ σ, q (rs z σ) + q (hd z) = H ∧ q (rs z !σ) + q (hd z) + 1 = H) ∨ (q (hd z) = z.1 ∧ ∀ w, q w + z.1 = H ∨ q w + z.1 + 1 = H → Lg w) := by
  have hH' : 20*(u*b') + 2*T = H := by rw [← mul_assoc]; exact hH
  have b0 : (0:ℝ) < b' := by exact_mod_cast hb
  have hT0 : 0 < T := by have := sn.σT; omega
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have k0 : ∀ j, 0 ≤ kf j := fun j => (s4.all j).1.1
  have QU : ∀ j, Qf j ≤ 2^j*U := fun j => (s4.all j).2.1.2
  have ρ0 : 0 ≤ ρ₀ := by rw [nu.ρe]; exact mul_nonneg (by positivity) nu.p0
  have ε0 : ζD*la ≤ ε := by rw [nu.εe]; have : (0:ℝ) ≤ 2*Fintype.card (Z.ph (HLk gb fx) i₀ i₁ e₁).Ed/b'^2 := by positivity
                            linarith
  have bd := bnd4 (m := mJ) hu hb hH hI hIc hσc s4 tg htg
  obtain ⟨ls, hls⟩ : ∃ ls, ls = ls4 U Qf (eta U (bn kf X₀ X₁ U b')) (eta U (bn (fun j => 2*kf j) X₀ X₁ U b')) I σ Ic σc tg mJ := ⟨_, rfl⟩
  have lp {j : ℕ} (hj : j < mJ) (z) : ls j z = pathB.load U Qf (eta U (bn kf X₀ X₁ U b')) I σ j z := by rw [hls]; exact if_pos hj
  have lq (j : ℕ) (z) : ls (mJ+j) z = ctL U Qf (eta U (bn (fun j => 2*kf j) X₀ X₁ U b')) Ic σc tg j z := by rw [hls]; unfold ls4; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [← hls] at bd
  have T16 : T ≤ 16*(u*b') := by have := Nat.le_mul_of_pos_left b' hu; omega
  -- ties are high, the labels next to them are low
  have hi : ∀ d (z : Fin H), tg d = some z → H < 2*z.1 := fun d z h => by
    obtain ⟨t', h1, h2, h3⟩ := htg d z h; have := tgc d z h; have := sn.Tu; omega
  have lo' : ∀ {x : Fin H}, ZnG tg x → 2*x.1 < H := fun {x} ⟨d, y, h1, h2, h3⟩ => by
    have h4 := hi d y h1; have h5 := y.2
    rcases mem_cl3.1 h2 with h | h | h
    · exact absurd (Fin.ext h) h3
    · omega
    · omega
  obtain ⟨Zs, F, sl, cap1, A₀, fA₀, Q₀, base, cr, A, fA, P, pj, co, sel, av, txB, tx0, pal⟩ := stage_hub hu hb hH hw ok fit h0 h1 hs hL h01 nu bd hP₀ hP₁ hp hE x0 hW₀ T3 hbs few err q2 r2 r3 pk0 (p20.trans ppb) (p20.trans ppm) hpm (fun j => mJ ≤ j) tg inj tgc (fun d z h j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [lq, lq]; unfold ctL
    rw [if_pos (show ((3 : Fin 4), d).1 = 3 from rfl), if_neg (show ¬ ((0 : Fin 4), z).1 = 3 from (show ¬ (0 : Fin 4) = 3 by decide)), h]; rfl)
    (by norm_num) ct1 (coin T b' ℓ) (Mc := 2*ℓ) (coin_card (by omega)) (fun x h h' => by
      obtain ⟨d, h1⟩ := h'; have h2 := hi d x h1; have h3 := lo' h; omega)
    (fun x h h' => by
      have h1 : x₀F H x = x.1 := if_pos (lo' h)
      have h2 : T ≤ x.1 := ((mem_filter.1 h').2 : if (0 : Fin 4) = 0 then T ≤ x.1 ∧ x.1 < T + 20*(u*b') else _).1
      obtain ⟨c', h3⟩ := coin_ex (b := b') (ℓ := ℓ) (h1.symm ▸ h2 : T ≤ x₀F H x)
      exact ⟨c', h3, by rw [coin_ul hb (by omega) hH' X₀ X₁ h3, h1]⟩)
    (fun d y h => by
      have h5 := con_coin (ℓ := ℓ) hu hb hH hIc (by omega) s4 hls bd nu.ρe nu.p0 (nu.p0.trans nu.pe0) nu.L0 ct0 hpe1 (by linarith) L1 hla (hi d y h)
      convert h5)
  obtain ⟨y, D, C, ⟨hD, hav, l1, l2, x1, x2, w1, w2, y1, y2⟩, ⟨c1, c2, c3, c4, c5, c6, c7⟩, li1, li2, pg⟩ := fams_out4h (N := N) (sw := sw) (sb := sb) (Rk := kB+1) hu hb hH hI hIc hσc hw ok h0 h1 hs hL p20 hp1 ppm ppb s4 fn tg (coin T b' ℓ) hP₀ sl.s0 sl.ms sl.mf go hr sn.εe0 g1 g2 g3 g4 (by have := sn.Tu; omega) g6
    hre200 hrK hc13 hK hr2 hQ hbs (geo.geo hH' hℓ) good deg htg tgc T16 hfar (by rw [← hls]) pal cap1
  have hOK : ∀ (a : Fin Kh) (y : Fin H), okB u b' T eHub a y → hubDist (eHub a) y < H := fun a y h => by
    have g2 := h.2.2; omega
  rw [← hS] at hD
  have Eg : ∀ lo hi, 2*σ ≤ lo → hi ≤ Te → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ κu*hi + Eu := fun lo hi g1 g2 => un lo hi g1 (by
    have h2 : (hi:ℝ) ≤ 6*b' := by exact_mod_cast (by have := pn.Te2; omega : hi ≤ 6*b')
    have h3 := mul_le_mul_of_nonneg_right (by linarith [nu.X2] : (1:ℝ) ≤ X₁) (Nat.cast_nonneg (α := ℝ) b'); linarith)
  have low1 : ∀ x ≤ T, dldC (D none) x ≤ 1 := fun x hx => by
    unfold dldC; split_ifs with h
    · rw [l1]
      exact ((hub_load hu hb hH hw ok h0 h1 hs hL x0 nu.X2 hW₀ T3 hbs i₀ i₁ e₁ sl.s1 sl.f0 sl.f1 few err).2.2.1 ⟨H-x, by omega⟩ (by dsimp only; omega)).trans (by linarith)
    · exact zero_le_one
  refine side_of4h (S := S) (pv := pv) (D := D) (C := C) (P := pinP H) (base := fun _ => base (pj y)) (col := fun z _ => colH eHub co sel av y z) (y := pin0 H) (U₁ := U₁) (ee := ee) (η := eta U (bn kf X₀ X₁ U b')) (η' := eta U (bn (fun j => 2*kf j) X₀ X₁ U b')) (Qf := Qf) (r := r) (c := c) (p₀ := p₂) (Nw := Nw) (sw := sw) (tg := tg)
    (Nat.mul_pos hu hb) hb hH' hI hIc hσc hσf hσT s4.U1 QU (zero_le_one.trans (fn.ce1.trans fn.cc)) (fun j => eta_nn s4.U1 _ j) (fun j => eta_nn s4.U1 _ j) sn fn.n2 fn.n3 hkB bwN eU s1 s2 eee er1 er2 hV fr ga pk Ro ho hW hG inj htg Tr tgc Rs lg1 lg2 tS f0 hY oY hWb fz hZs hnF hS₀ mz (colH_core pal hOK fun a y h => h.1.2) hD hav (D none).cQ (fun j => ?_)
    (fun x h => bk_dldC hH' (fun d hd => (l1 _).trans (hub_far hu hb hH hw ok h0 h1 hs hL hbs hd)) h) low1 l2 x1 x2 w1 w2 (fun k => ?_) c1 c2 (fun j => (c3 j).le) (by norm_num) c4 c5 c6 c7 (fun d z h j hj x hx => ?_) (fun d z h j => ?_) li1 li2 pg (fun j x => ?_) ?_ ?_
  · letI : Fintype (shpH Z hL gb eHub fx q (bn kf X₀ X₁ U b') mJ (some j)).Req := inferInstanceAs (Fintype (RowQ Bool (Option Bool) Empty 0 1))
    refine ((D (some j)).card_shp ((hD _).trans (congrFun hS _))).trans_le (le_of_eq ?_)
    show Fintype.card (RowQ Bool (Option Bool) Empty 0 1) = _
    simp only [RowQ, Fintype.card_sum, Fintype.card_prod, Fintype.card_empty, Fintype.card_bool, Fintype.card_option, zero_mul, add_zero]
  · cases k with
    | none => exact y1
    | some j => exact y2 j
  · obtain ⟨r1, r2, r3, r4⟩ := colH_rcv (eHub := eHub) (sel := sel) (av := av) pal h (Nat.le_add_right _ _) ((colH_iff pal hOK).1 hj) hx
    exact ⟨r1, r2, r3 (coin_tie (hi d z h) (tcn d z h) hx), r4⟩
  · exact colH_tied pal hOK h (Nat.le_add_right _ _)
  · -- both loads at one length
    by_cases hx : 0 < x ∧ x ≤ H
    swap
    · unfold dldC cldC; rw [dif_neg hx, dif_neg hx, add_zero]; exact zero_le_one
    have hd' : H - x < H := by omega
    have e1 : dldC (D (some j)) x = ls j (3, ⟨H-x, hd'⟩) := by unfold dldC; rw [dif_pos hx, l2, lp j.2]
    have e2 : cldC tg (C j) x = ls (mJ+j) (3, ⟨H-x, hd'⟩) := by
      unfold cldC; rw [dif_pos hx, lq]; unfold ctL; rw [if_pos (show ((3 : Fin 4), (⟨H-x, hd'⟩ : Fin H)).1 = 3 from rfl)]
      cases tg ⟨H-x, hd'⟩ with
      | none => rfl
      | some z => exact c4 j _
    have e3 : ls j (3, ⟨H-x, hd'⟩) + ls (mJ+j) (3, ⟨H-x, hd'⟩) ≤ ∑ i ∈ range (mJ+mJ), ls i (3, ⟨H-x, hd'⟩) := by
      rw [sum_range_add]
      exact add_le_add (single_le_sum (f := fun i => ls i (3, ⟨H-x, hd'⟩)) (fun i _ => bd.nn _ _) (mem_range.2 j.2)) (single_le_sum (f := fun i => ls (mJ+i) (3, ⟨H-x, hd'⟩)) (fun i _ => bd.nn _ _) (mem_range.2 j.2))
    rw [e1, e2]
    refine e3.trans ?_
    by_cases h2 : H - x < 20*(u*b')
    · have h3 := bd.len ⟨H-x, hd'⟩ h2
      have h4 : itp b' (uwE (20*u) X₀ X₁) (H-x) ≤ 1 := by
        have h5 : ∀ D, uwE (20*u) X₀ X₁ D ≤ 1 := fun D => by unfold uwE; split_ifs; exacts [uw_le _, le_rfl]
        exact itp_leC hb (h5 _) (h5 _)
      have h5 := mul_le_mul_of_nonneg_left h4 nu.D0
      have h6 := nu.o3
      dsimp only at h3; linarith
    · obtain ⟨f, h3, -, h4⟩ := bd.lng ⟨H-x, hd'⟩ (not_lt.1 h2)
      have h5 : (0:ℝ) ≤ (208:ℕ)*f := by positivity
      linarith [nu.p0]
  · obtain ⟨y', ϑ, ι, ε', ⟨a1, a2, a3, a4⟩, a5, a6⟩ := pn.early
    exact fe4C (D := D) (C := C) ln pn.top hb hH k0 l2 c4 htg pn.Te2 Eg a1 a2 a3 a4 pn.s0 a5 a6
  · obtain ⟨y', ϑ, ι, ε', ⟨a1, a2, a3, a4⟩, a5, a6⟩ := pn.late
    have hcl : ∀ hi : ℕ, hi ≤ ⌈2*(T:ℝ) + (X₁+2)*b'⌉₊ + 1 → (hi:ℝ) ≤ 6*(X₁*b') := fun hi g2 => by
      have b1 : (1:ℝ) ≤ b' := by exact_mod_cast hb
      have h2 : (T:ℝ) ≤ 3*b' := by exact_mod_cast (Nat.le_add_right _ _).trans T3
      have x2 : (12:ℝ) ≤ X₁ := by linarith [nu.X2]
      have h3 := mul_le_mul_of_nonneg_right x2 (Nat.cast_nonneg (α := ℝ) b')
      have h0' : (0:ℝ) ≤ 2*(T:ℝ) + (X₁+2)*b' := by positivity
      have h4 := Nat.ceil_lt_add_one h0'
      have h5 : (hi:ℝ) ≤ (⌈2*(T:ℝ) + (X₁+2)*b'⌉₊ : ℝ) + 1 := by exact_mod_cast g2
      linarith
    exact fl4h (D := D) (C := C) (hu := hu) (hb := hb) (hH := hH) (hw := hw) ln pn.top ok h0 h1 hs hL hT0 x0 hW₀ T3 hbs x4 err sl.s1 sl.f0 sl.f1 sl.lng nu.o3 ((mul_nonneg nu.D0 nu.la0).trans ε0) nu.D0 pn.t0 k0 l2 c4 htg (fun z => (l1 z).ge) pn.T0 (Nat.le_ceil _) κu0 (fun lo hi g1 g2 => un lo hi (by have := pn.T0; omega) (hcl hi g2)) a1 a2 a3 a4 a5 a6

end LargeTrees.LongChains
