import LargeTrees.LongChains.Class4.HubLabellingFromTree
import LargeTrees.LongChains.Class4.Labelling
import LargeTrees.LongChains.Class4.ScaledConditions
import LargeTrees.LongChains.Hubs.TiltBalance
import LargeTrees.LongChains.Rows.StringEndLaw

/-!
# Class 4 with hubs and a scale: all constants chosen

**`lab4h`**: `lab_all4h` with the constants filled in. Order: `U₁` -> `s`, `kB`, `rt` -> `ρ, β, ρ₂, X₀, X₁, u` -> `Wb` -> `η` -> bounds `r, W, yc, c` of the rows and the number `Kh` of big hubs -> `zt` (small hubs), `j₀, B` -> every `b ≥ B`.
What is left are conditions on the tree data: shares (every hub link counts as one more edge), counts, contacts, hubs, forced part.
New: `ℓ` = length of the blocks of the coin (no tie at the last depth of a block); the conclusion says which packets stand next to a contact head.
New: the balance `Bulk.Bal4` with tilted hub links; `rt`: bound for the tilted edges per unit of the tilt, `θ` is of the order `10⁻¹⁴/rt`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical
/-- **Few pre-labelled packets, by density.** For a bundle and an error `εB` there is a density `η`: from a constant depth `Xm` on, `η h` labels and lengths up to every depth `h` can be fixed in advance. -/
theorem frz_dns {A qB n Wb : ℕ} {εB β r₀ r₁ : ℝ} (hA : 0 < A) (hε : 0 < εB) (h0 : 0 < r₀) (h1 : 0 < r₁) (hW : 100*(n*Wb*εB) ≤ β) : ∃ η : ℝ, 0 < η ∧ ∀ U σ j₀ : ℕ, ∃ Xm : ℕ, ∀ {X₂ X₃ T mJ H : ℕ} {y₂ : ℕ → ℕ} {εD : ℝ}, 0 ≤ εD → 2*εD ≤ εB → Xm ≤ X₂ → X₃ + 2 ≤ T → 2^mJ*U ≤ 4*H →
    (∀ h, X₂ ≤ h → (y₂ h : ℝ) ≤ η*h) → ∃ nF : ℕ, FrzD U A σ T j₀ qB X₂ X₃ mJ n Wb nF y₂ εD εB r₀ r₁ ∧ (nF:ℝ) ≤ β/20*H := by
  have A0 : (0:ℝ) < A := by exact_mod_cast hA
  obtain ⟨η, e0, e1, e3, e4⟩ : ∃ η : ℝ, 0 < η ∧ ((qB:ℝ)+1)*η ≤ εB/(24*A) ∧ η ≤ r₀^2/2000 ∧ η ≤ r₁^2/2000 := by
    refine ⟨min (εB/(24*A)/(qB+1)) (min (r₀^2/2000) (r₁^2/2000)), by positivity, ?_, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    exact (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  refine ⟨η, e0, fun U σ j₀ => ⟨(6*(A*(2^j₀*U))+2*σ+2) + 4*σ + 5, fun {X₂ X₃ T mJ H y₂ εD} d0 d1 hX hT hJ hy => ?_⟩⟩
  have bl : ∀ {r : ℝ}, η ≤ r^2/2000 → ∀ h, X₂ ≤ h → (2*y₂ h : ℝ) < r^2/240*h := fun {r} g h hh => by
    have h2 : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have h5 := mul_le_mul_of_nonneg_right g h2.le
    have h8 := mul_pos (by linarith only [e0, g] : 0 < r^2) h2
    linarith only [h5, h8, hy h hh]
  have hi : ∀ j, X₂ ≤ 6*(A*(2^j*U)) + 2*σ + 2 → εD*(2^j*U : ℕ) + ((qB:ℝ)+1)*y₂ (6*(A*(2^j*U)) + 2*σ + 2) ≤ εB*(2^j*U : ℕ) := fun j hj => by
    have h5 : 6*(A*(2^j*U)) + 2*σ + 2 ≤ 12*(A*(2^j*U)) := by omega
    have h6 : ((6*(A*(2^j*U)) + 2*σ + 2 : ℕ):ℝ) ≤ 12*(A*((2^j*U : ℕ):ℝ)) := by exact_mod_cast h5
    have h7 := mul_le_mul_of_nonneg_left (hy _ hj) (by positivity : (0:ℝ) ≤ (qB:ℝ)+1)
    have h8 := mul_le_mul e1 h6 (Nat.cast_nonneg _) (by positivity)
    have h10 : εB/(24*A)*(12*(A*((2^j*U : ℕ):ℝ))) = εB/2*((2^j*U : ℕ):ℝ) := by field_simp; ring
    have h11 := mul_le_mul_of_nonneg_right d1 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    linarith only [h7, h8, h10, h11]
  refine ⟨_, ⟨by linarith only [d1, d0, hε], hT, fun j hj => ?_, hi, fun h hh => ⟨bl e3 h hh, bl e4 h hh⟩, le_rfl⟩, ?_⟩
  · have h5 := Nat.mul_le_mul_left A (Nat.mul_le_mul_right U (Nat.pow_le_pow_right two_pos hj.le)); omega
  · have h5 : ∑ j : Fin mJ, ((if X₂ ≤ 6*(A*(2^j.1*U)) + 2*σ + 2 then y₂ (6*(A*(2^j.1*U)) + 2*σ + 2) else 0 : ℕ):ℝ) ≤ εB*(4*H) := by
      refine (sum_le_sum (g := fun j : Fin mJ => εB*((2^j.1*U : ℕ):ℝ)) fun j _ => ?_).trans ?_
      · have p0 : (0:ℝ) ≤ ((2^j.1*U : ℕ):ℝ) := Nat.cast_nonneg _
        show _ ≤ εB*((2^j.1*U : ℕ):ℝ)
        split_ifs with h
        · have h6 := hi j h
          have h7 := mul_nonneg d0 p0
          have h8 : (0:ℝ) ≤ qB*y₂ (6*(A*(2^j.1*U)) + 2*σ + 2) := by positivity
          linarith only [h6, h7, h8]
        · rw [Nat.cast_zero]; exact mul_nonneg hε.le p0
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (sum_pw U mJ).trans hJ) hε.le
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ n*Wb)
    have h7 := mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α := ℝ) H)
    have h8 : (0:ℝ) ≤ n*Wb*εB*H := by positivity
    push_cast at h6 ⊢
    linarith only [h6, h7, h8]

theorem four_le {j x r : ℕ} (h : j + x + 3*j ≤ r) : j + (j + x) ≤ r := by omega

/-- More trials for the early families, a smaller allowance for the late ones. -/
theorem FamNum.up {R J₀ E₀ St J E : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype J] [DecidableEq J] [Fintype E] {Z : Bulk R J₀ E₀ St} {B : Bun J E} {ne re n r u b I σ q L U A mJ j₀ s₁ Nb : ℕ} {Nw Qf : ℕ → ℕ} {kf ff : ℕ → ℝ} {ce pe c p₀ : ℝ} {P₀ P₁ : Law (Fin (20*(u*b)))}
    (fn : FamNum Z B ne re n r u b I σ q L U A mJ j₀ s₁ Nb Nw Qf kf ff ce pe c p₀ P₀ P₁) {re' : ℕ} {p₂ : ℝ} (h1 : re ≤ re') (h2 : re' ≤ r) (h3 : p₂ ≤ p₀) : FamNum Z B ne re' n r u b I σ q L U A mJ j₀ s₁ Nb Nw Qf kf ff ce pe c p₂ P₀ P₁ :=
  { fn with
    rr := h2
    pp := h3.trans fn.pp
    re1 := fn.re1.trans h1
    k1 := fun j hj => (fn.k1 j hj).trans (Nat.cast_le.2 h1)
    rA := fn.rA.trans h1
    rJ := fn.rJ.trans h1
    f2 := fun j => h3.trans (fn.f2 j) }

set_option maxHeartbeats 3200000 in
/-- **Labelling side of Class 4 with a scale `s`, hubs and all constants chosen.** -/
theorem lab4h : ∃ U₁ : ℕ, 10^9 ≤ U₁ ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ {kB : ℕ}, 1 ≤ kB → ∀ {rt : ℕ}, 1 ≤ rt → rt*s ≤ 1 → ∃ (u : ℕ) (ρ β ρ₂ X₀ X₁ : ℝ), 0 < u ∧ 0 < ρ ∧ 0 < β ∧ 0 < ρ₂ ∧ β ≤ s/10^30 ∧ ρ₂ ≤ β/1000 ∧ 3 ≤ β*u ∧ ρ₂ ≤ (β*s)^2/10^66 ∧ β ≤ ρ/1000 ∧ 0 < X₀ ∧ X₀ < X₁ ∧ 2*X₁ + 3 ≤ ρ₂/48*(20*u) ∧
    ∀ Wb : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ (r W yc Kh ℓ o₀ : ℕ) (c : ℝ), Wb ≤ W → 600 ≤ r → (160 + 20*Kh)*u ≤ r → 3 ≤ ℓ → 24000*(Kh+1)^2 + 2*(2*ℓ) ≤ r → 2*10^10 ≤ c → 2 ≤ c*(ρ₂/1000) → 13 + (o₀:ℝ) ≤ c →
    ∃ zt : ℝ, 0 < zt ∧ ∃ j₀ B Xm : ℕ, ∀ {b' T H I Ic σc oN mJ N m' G₀ nS X X₂ X₃ L g : ℕ} {y₂ : ℕ → ℕ} {Bs θ₁ G₁ : ℕ} {θ a₀ D lam Vs κu Eu : ℝ}, B ≤ b' → 2*b' ≤ T → T + oN ≤ 3*b' → 20*u*b' + 2*T = H → I + 2*U₁ = H → Ic + 2*σc = H → U₁ ≤ σc → σc ≤ U₁ + o₀ → oN ≤ o₀ → 1 ≤ mJ → I ≤ 2^(mJ-1)*(2*U₁) → 2^mJ*(2*U₁) ≤ 4*H → 20*N ≤ H → L = 108000*1022 →
    ∀ {V 𝓛 Γ Ix : Type} [Fintype V] [Fintype 𝓛] [Fintype Γ] [Fintype Ix] {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
      {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St} (hL : 0 < L) {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} {i₀ i₁ : J₀} (_ : i₀ ≠ i₁) (_ : E₀),
    -- the main rows: balance, shares, bounds
    Z.Ok → Z.Bal4 gb fx rt g → 1/(2*10^14) ≤ rt*θ → rt*θ ≤ 1/10^14 → g*θ = 28*L*Fintype.card Z.An → (Fintype.card Z.An : ℝ) = a₀*(20*u*b') → (Fintype.card Z.Ed : ℝ) + Fintype.card (HLk gb fx) = D*(20*u*b') → (Z.nl : ℝ) = lam*(20*u*b') → (Fintype.card (Z.V 1) : ℝ) = Vs*(20*u*b') →
    2/10^28*s ≤ a₀ + β/100 → a₀ + ρ₂ ≤ 2/10^28*s → 1 - 1000*a₀ ≤ lam + 14*L*a₀ → lam + 14*L*a₀ + 517*a₀ ≤ 1 - β/2 → 1 - 1000*a₀ ≤ D + 14*L*a₀ → D + 14*L*a₀ + 517.5*a₀ ≤ 1 - β/2 → Vs ≤ 3/10^4 →
    (∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) →
    (Fintype.card R : ℝ) ≤ r*b' → 10*(2*2^L)^Fintype.card St ≤ c → Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1))) + 3*Fintype.card J₀ ≤ r →
    -- the hubs
    20*(Fintype.card (HLk gb fx) : ℝ) ≤ u*b' → 10000*((Kh+1)^4*(2*(2*ℓ)+7))*(Bs+1) ≤ r^2 → Hbs oN Z u b' T H gb eHub fx → (∀ e : ℤ, 2*((univ.filter fun p : R × J₀ => fx p.1 p.2 = some e).card * (c*(2*(c/b')))) ≤ zt) →
    -- counts
    β/5*H ≤ m' → m' ≤ β/4*H → G₀ ≤ 2*β*H → nS ≤ β/10*H → 1/10^28*s*H ≤ Fintype.card Ix + ρ*H/24 → (Fintype.card Ix : ℝ) ≤ 1/10^28*s*H + ρ*H/48 → 10^22*((yc:ℝ)+1) + U₁ + 1 ≤ X → 0 ≤ κu → κu ≤ ρ₂ → 0 ≤ Eu → Eu ≤ U₁/10^7 →
    -- the tree
    Fintype.card V = H → Frs H N a b t rk → Gads ctr sd → ∀ {S : Option (Fin mJ) → Shp}, S = shpH Z hL gb eHub fx 500 (bn (tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4))) X₀ X₁ (2*U₁) b') mJ →
    ∀ {pv : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : Option (Fin mJ)) × (S k).R, (S ρ.1).Req → 𝓛} {S₀ : Finset V} {q₀ : V → ℕ}, RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fS S) pv lk →
    ∀ {v : ℕ → Bool → V} {e : ℕ → 𝓛} {uh : Ix → Fin 8 → V} {ed : Ix → Fin 7 → 𝓛} {ow : Ix → (k : Option (Fin mJ)) × (S k).R} {γ₀ : Γ} {pt : V → Option (Prt ((k : Option (Fin mJ)) × (S k).R))},
    Roles a b (fS S) pv S₀ v e m' ctr sd hub uh ow γ₀ kB pt → ∀ {S₄ : Finset V}, Holes a b S₄ uh ed →
    (∀ ρ, (univ.filter fun w => pt w = some (Prt.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ wS W Wb ρ.1) → (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = uh i j.succ.castSucc).card ≤ G₀ →
    -- the contacts
    ∀ {tg : Fin H → Option (Fin H)}, (∀ d d' z, tg d = some z → tg d' = some z → d = d') → (∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) → (∀ d z, tg d = some z → 16*(u*b') < d.1) →
    (∀ d z, tg d = some z → T ≤ H - z.1 → (H - z.1 - T) % b' % ℓ ≠ 0) → (∀ lo hi : ℕ, 2*U₁ ≤ lo → (hi:ℝ) ≤ 6*(X₁*b') → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ κu*hi + Eu) → ∀ {supOf : Fin H → ℤ}, HTie (20*(u*b')) T eHub tg supOf θ₁ G₁ → (∀ ρ i e, fx ρ i = some e → LinkLab H eHub tg supOf (2*(2*ℓ)+6) Bs e) →
    ∀ {hd : Fin H → V} {lc : Fin H → 𝓛} {cn : Fin H → ℤ}, ConTree a b S₀ q₀ tg ctr sd hub pt hd lc cn →
    ∀ {rs : Fin H → Bool → V}, RsvT a b ctr sd hub pt tg hd rs → ∀ {Lg : V → Prop}, (∀ d z σ, tg d = some z → Lg (rs z σ)) → (∀ (ρ : (k : Option (Fin mJ)) × (S k).R), ρ.1 ≠ none → ∀ i σ, Act (fS S ρ) i σ → Lg (pv ρ i σ)) →
    -- the forced part
    t ∈ S₀ → ∀ {o : ℕ} {Y₀ Y Y₂ Z₂ : Finset ℕ}, FstD H U₁ X X₂ X₃ Y₀ o y₂ Y Y₂ Z₂ a b S₀ q₀ → Y.card + 2 ≤ yc → (σc = U₁ ∨ ∀ w ∈ Y, w < σc ∨ H < w + σc) → Xm ≤ X₂ → X₃ + 2 ≤ T → (∀ h, X₂ ≤ h → (y₂ h : ℝ) ≤ η*h) → ((Z₂.filter fun z => z + X₃ < H).card : ℝ) ≤ zt*b' → S₀.card ≤ nS → (∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) →
    ∃ q, Full H a b q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ (∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H) ∧
      ∀ d z, tg d = some z → (∃ σ, q (rs z σ) + q (hd z) = H ∧ q (rs z !σ) + q (hd z) + 1 = H) ∨ (q (hd z) = z.1 ∧ ∀ w, q w + z.1 = H ∨ q w + z.1 + 1 = H → Lg w) := by
  obtain ⟨U₀, -, o1⟩ := outc4_exists (10^10) 600 (ce := 2*10^10) (pe := (1/10^7)/10^4) (εe := 1/10^19) (r₁ := 1/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U₁, hU₁⟩ : ∃ U₁, U₁ = U₀ + 10^22 := ⟨_, rfl⟩
  refine ⟨U₁, by omega, fun {s} s0 s1 {kB} hkB {rt} hr hrs => ?_⟩
  obtain ⟨ρ, c₁, ρ0, c0, o2⟩ := o1 (q := 1/10^28*s) (by positivity) (by linarith only [s1]) (kB+1) (by omega)
  obtain ⟨β, ρ₂, X₀, X₁, u, m, P, sr, smr, sβ, lr, mρ, ur⟩ := pre4_rt U₀ hkB ρ0 c0 s0 s1 hr
  have rR : (1:ℝ) ≤ rt := by exact_mod_cast hr
  have sm : 10^30 ≤ (m:ℝ)*s := le_trans (by linarith only [one_le_pow₀ (n := 2) rR]) smr
  rw [← hU₁] at P
  have r0 := P.r20
  have r2 := P.r21
  have β0 := P.β0
  have hU1 : 0 < U₁ := by omega
  have βs : β ≤ 1/10^30 := by linarith only [sβ, s1]
  have uR : (1:ℝ) ≤ u := by linarith only [P.u3, P.m1]
  have hu : 0 < u := by exact_mod_cast (zero_lt_one.trans_le uR)
  have X00 : 0 < X₀ := by linarith only [P.x1, P.m1]
  have βs0 : 0 < β*s := mul_pos β0 s0
  have βs1 : β*s ≤ 1/10^30 := (mul_le_of_le_one_right β0.le s1).trans βs
  refine ⟨u, ρ, β, ρ₂, X₀, X₁, hu, ρ0, P.β0, r0, sβ, P.r22, P.u2, sr, ?_, X00, P.x2, P.u1, fun Wb => ?_⟩
  · have h1 : (1:ℝ) ≤ kB := by exact_mod_cast hkB
    have h2 := mul_le_mul_of_nonneg_right (show (2700:ℝ) ≤ 300*((kB:ℝ)+2)^2 by nlinarith only [h1]) β0.le
    linarith only [h2, P.b2, β0]
  obtain ⟨n, Nl, Nb, εB, eB0, hj'⟩ := mid4_two (u := u) P.β0 r0 Wb
  obtain ⟨_, -, -, hj0⟩ := hj' 0 0 0
  obtain ⟨_, -, Q0⟩ := hj0 0
  obtain ⟨η, η0, hη⟩ := frz_dns (A := 2) (qB := 5) (r₀ := 1/(4*10^30)*(β*s)) (r₁ := 1/50) two_pos eB0 (by positivity) (by positivity) Q0.e4
  refine ⟨η, η0, fun r W yc Kh ℓ o₀ c hWb cr cu hℓ cK cc cc0 co => ?_⟩
  -- shares of the main rows and of the bundles in the allowance `p₀ = ρ₂/10^5`
  obtain ⟨p₂, hp₂⟩ : ∃ p₂ : ℝ, p₂ = ρ₂/10^5/(4*(Kh+1)) := ⟨_, rfl⟩
  have K0 : (0:ℝ) ≤ Kh := Nat.cast_nonneg _
  have p20 : 0 < p₂ := by rw [hp₂]; positivity
  have pe4 : p₂*(4*(Kh+1)) = ρ₂/10^5 := by rw [hp₂]; exact div_mul_cancel₀ _ (by positivity)
  have pK : 0 ≤ Kh*p₂ := mul_nonneg K0 p20.le
  have p24 : p₂ ≤ ρ₂/10^5/4 := by linarith only [pe4, pK]
  have hpm : ρ₂/10^5/4 + Kh*p₂ ≤ ρ₂/10^5/2 := by linarith only [pe4, p20]
  obtain ⟨εD, e0, eDB, hj⟩ := hj' r W yc
  obtain ⟨zt₀, zt0', T₁, -, go⟩ := o2 n r (c := c) (p₀ := p₂) (ε := εD) (r₀ := 1/(4*10^30)*(β*s)) (εq := ρ/12) (by omega) (by linarith only [cc]) p20 (by linarith only [r2, p24]) e0 (by positivity) (by positivity)
  -- short lengths fixed in advance
  obtain ⟨zt, zt0, zt1, zt2, zt3⟩ : ∃ zt : ℝ, 0 < zt ∧ zt ≤ zt₀ ∧ Nb*(r*zt) ≤ ρ₂/400 ∧ (n*W + 1)*zt ≤ β/20 := by
    refine ⟨min zt₀ (min (ρ₂/400/(Nb*r + 1)) (β/20/(n*W + 1))), by positivity, min_le_left _ _, ?_, ?_⟩
    · have h1 := (min_le_right zt₀ _).trans (min_le_left (ρ₂/400/((Nb:ℝ)*r + 1)) (β/20/((n:ℝ)*W + 1)))
      have h2 := (le_div_iff₀ (by positivity)).1 h1
      have h3 : 0 ≤ min zt₀ (min (ρ₂/400/((Nb:ℝ)*r + 1)) (β/20/((n:ℝ)*W + 1))) := by positivity
      linarith only [h2, h3]
    · have h1 := (min_le_right zt₀ _).trans (min_le_right (ρ₂/400/((Nb:ℝ)*r + 1)) (β/20/((n:ℝ)*W + 1)))
      have h2 := (le_div_iff₀ (by positivity)).1 h1
      linarith only [h2]
  obtain ⟨j₀, Q, QB⟩ := hj T₁
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = W*(n*((3 + yc + 2^j₀*(2*U₁) : ℕ):ℝ) + 1) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨B₁, h1⟩ := ex_big (40*u) (by positivity : 0 < ρ₂/48)
  obtain ⟨B₂, h2⟩ := ex_big (Nb*(r*((3 + yc : ℕ):ℝ))) (by positivity : 0 < ρ₂/400)
  obtain ⟨B₃, h3⟩ := ex_big (2*((40*(u:ℝ)+4)*(20*u) + U₁/10^7 + 2*(r*c)^2) + 3 + 2*yc) (by positivity : (0:ℝ) < 1/10^64*(β*s)^2)
  obtain ⟨B₄, h4⟩ := scales_small A A0 (by have := P.β0; positivity : 0 < β/20)
  obtain ⟨Xm, h5'⟩ := hη (2*U₁) (U₁ + o₀) j₀
  refine ⟨zt, zt0, j₀, B₁ + B₂ + B₃ + B₄ + (U₁ + o₀ + 6*(2^j₀*(2*U₁)) + 2) + (10*u+4)*o₀ + (3*(96*(2^j₀*(2*U₁)) + 2*U₁ + 2 + 8*(2*U₁+1)) + 6), Xm, ?_⟩
  intro b' T H I Ic σc oN mJ N m' G₀ nS X X₂ X₃ L g y₂ Bs θ₁ G₁ θ a₀ D lam Vs κu Eu hB t2 t3o hH hI hIc hσ hσ' hoN hm top hJ g6 hLL V 𝓛 Γ Ix _ _ _ _ a b t rk ctr sd hub R J₀ E₀ St _ _ _ _ _ _ Z hL gb eHub fx i₀ i₁ h01 e₁ ok bal θ1 θ2 θe ha hD hlam hV a1 a2 l1 l2 d1 d2 V3 hinj cR cS cQ few hr2 hbs deg g1 g2 g3 g4 i1 i2 hX u0 u1 v0 v1 cV fr ga S hS pv lk S₀ q₀ pk v e uh ed ow γ₀ pt Ro S₄ ho hW hG tg inj htg tgc tga un supOf geo good hd lc cn Tr rs Rs Lg lg1 lg2 tS o Y₀ Y Y₂ Z₂ f0 hY oY hX₂ hX₃ hη₂ hzs hS₀ mz
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = 96*(2^j₀*(2*U₁)) + 2*U₁ + 2 + 8*(2*U₁+1) := ⟨_, rfl⟩
  rw [← hT₀] at hB
  have b0 : 0 < b' := by omega
  have bR : (0:ℝ) < b' := by exact_mod_cast b0
  have t3 : T ≤ 3*b' := by omega
  have hoB : (10*u+4)*oN ≤ b' := (Nat.mul_le_mul_left _ hoN).trans (by omega)
  have B1 : U₁ + 6*(2^j₀*(2*U₁)) + 2 ≤ b' := by omega
  have B1c : σc + 6*(2^j₀*(2*U₁)) + 2 ≤ b' := by omega
  have co' : ((13 + oN : ℕ) : ℝ) ≤ c := le_trans (by push_cast; linarith only [(Nat.cast_le.2 hoN : (oN:ℝ) ≤ o₀)]) co
  have bH : b' ≤ H := by omega
  have p1 : 2^j₀ ≤ 2^j₀*(2*U₁) := Nat.le_mul_of_pos_right _ (by omega)
  have LR : (L:ℝ) = 108000*1022 := by rw [hLL]; norm_num
  have uT : 3*T ≤ 2*(u*b') := by
    have h1 : (5:ℝ) ≤ u := by linarith only [P.u3, P.m1]
    have h2 : 5 ≤ u := by exact_mod_cast h1
    have h3 := Nat.mul_le_mul_right b' h2; omega
  -- numbers of the hubs
  obtain ⟨x12, x4, hW₀, hl12, hCap, few', err, E0, E1, E2⟩ := hub_num P hr lr (smr.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) s1)) mρ ur θ1 θ2 b0 (n := Fintype.card (HLk gb fx)) (Nat.cast_nonneg _) few
  have θs : s/(2*10^14) ≤ θ := by
    have h1 := mul_le_mul_of_nonneg_left θ1 s0.le
    have θ0 : 0 ≤ θ := by by_contra h; linarith only [θ1, mul_nonpos_of_nonneg_of_nonpos (by linarith only [rR] : (0:ℝ) ≤ rt) (not_le.1 h).le]
    have h2 := mul_le_mul_of_nonneg_right hrs θ0
    linarith only [h1, h2]
  have θ0 : 0 < θ := lt_of_lt_of_le (by positivity) θs
  have θ3 : θ ≤ 1/10^14 := (le_mul_of_one_le_left θ0.le rR).trans θ2
  have θ4 : θ ≤ 1/2 := θ3.trans (by norm_num)
  obtain ⟨hw, hs, Ae, Ce, τ, e₃, α, G, κ, e', K, C₀, ρ₀, v₀, v₁, ε, sL, sD, nu⟩ := gen4s (Z := Z.ph (HLk gb fx) i₀ i₁ e₁) (Nc := 208) P s0 s1 sr sm sβ (by norm_num) (h1 b' (by omega)) b0 hH uT t3 hLL θs θ3 (mul_nonneg (Nat.cast_nonneg _) E0) E1 (mul_nonneg (Nat.cast_nonneg _) (by linarith only [E0])) E2 (by rw [ph_An]; exact θe) rfl (by rw [ph_An]; exact ha) (by rw [ph_Ed]; push_cast; exact hD) (by rw [ph_nl]; exact hlam) (by rw [ph_V]; exact hV) a1 a2 l1 l2 d1 d2 V3
  obtain ⟨s4, ln, κs, κt, ks0, ks1, k0, z0, k1, pn⟩ := scal4 P Q (U := 2*U₁) rfl hσ t2 t3 hI B1c hm top
  obtain ⟨cP, cb, cp, -, cE⟩ := cen_ok (T := T) (H := H) hu b0 hH (q' := 1/10^28*s) (p₀ := ρ₂/10^5) (a := a₀) (An := Fintype.card Z.An) (by positivity) (by positivity) (by linarith only [a1, sβ, s0]) ha (by linarith only [a2, r0])
  have fn := fams4 (Z := Z) P Q (U := 2*U₁) (I := I) (mJ := mJ) (P₀ := cenL hu b0) (P₁ := cenL hu b0) rfl cb cb hinj (by omega) cc cc0 cR (by have := Nat.mul_le_mul_right u (Nat.le_add_right 160 (20*Kh)); omega) cS (four_le cQ)
  have fn2 : FamNum Z pathB.bun (10^10) 600 n r u b' I U₁ 500 L (2*U₁) 2 mJ j₀ 1 Nb (nwT (j₀+4) (10^10) Nl) (qT (2*U₁) j₀ ((1/10^7)/1000) (ρ₂/1000)) (fun j => 2*tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4)) j) (tier j₀ ((1/10^7)/10^4) (ρ₂/10^5)) (2*10^10) ((1/10^7)/10^4) c p₂ (cenL hu b0) (cenL hu b0) :=
    fn.up (by norm_num) cr (by linarith only [p24, r0])
  have hE : ((Fintype.card Z.Ed : ℕ):ℝ) ≤ 20*u*b' := by
    refine (le_add_of_nonneg_right (Nat.cast_nonneg (Fintype.card (HLk gb fx)))).trans (hD.trans_le (mul_le_of_le_one_left (by positivity) ?_))
    rw [LR] at d2; linarith only [d2, a1, sβ, s0, β0]
  have B6 : W*(n*(((3 + yc + 2^j₀*(2*U₁) : ℕ):ℝ)*(mJ+1)) + 1) ≤ β/20*H := by
    have h5 := h4 mJ H ((Nat.le_mul_of_pos_right _ (by omega)).trans hJ) (by omega)
    refine le_trans ?_ h5
    have h6 : (0:ℝ) ≤ W*mJ := by positivity
    rw [hA]; linarith only [h6]
  have B5 : 2*((40*(u:ℝ)+4)*(20*u) + Eu + 2*(r*c)^2) + 3 + 2*yc ≤ 1/10^64*(β*s)^2*b' := by linarith only [h3 b' (by omega), v1]
  obtain ⟨nF, fz, hF⟩ := h5' e0.le eDB hX₂ hX₃ hJ hη₂
  obtain ⟨zs, hzs'⟩ : ∃ zs, zs = (Z₂.filter fun z => z + X₃ < H).card := ⟨_, rfl⟩
  rw [← hzs'] at hzs
  have B2 : Nb*(r*((3 + yc + zs : ℕ):ℝ)) ≤ ρ₂/200*b' := by
    have g1 := h2 b' (by omega)
    have g2 := mul_le_mul_of_nonneg_left hzs (by positivity : (0:ℝ) ≤ Nb*r)
    have g3 := mul_le_mul_of_nonneg_right zt2 bR.le
    push_cast at g1 ⊢; linarith only [g1, g2, g3]
  have F2 : ((nF + n*zs*W + zs : ℕ):ℝ) ≤ β/10*H := by
    have g2 := mul_le_mul_of_nonneg_left hzs (by positivity : (0:ℝ) ≤ n*W + 1)
    have g3 := mul_le_mul_of_nonneg_right zt3 bR.le
    have g4 := mul_le_mul_of_nonneg_left (Nat.cast_le.2 bH : (b':ℝ) ≤ H) (by positivity : 0 ≤ β/20)
    push_cast; linarith only [g2, g3, g4, hF]
  obtain ⟨nW, nT, sn, bwN⟩ := sid4s P s0 s1 sr Q QB hoB (U := 2*U₁) (T₀ := T₀) (c := c) (κs := κs) (κl' := 1 - 3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(8/3 + 2*(ρ₂/1000)) + (κt + ρ₂/10^5/2)) (εq := ρ/12) rfl hX t2 t3 hH hJ (by omega) (by omega) (h1 b' (by omega)) B2 B5 B6 ks0 ks1 (add_nonneg z0 (add_nonneg k0 (by positivity))) (by linarith only [k1, r0]) u0 u1 v0 v1 hE le_rfl g1 g2 g3 g4 F2 i1 i2
  have w := wins4 P QB (U := 2*U₁) (X := X) rfl hX
  obtain ⟨lb0, lb1⟩ := P.ln (6*(2:ℕ)) (by norm_num) (by push_cast; linarith only [P.x1, P.m1])
  have ct0 : 3/8*(1 - ρ₂/4)*(1 + 6*((1/10^7)/1000))*(5/2)*(1 + Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)) + 208*((1/10^7)/10^4) ≤ 942/1000 := by
    have h1 : 3/8*(1 - ρ₂/4)*(1 + 6*((1/10^7)/1000))*(5/2) ≤ 3/8*(1 + 6*((1/10^7)/1000))*(5/2) := by linarith only [r0]
    have h2 := mul_le_mul h1 (by linarith only [lb1, r2] : 1 + Real.log (6*(2:ℕ)) / Real.log (X₁/X₀) ≤ 1 + 1/1000) (by linarith only [lb0]) (by norm_num)
    linarith only [h2]
  have ct1 : 3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(5/2) + 3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(5/2)*(Real.log (6*(2:ℕ)) / Real.log (X₁/X₀)) + 3*ρ₀ ≤ 1 ∧ 3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(5/2) ≤ 1 := by
    have h0 : (0:ℝ) ≤ 1 + 6*(ρ₂/1000) := by positivity
    have h1 : 3/8*(1 - ρ₂/4)*(1 + 6*(ρ₂/1000))*(5/2) ≤ 3/8*(1 + 1/1000)*(5/2) := by
      have := mul_le_mul (by linarith only [r0] : 3/8*(1 - ρ₂/4) ≤ 3/8) (by linarith only [r2] : 1 + 6*(ρ₂/1000) ≤ 1 + 1/1000) h0 (by norm_num)
      linarith only [this]
    have h2 := mul_le_mul h1 (by linarith only [lb1, r2] : Real.log (6*(2:ℕ)) / Real.log (X₁/X₀) ≤ 1/1000) lb0 (by norm_num)
    have h3 := nu.ρe
    push_cast at h3
    exact ⟨by linarith only [h1, h2, h3, r2], by linarith only [h1]⟩
  have hfar : ∀ j < j₀, 2*σc + 2*(6*(2*(2^j*(2*U₁)))) ≤ T := fun j hj => by
    have h1 := Nat.mul_le_mul_right (2*U₁) (Nat.pow_le_pow_right two_pos (show j+1 ≤ j₀ from hj))
    have h2 : 2^(j+1)*(2*U₁) = 2*(2^j*(2*U₁)) := by rw [pow_succ]; ring
    omega
  exact lab_all4h (e₁ := e₁) (p₂ := p₂) (pm := ρ₂/10^5/4) (pb := p₂) hu b0 hH hI hIc hσ hσ' (by omega) hw ok (nu.fit _ (ph_ok ok h01) (ph_lbal bal.lab) (Bulk.hnd_nod ok (fun h => hbs.kl _ _ h.2) hu b0 θ0.le θ4 hw hs x12 P.x2 hW₀ hl12 hCap bal.slope bal.tot)) θ0.le θ4 hs hL h01 nu s4 cP cP cp cE fn2 ln (pn T₀ hT₀.ge) sn go (by linarith only [βs1]) (by omega) (by have := Q.j1; omega) (by have := Q.j1; omega) (Q.j1.trans p1) g6 hkB
    x12 hW₀ t3o x4 few' err (by linarith only [s1]) (by linarith only [βs1]) le_rfl (by linarith only [r2]) p20.le (by linarith only [r2, p24]) p24 le_rfl hpm ct0 (by norm_num) ct1.1 ct1.2 (by linarith only [lb1]) le_rfl cu co' hℓ cK hr2 cQ hfar bwN
    rfl (fun j => (w.1 j).2) w.2.1 (ee := eeT (2*U₁) U₁ X yc j₀ (1/10^19) εB) (fun j => rfl) (fun j _ => w.2.2.2.1 j) (fun j _ h => w.2.2.2.2 j h) cV fr ga hS pk Ro ho hW hG inj htg tgc tga u0 un hbs geo good (fun e => (deg e).trans zt1) Tr Rs lg1 lg2 tS f0 hY oY hWb fz hzs'.ge le_rfl hS₀ mz

end LargeTrees.LongChains
