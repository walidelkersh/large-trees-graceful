import LargeTrees.LongChains.Class4.LayoutLabelling

/-!
# Class 4: the statement of `lay4` as a definition

`Lay4K`: the part of `lay4` after the constants, so that later theorems can take it as a hypothesis. The text is copied from `lay4`; `lay4k` proves that it is the same statement.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- **What `lay4` gives for fixed constants.** -/
def Lay4K (U₁ kB Δ u : ℕ) (s ρ β ρ₂ X₀ X₁ η : ℝ) (r W yc Kh ℓ o₀ : ℕ) (c zt : ℝ) (j₀ B Xm : ℕ) : Prop :=
  ∀ {b' T' H I Ic σc oN mJ N m' G₀ nS X' X₂ X₃ L g : ℕ} {y₂ : ℕ → ℕ} {Bs θ₁ G₁ : ℕ} {θ a₀ D lam Vs κu Eu : ℝ}, B ≤ b' → 2*b' ≤ T' → T' + oN ≤ 3*b' → 20*u*b' + 2*T' = H → I + 2*U₁ = H → Ic + 2*σc = H → U₁ ≤ σc → σc ≤ U₁ + o₀ → oN ≤ o₀ → 1 ≤ mJ → I ≤ 2^(mJ-1)*(2*U₁) → 2^mJ*(2*U₁) ≤ 4*H → 20*N ≤ H → L = 108000*1022 →
    ∀ {X R Γ Ix J₀ J₁ St : Type} [Fintype X] [Fintype R] [Fintype Γ] [Fintype Ix] [Fintype J₀] [Fintype St] {F : UF X}
      {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (bn (tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4))) X₀ X₁ (2*U₁) b' j)) J₁} {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} (hL : 0 < L) {Z : Bulk R J₀ (EM J₀) St}, Z = Y.bulk T ctr jv sn 500 hL →
      ∀ {S₀ : Finset F.P} {q₀ : F.P → ℕ} {cx : R → J₀ → Option ℤ} {eHub : Fin Kh → ℤ} {i₀ i₁ : J₀}, i₀ ≠ i₁ →
    -- the main rows: shares and bounds
    1/(2*10^14) ≤ ((Δ+7 : ℕ):ℝ)*θ → ((Δ+7 : ℕ):ℝ)*θ ≤ 1/10^14 → ((6*g : ℕ):ℝ)*θ = 28*L*Fintype.card Z.An → (Fintype.card Z.An : ℝ) = a₀*(20*u*b') → (Fintype.card Z.Ed : ℝ) + Fintype.card (HLk (gbOf cx eHub) (fxOf cx eHub)) = D*(20*u*b') → (Z.nl : ℝ) = lam*(20*u*b') → (Fintype.card (Z.V 1) : ℝ) = Vs*(20*u*b') →
    2/10^28*s ≤ a₀ + β/100 → a₀ + ρ₂ ≤ 2/10^28*s → 1 - 1000*a₀ ≤ lam + 14*L*a₀ → lam + 14*L*a₀ + 517*a₀ ≤ 1 - β/2 → 1 - 1000*a₀ ≤ D + 14*L*a₀ → D + 14*L*a₀ + 517.5*a₀ ≤ 1 - β/2 → Vs ≤ 3/10^4 →
    (Fintype.card R : ℝ) ≤ r*b' → 10*(2*2^L)^Fintype.card St ≤ c → Fintype.card J₀ + (Fintype.card (EM J₀) + Fintype.card St * (Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1))) + 3*Fintype.card J₀ ≤ r →
    -- the links to labels fixed in advance
    cx = conF F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV 500 L)) × Option Bool)) S₀ q₀ → 20*(Fintype.card (HLk (gbOf cx eHub) (fxOf cx eHub)) : ℝ) ≤ u*b' → 10000*((Kh+1)^4*(2*(2*ℓ)+7))*(Bs+1) ≤ r^2 →
    (∀ a, (T' + 20*(u*b') ≤ eHub a ∧ eHub a + 4 ≤ H) ∨ (-(oN:ℤ) ≤ eHub a ∧ eHub a < T')) → (∀ ρ i e, cx ρ i = some e → (∀ a, e ≠ eHub a) → ((T' + 20*(u*b') ≤ e ∧ e + 4 ≤ H) ∨ (0 ≤ e ∧ e < T'))) →
    (∀ v ρ a, Y.st v = .m ρ → cx ρ (jv v) = some (eHub a) → ∃ γ, ctr γ = v) → (∀ v ρ e, Y.st v = .m ρ → cx ρ (jv v) = some e → T.k v ≠ 2) → (∀ x ρ, T.tl x → Y.st (F.pk x 0) = .m ρ → ∃ e, cx ρ (jv (F.pk x 0)) = some e ∧ e < T') →
    (∀ e : ℤ, (∀ a, e ≠ eHub a) → 2*((univ.filter fun p : R × J₀ => cx p.1 p.2 = some e).card * (c*(2*(c/b')))) ≤ zt) →
    -- counts
    β/5*H ≤ m' → m' ≤ β/4*H → G₀ ≤ 2*β*H → nS ≤ β/10*H → 1/10^28*s*H ≤ Fintype.card Ix + ρ*H/24 → (Fintype.card Ix : ℝ) ≤ 1/10^28*s*H + ρ*H/48 → 10^22*((yc:ℝ)+1) + U₁ + 1 ≤ X' → 0 ≤ κu → κu ≤ ρ₂ → 0 ≤ Eu → Eu ≤ U₁/10^7 →
    -- the layout
    ∑ x, F.len x = H → (∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N) → Gads ctr sd → Y.Ok F ctr sd → T.Wk Y F ctr sd → Y.n₁ = 500+14+14*L →
    ∀ {pu : (j : Fin mJ) × Fin (bn (tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4))) X₀ X₁ (2*U₁) b' j) → X} {po : (j : Fin mJ) × Fin (bn (tier (j₀+4) (3/8*(1 - (1/10^7)/4)) (3/8*(1 - ρ₂/4))) X₀ X₁ (2*U₁) b' j) → ℕ},
    (∀ r, 1 ≤ po r ∧ po r + 3 ≤ F.len (pu r)) → (∀ r r', pu r = pu r' → r = r' ∨ po r + 3 < po r' ∨ po r' + 3 < po r) →
    ∀ {rp : ℕ → X × ℕ} {hh : Ix → X} {cr : Ix → R} {γ₀ : Γ}, Y.Rl F ctr sd pathB.bun (paV F pu po) rp m' hh cr γ₀ kB → Nam Y F jv →
    (∀ x x' c i i' e e', Y.base x = some c → Y.base x' = some c → Y.zk x = some i → Y.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e') →
    (∀ β, (univ.filter fun x => T.tq x ∧ Y.hf x = β).card = g) → (∀ β, (univ.filter fun x => T.tl x ∧ Y.hf x = β).card = 3*g) → (∀ x, T.tl x → (univ.filter fun v => F.Nbr (F.pk x 0) v ∧ ∃ c, Y.mn v c).card ≤ Δ) →
    (∀ c, (univ.filter fun v : F.P => Y.base v.1 = some c).card ≤ W) → (univ.filter fun v : F.P => Y.st v = .g).card ≤ G₀ →
    -- the contacts
    ∀ {tg : Fin H → Option (Fin H)}, (∀ d d' z, tg d = some z → tg d' = some z → d = d') → (∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) → (∀ d z, tg d = some z → 16*(u*b') < d.1) →
    (∀ d z, tg d = some z → T' ≤ H - z.1 → (H - z.1 - T') % b' % ℓ ≠ 0) → (∀ lo hi : ℕ, 2*U₁ ≤ lo → (hi:ℝ) ≤ 6*(X₁*b') → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ κu*hi + Eu) → ∀ {supOf : Fin H → ℤ}, HTie (20*(u*b')) T' eHub tg supOf θ₁ G₁ →
    (∀ ρ i e, cx ρ i = some e → (∀ a, e ≠ eHub a) → LinkLab H eHub tg supOf (2*(2*ℓ)+6) Bs e) →
    ∀ {cg : Fin H → Γ} {cn : Fin H → ℤ}, (∀ d d' z z', tg d = some z → tg d' = some z' → cg z = cg z' → z = z') → (∀ d z, tg d = some z → cg z ≠ γ₀) → (∀ d z, tg d = some z → (z.1 : ℤ) = cn z + d.1 ∧ 0 < d.1) →
    (∀ d z, tg d = some z → ∃ x, ctr (cg z) = F.pk x 0 ∧ F.len x = 1 ∧ Y.st (F.pk x 0) = .g ∧ (F.up x = some (.inl (cn z)) ∨ ∃ y, F.up x = some (.inr y) ∧ F.lst y ∈ S₀ ∧ (q₀ (F.lst y) : ℤ) = cn z) ∧ ∀ y, F.up y = some (.inr x) → Y.st (F.pk y 0) = .g) →
    ∀ {Lg : F.P → Prop}, (∀ d z σ, tg d = some z → Lg (sd (cg z) σ)) → (∀ r i, Lg (paV F pu po r i none)) →
    -- the forced part
    S₀ = (univ.filter fun v => Y.st v = .z) → Y.st (F.pk F.x₀ 0) = .z → 1 < F.len F.x₀ → ∀ {o : ℕ} {Y₀ Y₁ Y₂ Z₂ : Finset ℕ}, FstD H U₁ X' X₂ X₃ Y₀ o y₂ Y₁ Y₂ Z₂ F.la F.lb S₀ q₀ → Y₁.card + 2 ≤ yc → (σc = U₁ ∨ ∀ w ∈ Y₁, w < σc ∨ H < w + σc) → Xm ≤ X₂ → X₃ + 2 ≤ T' → (∀ h, X₂ ≤ h → (y₂ h : ℝ) ≤ η*h) → ((Z₂.filter fun z => z + X₃ < H).card : ℝ) ≤ zt*b' → S₀.card ≤ nS →
    (∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) →
    ∃ q, Full H F.la F.lb q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ (∀ γ, (∀ d z, tg d = some z → cg z ≠ γ) → ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H) ∧
      ∀ d z, tg d = some z → (∃ σ, q (sd (cg z) σ) + q (ctr (cg z)) = H ∧ q (sd (cg z) !σ) + q (ctr (cg z)) + 1 = H) ∨ (q (ctr (cg z)) = z.1 ∧ ∀ w, q w + z.1 = H ∨ q w + z.1 + 1 = H → Lg w)

theorem lay4k : ∃ U₁ : ℕ, 10^9 ≤ U₁ ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ {kB : ℕ}, 1 ≤ kB → ∀ {Δ : ℕ}, ((Δ+7 : ℕ):ℝ)*s ≤ 1 → ∃ (u : ℕ) (ρ β ρ₂ X₀ X₁ η : ℝ), 0 < u ∧ 0 < ρ ∧ 0 < β ∧ 0 < ρ₂ ∧ 0 < η ∧ β ≤ s/10^30 ∧ ρ₂ ≤ β/1000 ∧ 3 ≤ β*u ∧ ρ₂ ≤ (β*s)^2/10^66 ∧ β ≤ ρ/1000 ∧ 0 < X₀ ∧ X₀ < X₁ ∧ 2*X₁ + 3 ≤ ρ₂/48*(20*u) ∧
    ∀ (r W yc Kh ℓ o₀ : ℕ) (c : ℝ), 9 ≤ W → 600 ≤ r → (160 + 20*Kh)*u ≤ r → 3 ≤ ℓ → 24000*(Kh+1)^2 + 2*(2*ℓ) ≤ r → 2*10^10 ≤ c → 2 ≤ c*(ρ₂/1000) → 13 + (o₀:ℝ) ≤ c →
    ∃ zt : ℝ, 0 < zt ∧ ∃ j₀ B Xm : ℕ, Lay4K U₁ kB Δ u s ρ β ρ₂ X₀ X₁ η r W yc Kh ℓ o₀ c zt j₀ B Xm := lay4

end LargeTrees.LongChains
