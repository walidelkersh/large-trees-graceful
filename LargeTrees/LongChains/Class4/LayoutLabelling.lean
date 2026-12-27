import LargeTrees.LongChains.Class4.LabellingWithHubs
import LargeTrees.LongChains.Contacts.SetAside
import LargeTrees.LongChains.Layout.OtherRequests
import LargeTrees.LongChains.Layout.Packing
import LargeTrees.LongChains.Layout.PathRows
import LargeTrees.LongChains.Layout.TiltedBalance

/-!
# Class 4: labelling of a layout

`gbOf`, `fxOf`: the links `cx` to labels fixed in advance, split into links to big hubs and others.
**`lay4`**: `lab4h` for a layout with path rows and tilted hub links. Packing, roles and holes of the rows come from the layout as in Class 3 (`Lay.pack`, `Lay.roles`), the balance from `Lay.bal4`.
The contacts `cg z` are gadgets of the layout, set aside by `Roles.sub`; their sides are the reserved packets.
What is left are conditions on the tree: shares, counts, the layout, the hub labels, the contacts and the labels of the forced part.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

section split
variable {R J₀ : Type} {Kh : ℕ}

/-- The big hub at the other end of a link. -/
def gbOf (cx : R → J₀ → Option ℤ) (eHub : Fin Kh → ℤ) (ρ : R) (i : J₀) : Option (Fin Kh) := if h : ∃ a, cx ρ i = some (eHub a) then some h.choose else none
/-- Links to other labels. -/
def fxOf (cx : R → J₀ → Option ℤ) (eHub : Fin Kh → ℤ) (ρ : R) (i : J₀) : Option ℤ := if ∃ a, cx ρ i = some (eHub a) then none else cx ρ i

variable {cx : R → J₀ → Option ℤ} {eHub : Fin Kh → ℤ} {ρ : R} {i : J₀}

theorem gbOf_some {a} (h : gbOf cx eHub ρ i = some a) : cx ρ i = some (eHub a) ∧ fxOf cx eHub ρ i = none := by
  unfold gbOf at h
  split_ifs at h with h1
  exact ⟨Option.some.inj h ▸ h1.choose_spec, if_pos h1⟩
theorem fxOf_some {e} (h : fxOf cx eHub ρ i = some e) : cx ρ i = some e ∧ ∀ a, e ≠ eHub a := by
  unfold fxOf at h
  split_ifs at h with h1
  exact ⟨h, fun a h2 => h1 ⟨a, h2 ▸ h⟩⟩
theorem cx_split (ρ : R) (i : J₀) : cx ρ i = (gbOf cx eHub ρ i).elim (fxOf cx eHub ρ i) fun a => some (eHub a) := by
  by_cases h : ∃ a, cx ρ i = some (eHub a)
  · have h1 : gbOf cx eHub ρ i = some h.choose := dif_pos h
    rw [h1]; exact h.choose_spec
  · rw [show gbOf cx eHub ρ i = none from dif_neg h]; exact (if_neg h).symm
theorem hlk_iff : ((∃ e, fxOf cx eHub ρ i = some e) ∨ ∃ a, gbOf cx eHub ρ i = some a) ↔ ∃ e, cx ρ i = some e := by
  constructor
  · rintro (⟨e, h⟩ | ⟨a, h⟩)
    exacts [⟨e, (fxOf_some h).1⟩, ⟨_, (gbOf_some h).1⟩]
  · rintro ⟨e, h⟩
    by_cases h1 : ∃ a, cx ρ i = some (eHub a)
    · exact .inr ⟨_, dif_pos h1⟩
    · exact .inl ⟨e, (if_neg h1).trans h⟩
end split

set_option maxHeartbeats 3200000 in
/-- **Labelling of a Class 4 layout.** `Δ`: neighbours of a tilted unit in the rows, `6g`: size of the tilt, `cx`: links of the rows to labels fixed in advance. -/
theorem lay4 : ∃ U₁ : ℕ, 10^9 ≤ U₁ ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ {kB : ℕ}, 1 ≤ kB → ∀ {Δ : ℕ}, ((Δ+7 : ℕ):ℝ)*s ≤ 1 → ∃ (u : ℕ) (ρ β ρ₂ X₀ X₁ η : ℝ), 0 < u ∧ 0 < ρ ∧ 0 < β ∧ 0 < ρ₂ ∧ 0 < η ∧ β ≤ s/10^30 ∧ ρ₂ ≤ β/1000 ∧ 3 ≤ β*u ∧ ρ₂ ≤ (β*s)^2/10^66 ∧ β ≤ ρ/1000 ∧ 0 < X₀ ∧ X₀ < X₁ ∧ 2*X₁ + 3 ≤ ρ₂/48*(20*u) ∧
    ∀ (r W yc Kh ℓ o₀ : ℕ) (c : ℝ), 9 ≤ W → 600 ≤ r → (160 + 20*Kh)*u ≤ r → 3 ≤ ℓ → 24000*(Kh+1)^2 + 2*(2*ℓ) ≤ r → 2*10^10 ≤ c → 2 ≤ c*(ρ₂/1000) → 13 + (o₀:ℝ) ≤ c →
    ∃ zt : ℝ, 0 < zt ∧ ∃ j₀ B Xm : ℕ, ∀ {b' T' H I Ic σc oN mJ N m' G₀ nS X' X₂ X₃ L g : ℕ} {y₂ : ℕ → ℕ} {Bs θ₁ G₁ : ℕ} {θ a₀ D lam Vs κu Eu : ℝ}, B ≤ b' → 2*b' ≤ T' → T' + oN ≤ 3*b' → 20*u*b' + 2*T' = H → I + 2*U₁ = H → Ic + 2*σc = H → U₁ ≤ σc → σc ≤ U₁ + o₀ → oN ≤ o₀ → 1 ≤ mJ → I ≤ 2^(mJ-1)*(2*U₁) → 2^mJ*(2*U₁) ≤ 4*H → 20*N ≤ H → L = 108000*1022 →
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
      ∀ d z, tg d = some z → (∃ σ, q (sd (cg z) σ) + q (ctr (cg z)) = H ∧ q (sd (cg z) !σ) + q (ctr (cg z)) + 1 = H) ∨ (q (ctr (cg z)) = z.1 ∧ ∀ w, q w + z.1 = H ∨ q w + z.1 + 1 = H → Lg w) := by
  obtain ⟨U₁, hU, o1⟩ := lab4h
  refine ⟨U₁, hU, fun {s} s0 s1 {kB} hkB {Δ} hΔ => ?_⟩
  obtain ⟨u, ρ, β, ρ₂, X₀, X₁, hu, ρ0, β0, r0, sβ, r22, u2, sr, βρ, X00, x2, u1, o2⟩ := o1 s0 s1 hkB (rt := Δ+7) (by omega) hΔ
  obtain ⟨η, η0, o3⟩ := o2 9
  refine ⟨u, ρ, β, ρ₂, X₀, X₁, η, hu, ρ0, β0, r0, η0, sβ, r22, u2, sr, βρ, X00, x2, u1, fun r W yc Kh ℓ o₀ c hW9 cr cu hℓ cK cc cc0 co => ?_⟩
  obtain ⟨zt, zt0, j₀, B, Xm, o4⟩ := o3 r W yc Kh ℓ o₀ c hW9 cr cu hℓ cK cc cc0 co
  refine ⟨zt, zt0, j₀, B, Xm, ?_⟩
  intro b' T' H I Ic σc oN mJ N m' G₀ nS X' X₂ X₃ L g y₂ Bs θ₁ G₁ θ a₀ D lam Vs κu Eu hB t2 t3 hH hI hIc hσ hσ' hoN hm top hJ g6 hLL X R Γ Ix J₀ J₁ St _ _ _ _ _ _ F Y T ctr sd jv sn hL Z hZ S₀ q₀ cx eHub i₀ i₁ h01 θ1 θ2 θe ha hD hlam hV a1 a2 l1 l2 d1 d2 V3 cR cS cQ
    hcx few hr2 etop erng ela ek2 etl deg g1 g2 g3 g4 i1 i2 hX u0 u1' v0 v1 hlen hcon ga ok tk hn pu po h0 hpj rp hh cr' γ₀ rl hjv hsn hq hl hd w1 w3 tg inj htg tgc tga un supOf geo good cg cn cinj cg0 cval clk Lg lg1 lg2 hS tS l0 o Y₀ Y₁ Y₂ Z₂ f0 hY oY hX₂ hX₃ hη₂ hzs hS₀ mz
  haveI : Nonempty F.Lk := by
    obtain ⟨l, -⟩ := UF.lk_of (F := F) (.inl ⟨F.x₀, 0, l0, rfl, rfl⟩); exact ⟨l⟩
  have nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u := fun γ σ u h => (rl.nbs γ σ u h).1
  have hmk : Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV 500 L)) × Option Bool)) := ok.marks ga hL hn hjv hsn
  have hZ' : ∀ ρ, Z.D ρ = rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV 500 L)) × Option Bool)) (Y.dir T ctr jv sn 500 L) ρ := fun ρ => by rw [hZ]; rfl
  have memS : ∀ {v : F.P}, v ∈ S₀ ↔ Y.st v = .z := by rw [hS]; simp
  -- packets with links to labels fixed in advance
  have hub : ∀ {ρ i e}, cx ρ i = some e → ∃ v : F.P, Y.st v = .m ρ ∧ jv v = i := fun {ρ i e} h => by
    rw [hcx] at h
    unfold conF at h
    split_ifs at h with h1
    obtain ⟨-, v, h2, -⟩ := h1
    exact ⟨v, mrk_none.1 h2⟩
  have bp : BunPk F.la F.lb pathB.bun (paV F pu po) (paL F pu po) := path_pk h0 hpj (fun r i => (rl.bst _ r).2 ⟨i, none, rfl, fun h => absurd rfl h⟩) rl.conb
  have elb : ∀ ρ i a, gbOf cx eHub ρ i = some a → (Z.D ρ).cla i = some 1 := fun ρ i a h => by
    have h1 := (gbOf_some h).1
    obtain ⟨v, h2, rfl⟩ := hub h1
    rw [hZ, Lay.cla_eq ok hjv rl.cm h2, if_pos (ela v ρ a h2 h1)]
  have pk := (Lay.pack (Z := Z) (fx := cx) ok tk rl hjv hmk hZ' bp memS hcx).tr (shp_le (cx := cx) (fx := fxOf cx eHub) (gb := gbOf cx eHub) (eHub := eHub) cx_split elb _) (shp_ge cx_split (fun ρ i a h => (gbOf_some h).2) elb _)
  have Ro := (Lay.roles (Z := Z) (fx := cx) (B := pathB.bun) ok ga rl hkB hmk hZ' hn).tr (shp_le (cx := cx) (fx := fxOf cx eHub) (gb := gbOf cx eHub) (eHub := eHub) cx_split elb (lkS F.la F.lb Z hL cx S₀ (Y.mrk ctr jv sn) pathB.bun _ mJ (paL F pu po))) (shp_ge cx_split (fun ρ i a h => (gbOf_some h).2) elb _)
  rw [← hS] at Ro
  -- the contacts
  let Cn : Γ → Prop := fun γ => ∃ d z, tg d = some z ∧ cg z = γ
  have hc : ∀ d z, tg d = some z → Cn (cg z) := fun d z h => ⟨d, z, h, rfl⟩
  have n0 : ¬ Cn γ₀ := fun ⟨d, z, h, e⟩ => cg0 d z h e
  have cp : ∀ d z, tg d = some z → Y.pt Z hL cx 500 pathB.bun (ctr (cg z)) = none := fun d z h => by
    obtain ⟨x, h1, -, h2, -⟩ := clk d z h; rw [h1]; exact pt_none.2 (.inl h2)
  obtain ⟨lc, Tr⟩ := con_tree (a := F.la) (S₀ := S₀) (q₀ := q₀) (hub := fun v => v = F.lst v.1) (Cn := Cn) (cn := cn) UF.lb_inj ga hc cinj cp (fun d z h => by
      obtain ⟨x, h1, -, -, h2 | ⟨y, h2, h3, h4⟩, -⟩ := clk d z h
      · obtain ⟨l, h3, h4⟩ := UF.lk_inl (F := F) h2; exact ⟨l, h4.trans h1.symm, .inl h3⟩
      · obtain ⟨l, h5, h6⟩ := UF.lk_of (F := F) (.inr ⟨y, x, h2, rfl, rfl⟩)
        exact ⟨l, h6.trans h1.symm, .inr ⟨_, h3, h5, h4⟩⟩) (fun d z h l hl => by
      obtain ⟨x, h1, h2, -, -, h3⟩ := clk d z h
      have h4 := UF.la_inr.1 hl
      rw [h1, show F.pk x 0 = F.lst x by unfold UF.lst; rw [h2]] at h4
      obtain ⟨y, h5, h6⟩ := UF.par_lst.1 h4
      rw [h6]; exact pt_none.2 (.inl (h3 y h5))) cval
  have Rs := Ro.rsv ga hc cinj cp
  have e1 : Fintype.card F.P = H := by rw [← hlen, Fintype.card_sigma]; exact sum_congr rfl fun x _ => Fintype.card_fin _
  have fr : Frs H N F.la F.lb (F.pk F.x₀ 0) fun v => F.rk v.1 * (∑ x, F.len x) + v.2.1 := UF.frs hcon
  have hbs : Hbs oN Z.tw u b' T' H (gbOf cx eHub) eHub (fxOf cx eHub) := {
    top := etop
    rng := fun ρ i e h => erng ρ i e (fxOf_some h).1 (fxOf_some h).2
    one := fun ρ i a h => (gbOf_some h).2
    lab := elb
    kl := fun ρ i h => by
      obtain ⟨e, h1⟩ := hlk_iff.1 h
      obtain ⟨v, h2, rfl⟩ := hub h1
      by_cases h3 : Z.κ ρ (jv v) = 0
      · exact .inl (if_pos h3)
      right
      have h4 : Y.pw F jv ρ (jv v) = v := pw_eq hjv h2
      have h5 : T.k v ≠ 0 := by rw [hZ] at h3; rw [← h4]; exact h3
      have h6 : T.k v = 1 := by have := ek2 v ρ e h2 h1; have := Tlt.Wk.k_le (T := T) v; omega
      obtain ⟨h7, h8⟩ := tl_of tk h6
      obtain ⟨e', h9, h10⟩ := etl v.1 ρ h7 (h8 ▸ h2)
      rw [← h8, h1] at h9; cases h9
      have h11 : lLk (gbOf cx eHub) eHub (fxOf cx eHub) ρ (jv v) < T' := by
        have h12 := cx_split (cx := cx) (eHub := eHub) ρ (jv v)
        rw [h1] at h12
        unfold lLk
        rcases h13 : gbOf cx eHub ρ (jv v) with _ | a
        · rw [h13] at h12
          have h12 : some e = fxOf cx eHub ρ (jv v) := h12
          rw [← h12]; exact h10
        · rw [(gbOf_some h13).2]
          rw [h13] at h12
          have h12 : some e = some (eHub a) := h12
          show eHub a < T'
          rw [← Option.some.inj h12]; exact h10
      show (if Z.κ ρ (jv v) = 0 then 0 else kd (Z.β ρ (jv v))) = if bLk Z.β T' (gbOf cx eHub) eHub (fxOf cx eHub) ρ (jv v) then 4 else 5
      unfold bLk kd
      rw [if_neg h3, if_pos h11]
      cases Z.β ρ (jv v) <;> rfl }
  have bal : Z.tw.Bal4 (gbOf cx eHub) (fxOf cx eHub) (Δ+7) (6*g) := by
    rw [hZ]
    refine Lay.bal4 ok tk ga hjv nbs rl.cm hmk hq hl hd (fun ρ i h => ?_) fun x ρ h1 h2 => ?_
    · obtain ⟨e, h⟩ := hlk_iff.1 h
      obtain ⟨v, h1, rfl⟩ := hub h
      exact ⟨v, h1, rfl, ek2 v ρ e h1 h⟩
    · obtain ⟨e, h, -⟩ := etl x ρ h1 h2
      exact hlk_iff.2 ⟨e, h⟩
  have okZ : Z.tw.Ok := by rw [hZ]; exact (Lay.bulk_ok ok tk hjv nbs).tw
  have hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.tw.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.tw.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) := by
    rw [hZ]; exact Lay.bulk_inj ok tk ga hjv nbs
  have deg' : ∀ e : ℤ, 2*((univ.filter fun p : R × J₀ => fxOf cx eHub p.1 p.2 = some e).card * (c*(2*(c/b')))) ≤ zt := fun e => by
    by_cases h : ∀ a, e ≠ eHub a
    · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun p hp => ?_)) (by positivity)) two_pos.le) (deg e h)
      exact mem_filter.2 ⟨mem_univ _, (fxOf_some (mem_filter.1 hp).2).1⟩
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ hp => h (fxOf_some hp).2)]; simpa using zt0.le
  have hW := Lay.row_card (Z := Z) (fx := cx) (q := 500) (hL := hL) (B := pathB.bun) ok rl.bst rl.hb w1
  have hG := Lay.free_card (Z := Z) (fx := cx) (q := 500) (hL := hL) (B := pathB.bun) ok rl.hz w3
  obtain ⟨q, q1, q2, q3, q4⟩ := o4 hB t2 t3 hH hI hIc hσ hσ' hoN hm top hJ g6 hLL (Z := Z.tw) hL (gb := gbOf cx eHub) (eHub := eHub) (fx := fxOf cx eHub) h01 ((i₀, none), (i₀, none)) okZ bal θ1 θ2 θe ha hD hlam hV a1 a2 l1 l2 d1 d2 V3 hinj cR cS cQ few hr2 hbs deg'
    g1 g2 g3 g4 i1 i2 hX u0 u1' v0 v1 e1 fr (ga.sub Cn) (S := shpT Z.tw hL (gbOf cx eHub) eHub (fxOf cx eHub) cx 500 _ mJ) shpT_eq pk (Ro.sub n0) (Lay.holes ok rl) (fun ρ => cdl (hW ρ)) (cdl hG) inj htg tgc tga un geo (fun ρ i e h => good ρ i e (fxOf_some h).1 (fxOf_some h).2)
    Tr Rs lg1 (fun ρ hρ i σ _ => by
      obtain ⟨_ | j, ρ⟩ := ρ
      · exact absurd rfl hρ
      · rcases i with i | i
        · exact lg2 ⟨j, ρ⟩ i
        · exact i.1.elim)
    (memS.2 tS) f0 hY oY hX₂ hX₃ hη₂ hzs hS₀ (fun γ => mz γ.1)
  exact ⟨q, q1, q2, fun γ h => q3 ⟨γ, fun ⟨d, z, h1, h2⟩ => h d z h1 h2⟩, q4⟩
end LargeTrees.LongChains
