import LargeTrees.LongChains.Class4.PathRows
import LargeTrees.LongChains.Contacts.Schedule
import LargeTrees.LongChains.Hubs.FrozenLinks

/-!
# Class 4: hubs, contacts and frozen labels of a design

`Hp4`: the conditions of `lay4` on the links to labels fixed in advance, on the contacts and on the forced part.
**`Dsg.Wk.hp4`**: they hold for a design with sites `Ps`, hubs `Hs` and contacts `Kc`. Order of the choices: sides and labels of the sites and hubs (`frz4`), order of the contacts (`con_sched`), ties (`site_sched`), bad labels (`good_lab`), labels of the other frozen units (`frz4`).
The first site is `none`: the vertex `x` of the start (constant `2U₁-σc+1`) or the unit `w₀` (label `U₁+1`, `σc = U₁`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Λ Ix J₀ St : Type} {F : UF X} {mJ : ℕ} {n : ℕ → ℕ}

/-- **Conditions of `lay4` on hubs, contacts and the forced part.** -/
structure Hp4 [Fintype X] [Fintype R] [Fintype J₀] (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) Empty) (U₁ c₀ m' q L H σc I Ic M b' T' oN ℓ Bs dz nZ tm y : ℕ) (X' X₂ X₃ : ℕ) (κu Eu η : ℝ) (jv : F.P → J₀) (sn : Ix → Bool → St) (γ₀ : D.G) (Ct : Finset X)
    {Kh : ℕ} (q₀ : F.P → ℕ) (eHub : Fin Kh → ℤ) (tg : Fin H → Option (Fin H)) (supOf : Fin H → ℤ) (θ₁ G₁ : ℕ) (cg : Fin H → D.G) (cn : Fin H → ℤ) (o : ℕ) (y₂ : ℕ → ℕ) (Y₀ Y₁ Y₂ Z₂ : Finset ℕ) : Prop where
  r1 : ∀ a, (T' + 20*M ≤ eHub a ∧ eHub a + 4 ≤ H) ∨ (-(oN:ℤ) ≤ eHub a ∧ eHub a < T')
  r2 : ∀ ρ i e, Dsg.Wk.cxD D kP U₁ c₀ m' q L jv sn q₀ ρ i = some e → (∀ a, e ≠ eHub a) → ((T' + 20*M ≤ e ∧ e + 4 ≤ H) ∨ (0 ≤ e ∧ e < T'))
  r3 : ∀ v ρ a, (D.lay kP U₁ c₀ m').st v = .m ρ → Dsg.Wk.cxD D kP U₁ c₀ m' q L jv sn q₀ ρ (jv v) = some (eHub a) → ∃ γ, D.ctr γ = v
  r5 : ∀ x ρ, D.tl x → (D.lay kP U₁ c₀ m').st (F.pk x 0) = .m ρ → ∃ e, Dsg.Wk.cxD D kP U₁ c₀ m' q L jv sn q₀ ρ (jv (F.pk x 0)) = some e ∧ e < T'
  r6 : ∀ e : ℤ, (∀ a, e ≠ eHub a) → (univ.filter fun p : R × J₀ => Dsg.Wk.cxD D kP U₁ c₀ m' q L jv sn q₀ p.1 p.2 = some e).card ≤ dz
  t1 : ∀ d d' z, tg d = some z → tg d' = some z → d = d'
  t2 : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t
  t3 : ∀ d z, tg d = some z → 16*M < d.1
  t4 : ∀ d z, tg d = some z → T' ≤ H - z.1 → (H - z.1 - T') % b' % ℓ ≠ 0
  t5 : ∀ lo hi : ℕ, 2*U₁ ≤ lo → hi ≤ tm → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ κu*hi + Eu
  t6 : HTie (20*M) T' eHub tg supOf θ₁ G₁
  t7 : ∀ ρ i e, Dsg.Wk.cxD D kP U₁ c₀ m' q L jv sn q₀ ρ i = some e → (∀ a, e ≠ eHub a) → LinkLab H eHub tg supOf (2*(2*ℓ)+6) Bs e
  c1 : ∀ d d' z z', tg d = some z → tg d' = some z' → cg z = cg z' → z = z'
  c2 : ∀ d z, tg d = some z → cg z ≠ γ₀
  c3 : ∀ d z, tg d = some z → (z.1 : ℤ) = cn z + d.1 ∧ 0 < d.1
  c4 : ∀ d z, tg d = some z → ∃ x, D.ctr (cg z) = F.pk x 0 ∧ F.len x = 1 ∧ (D.lay kP U₁ c₀ m').st (F.pk x 0) = .g ∧
    (F.up x = some (.inl (cn z)) ∨ ∃ y, F.up x = some (.inr y) ∧ F.lst y ∈ (univ.filter fun v : F.P => (D.lay kP U₁ c₀ m').st v = .z) ∧ (q₀ (F.lst y) : ℤ) = cn z) ∧ ∀ y, F.up y = some (.inr x) → (D.lay kP U₁ c₀ m').st (F.pk y 0) = .g
  c5 : ∀ d z, tg d = some z → ∃ v, cg z = .inl v ∧ v.1.1 ∈ Ct
  fst : FstD H U₁ X' X₂ X₃ Y₀ o y₂ Y₁ Y₂ Z₂ F.la F.lb (univ.filter fun v : F.P => (D.lay kP U₁ c₀ m').st v = .z) q₀
  y1 : Y₁.card ≤ 3*U₁ + 1
  y1s : σc = U₁ ∨ ∀ w ∈ Y₁, w < σc ∨ H < w + σc
  y2 : ∀ h, X₂ ≤ h → (y₂ h : ℝ) ≤ η*h
  z2 : (Z₂.filter fun z => z + X₃ < H).card ≤ nZ
  tip : q₀ (F.pk F.x₀ 0) = y
  mir : ∀ γ, D.ctr γ ∈ (univ.filter fun v : F.P => (D.lay kP U₁ c₀ m').st v = .z) → ∃ σ, q₀ (D.sd kP γ σ) + q₀ (D.ctr γ) = H ∧ q₀ (D.sd kP γ !σ) + q₀ (D.ctr γ) + 1 = H

/-- A nonempty finite set as the range of a list. -/
theorem list_of {α : Type} (E : Finset α) (h0 : E.Nonempty) {k : ℕ} (h : E.card ≤ k) : ∃ f : Fin k → α, (∀ a, f a ∈ E) ∧ ∀ x ∈ E, ∃ a, f a = x := by
  obtain ⟨x₀, hx₀⟩ := h0
  refine ⟨fun a => if h : a.1 < E.card then (E.equivFin.symm ⟨a.1, h⟩).1 else x₀, fun a => ?_, fun x hx => ?_⟩
  · dsimp only; split_ifs
    · exact (E.equivFin.symm _).2
    · exact hx₀
  · refine ⟨⟨(E.equivFin ⟨x, hx⟩).1, (E.equivFin ⟨x, hx⟩).2.trans_le h⟩, ?_⟩
    dsimp only; rw [dif_pos (E.equivFin ⟨x, hx⟩).2]
    exact congrArg Subtype.val (E.equivFin.symm_apply_apply ⟨x, hx⟩)

/-- Numbers `1, …, |P|` without gaps. -/
theorem rank_ge {Θ : Type} (Q : Finset Θ) (k : Θ → ℕ) (hi : ∀ i ∈ Q, ∀ j ∈ Q, k i = k j → i = j) (h1 : ∀ i ∈ Q, 1 ≤ k i ∧ k i ≤ Q.card) {j : ℕ} (hj : j ≤ Q.card) : j ≤ (Q.filter fun i => k i ≤ j).card := by
  have h2 := filter_card_add_filter_neg_card_eq_card (s := Q) fun i => k i ≤ j
  have h3 : (Q.filter fun i => ¬ k i ≤ j).card ≤ (Ioc j Q.card).card := card_le_card_of_injOn k (fun i hi => by
    have h4 := mem_filter.1 (mem_coe.1 hi); exact mem_coe.2 (mem_Ioc.2 ⟨not_le.1 h4.2, (h1 i h4.1).2⟩)) fun i hi' i' hi'' h => hi i (mem_filter.1 (mem_coe.1 hi')).1 i' (mem_filter.1 (mem_coe.1 hi'')).1 h
  rw [Nat.card_Ioc] at h3; omega

/-- **Units with a role.** `Ps`: sites, `Hs`: hubs, `w₀`: first site in the rows, `Xt`: parents of tilted units, `Cs`: all sites with contacts, `Kc s`: contacts at `s`. -/
structure Rol4 {𝔹 : Type} [Fintype X] (D : Dsg F R Λ Ix 𝔹 Empty) (U₁ c₀ σc H : ℕ) (x₁ : ℕ → ℕ) (π : X → ℕ) (Ps Hs w₀ Xt : X → Prop) (Cs : Finset X) (Kc : Option X → Finset X) (nP nH nX dz Bc tm : ℕ) : Prop where
  par : ∀ x y, F.up x = some (.inr y) → π x % 2 = (π y + F.len y) % 2
  frz : ∀ x, Ps x ∨ Hs x ∨ w₀ x ∨ Xt x → D.fz x ∧ F.len x = 1
  pe : ∀ x, Ps x → π x % 2 = 0 ∧ ¬ Hs x
  wu : ∀ x, w₀ x → (¬ Ps x ∧ ¬ Hs x) ∧ ∀ x', w₀ x' → x = x'
  wc : ∀ x, w₀ x → (∀ c, F.up x ≠ some (.inl c)) ∧ ∀ i, fok U₁ c₀ (.g i none) → F.up x ≠ some (.inr (D.su i))
  fst : (σc = U₁ ∧ ∃ x, w₀ x) ∨ ((∀ x, ¬ w₀ x) ∧ ∀ i < U₁, x₁ i + 1 < σc ∨ H < x₁ i + σc)
  con : ∀ x c, F.up x = some (.inl c) → D.base x ≠ none ∨ x ∈ Kc none → c = 2*(U₁:ℤ) - σc + 1
  nbh : ∀ x, D.fz x → (Hs x ∨ w₀ x ∨ ∃ y, Hs y ∧ F.up y = some (.inr x)) → ∀ y, F.up y = some (.inr x) ∨ F.up x = some (.inr y) → D.base y ≠ none → ¬ D.lg y
  pn : ∀ x, Ps x → ∀ y, F.up y = some (.inr x) ∨ F.up x = some (.inr y) → D.base y = none
  sm : ∀ x, D.fz x → ¬ Hs x → ¬ w₀ x → 2*(univ.filter fun y => (F.up y = some (.inr x) ∨ F.up x = some (.inr y)) ∧ D.base y ≠ none).card ≤ dz
  tc : ∀ x, D.tl x → (∃ c, F.up x = some (.inl c)) ∨ ∃ y, F.up x = some (.inr y) ∧ (w₀ y ∨ Xt y ∧ π y % 2 = 0)
  cs : ∀ s ∈ Cs, Ps s ∨ Hs s
  csP : ∀ s, Ps s → s ∈ Cs
  kd : ∀ s s' x, x ∈ Kc s → x ∈ Kc s' → s = s'
  kc : ∀ s, ∀ x ∈ Kc s, D.gk U₁ c₀ x ∧ ¬ D.lg x ∧ F.len x = 1 ∧ ∀ y, F.up y = some (.inr x) → D.gk U₁ c₀ y
  ks : ∀ s, ∀ x ∈ Kc (some s), F.up x = some (.inr s)
  k0 : ∀ x ∈ Kc none, (∃ c, F.up x = some (.inl c)) ∨ ∃ y, w₀ y ∧ F.up x = some (.inr y)
  kB : ∀ s ∈ insertNone Cs, Bc ≤ (Kc s).card
  kT : tm ≤ ∑ s ∈ insertNone Cs, (Kc s).card
  nP : (univ.filter Ps).card ≤ nP
  nH : (univ.filter Hs).card ≤ nH
  nX : (univ.filter Xt).card ≤ nX

namespace Dsg.Wk
variable {D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) Empty} {s c₀ m' : ℕ} {ct : ℕ → ℤ} {kB : ℕ}

/-- Frozen packets of single units are as many as the units. -/
theorem fz_card [Fintype X] {Q : X → Prop} (h : ∀ x, Q x → F.len x = 1) : (univ.filter fun θ : D.Fz => Q θ.1.1).card ≤ (univ.filter Q).card :=
  card_le_card_of_injOn (fun θ => θ.1.1) (fun _ hθ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hθ)).2⟩)) fun _ hθ _ hθ' e =>
    Subtype.ext ((pk_one (h _ (mem_filter.1 (mem_coe.1 hθ)).2) rfl).trans ((congrArg (fun x => F.pk x 0) e).trans (pk_one (h _ (mem_filter.1 (mem_coe.1 hθ')).2) rfl).symm))

/-- Two frozen packets of a single unit are equal. -/
theorem fz_uniq {θ θ' : D.Fz} (h : F.len θ.1.1 = 1) (e : θ.1.1 = θ'.1.1) : θ = θ' :=
  Subtype.ext ((pk_one h rfl).trans ((congrArg (fun x => F.pk x 0) e).trans (pk_one (e ▸ h) rfl).symm))

/-- Neighbour packets lie in neighbour units, when the units are different. -/
theorem nbr_up {θ v : F.P} (h : F.Nbr θ v) (hne : θ.1 ≠ v.1) : F.up v.1 = some (.inr θ.1) ∧ v = F.pk v.1 0 ∨ F.up θ.1 = some (.inr v.1) ∧ v = F.lst v.1 := by
  rcases h with (⟨x, k, -, rfl, rfl⟩ | ⟨x, y, h1, rfl, rfl⟩) | (⟨x, k, -, rfl, rfl⟩ | ⟨x, y, h1, rfl, rfl⟩)
  exacts [absurd rfl hne, .inl ⟨h1, rfl⟩, absurd rfl hne, .inr ⟨h1, rfl⟩]

set_option maxHeartbeats 3200000 in
/-- **Hubs, contacts and labels of the frozen units.** -/
theorem hp4 [Fintype X] [Fintype R] [Fintype J₀] (ok : D.Wk kP s c₀ m' ct kB) {jv : F.P → J₀} {sn : Ix → Bool → St} (hj : Nam (D.lay kP s c₀ m') F jv) {q L H N c₁ q₂ X₀ X₂ X₃ Dm y σc I Ic M b' T' oN ℓ Bs dz tm nP nH nX nF NB Sc Bc Kh : ℕ} {x₁ : ℕ → ℕ} {η κu : ℝ} {γ₀ : D.G}
    {π : X → ℕ} {Ps Hs w₀ Xt : X → Prop} {Cs : Finset X} {Kc : Option X → Finset X} (ro : Rol4 D s c₀ σc H x₁ π Ps Hs w₀ Xt Cs Kc nP nH nX dz Bc tm) (hγ₀ : ∀ v, γ₀ = .inl v → ∀ t, v.1.1 ∉ Kc t)
    -- the start
    (hc : 1 ≤ c₀ ∧ c₀+1 ≤ s) (hH : 4*s + 8 ≤ H) (hct : ∀ i < s, (ct i - x₁ i).natAbs + (2*i+2) = H) (hx : ∀ i < s, X₀ ≤ x₁ i ∧ x₁ i + X₀ + 1 ≤ H)
    (gap : ∀ i < s, ∀ j < s, i < j → x₁ i + 2 ≤ x₁ j ∨ x₁ j + 2 ≤ x₁ i) (half : (∀ i < s, 2*x₁ i + 2 ≤ H) ∨ ∀ i < s, H + 2 ≤ 2*x₁ i) (hy : X₀ ≤ y ∧ y + X₀ ≤ H) (hy' : ∀ i, fok s c₀ (.g i none) → y ≠ x₁ i ∧ y ≠ H - x₁ i ∧ y ≠ H - 1 - x₁ i)
    (hxN : ∀ i < s, x₁ i ≤ N ∨ (H ≤ x₁ i + N ∧ x₁ i ≤ H)) (hyN : y ≤ N ∨ H ≤ y + N) (hcon : ∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N)
    -- numbers
    (hX₀ : s + 3 ≤ X₀ ∧ s + 1 ≤ N) (hc₁ : 20*(N+1) ≤ c₁) (hq₂ : X₂ + N + 2 ≤ 8*c₁*q₂) (hsX : 2*s < X₂) (hη : 0 ≤ η) (e1 : 10 ≤ η*X₂) (e2 : 20*((X₂:ℝ) + N) ≤ η/2*((8*c₁ : ℕ)*X₂)) (hX₃ : 2*Dm + N + 1 ≤ X₃) (hDH : 8*Dm + 8*N + 8 ≤ H)
    (hnF : Fintype.card D.Fz ≤ nF) (hDm : 8*c₁*(q₂ + 50*(nF + (2*nH+1)*((2*nP+2)*3^(2*nH)+1)) + 2) + 800*NB ≤ Dm) (hKh : 2*nH + 1 ≤ Kh)
    (hNB : 256*((Kh+1)^4*(2*(2*ℓ)+6+1))*Bs + 768*((Kh+1)^4*(2*(2*ℓ)+6+1))*tm < Bs*(NB+1)) (hSc : 4*(N+1) + 8*c₁*(q₂ + 2*3^(2*nH)) + σc ≤ Sc) (hSB : Sc + 1 ≤ Bc)
    (hI : I + 2*s = H) (hIc : Ic + 2*σc = H) (hσ : s ≤ σc) (hσN : σc ≤ 2*s + 1 + oN) (hHM : 20*M + 2*T' = H) (hT : T' ≤ 3*M) (htm : 2*tm + σc + 4 ≤ M) (hℓ : 0 < ℓ) (hℓb : ℓ ≤ b') (hG : b' + σc ≤ T' + 2*s) (hDT : Dm < T') (hNT : N + 2 < T') (hoT : oN < T')
    (hκ : (Sc:ℝ)/Bc + 4/ℓ ≤ κu) :
    ∃ (q₀ : F.P → ℕ) (eHub : Fin Kh → ℤ) (tg : Fin H → Option (Fin H)) (supOf : Fin H → ℤ) (θ₁ G₁ : ℕ) (cg : Fin H → D.G) (cn : Fin H → ℤ) (o : ℕ) (y₂ : ℕ → ℕ) (Y₀ Y₁ Y₂ Z₂ : Finset ℕ),
      Hp4 D s c₀ m' q L H σc I Ic M b' T' oN ℓ Bs dz (nX + 6*(nP + nH) + 1) tm y X₀ X₂ X₃ κu 2 η jv sn γ₀ ((insertNone Cs).biUnion Kc) q₀ eHub tg supOf θ₁ G₁ cg cn o y₂ Y₀ Y₁ Y₂ Z₂ := by
  -- sides, sites and hubs
  obtain ⟨lw, Z, k₀, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := ok.frz4 (X₂ := X₂) (X₃ := X₃) (Dm := Dm) (hl := s+1) (P := Ps) (Hs := Hs) (w₀ := w₀) (Xt := Xt) kP_ok hc hH hct hx gap half hy hy' hxN hyN hcon ro.par
    (fun x h => ⟨(ro.frz x (.inl h)).2, ro.pe x h⟩) (fun x h => ⟨(ro.frz x (.inr (.inr (.inl h)))).2, (ro.wu x h).1⟩) (fun x x' h h' => (ro.wu x h).2 x' h') (fun x c h => (ro.wc x h).1 c) (fun x i h => (ro.wc x h).2 i) ⟨by omega, by omega, hX₀.2⟩ hc₁ hq₂ hsX hη e1 e2 hX₃ hDH
  have lP : ∀ x, Ps x → F.len x = 1 := fun x h => (ro.frz x (.inl h)).2
  have lH : ∀ x, Hs x → F.len x = 1 := fun x h => (ro.frz x (.inr (.inl h))).2
  have cP : (univ.filter fun θ : D.Fz => Ps θ.1.1).card ≤ nP := (fz_card lP).trans ro.nP
  have cH : (univ.filter fun θ : D.Fz => Hs θ.1.1).card ≤ nH := (fz_card lH).trans ro.nH
  have cX : (univ.filter fun θ : D.Fz => Xt θ.1.1).card ≤ nX := (fz_card fun x h => (ro.frz x (.inr (.inr (.inr h)))).2).trans ro.nX
  have cZ : (univ.filter Z).card ≤ 2*nH := by
    have h1 : univ.filter Z ⊆ (univ.filter fun θ : D.Fz => Hs θ.1.1) ∪ univ.filter fun θ : D.Fz => ∃ ω : D.Fz, Hs ω.1.1 ∧ F.Par θ.1 ω.1 := fun θ h => by
      rcases f6 θ (mem_filter.1 h).2 with h | h
      exacts [mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩), mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)]
    have h2 : (univ.filter fun θ : D.Fz => ∃ ω : D.Fz, Hs ω.1.1 ∧ F.Par θ.1 ω.1).card ≤ (univ.filter fun θ : D.Fz => Hs θ.1.1).card :=
      card_le_card_of_forall_subsingleton (fun θ ω => F.Par θ.1 ω.1) (fun θ h => by obtain ⟨ω, h3, h4⟩ := (mem_filter.1 h).2; exact ⟨ω, mem_filter.2 ⟨mem_univ _, h3⟩, h4⟩) fun ω _ θ h θ' h' => Subtype.ext (UF.par_uniq h.2 h'.2)
    have h3 := card_le_card h1; have h4 := card_union_le (univ.filter fun θ : D.Fz => Hs θ.1.1) (univ.filter fun θ : D.Fz => ∃ ω : D.Fz, Hs ω.1.1 ∧ F.Par θ.1 ω.1); omega
  have om : omZ (fun θ : D.Fz => Ps θ.1.1) Z ≤ (2*nP+2)*3^(2*nH) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) cZ)
  obtain ⟨lb, hlb⟩ : ∃ lb : D.Fz → ℕ, lb = fun θ => 4*(N+1) + 8*c₁*(q₂ + k₀ θ) := ⟨_, rfl⟩
  have lbZ : ∀ θ, Z θ → lb θ ≤ Dm := fun θ h => by
    have h1 := (f9 θ h).2.trans om
    have h2 : 8*c₁*(q₂ + k₀ θ + 1) ≤ 8*c₁*(q₂ + 50*(nF + (2*nH+1)*((2*nP+2)*3^(2*nH)+1)) + 2) := Nat.mul_le_mul_left _ (by nlinarith only [h1])
    have h3 : 8*c₁*(q₂ + k₀ θ + 1) = 8*c₁*(q₂ + k₀ θ) + 8*c₁ := Nat.mul_succ _ _
    have h4 := h2.trans ((Nat.le_add_right _ _).trans hDm)
    rw [h3] at h4
    rw [hlb]; dsimp only
    generalize 8*c₁*(q₂ + k₀ θ) = w at h4 ⊢; clear h2 h3 hDm; omega
  have lb0 : ∀ θ, X₂ + N + 2 ≤ lb θ := fun θ => by
    have h1 := Nat.mul_le_mul_left (8*c₁) (Nat.le_add_right q₂ (k₀ θ)); rw [hlb]; dsimp only; omega
  -- labels of the hubs
  obtain ⟨eHub, a1, a2⟩ : ∃ eHub : Fin Kh → ℤ, (∀ a, eHub a = 2*(s:ℤ) - σc + 1 ∨ ∃ θ, Z θ ∧ eHub a = lb θ) ∧ (∃ a, eHub a = 2*(s:ℤ) - σc + 1) ∧ ∀ θ, Z θ → ∃ a, eHub a = lb θ := by
    obtain ⟨f, h1, h2⟩ := list_of (insert (2*(s:ℤ) - σc + 1) ((univ.filter Z).image fun θ => (lb θ : ℤ))) (insert_nonempty _ _) (k := Kh) ((card_insert_le _ _).trans (by have := card_image_le (s := univ.filter Z) (f := fun θ => (lb θ : ℤ)); omega))
    refine ⟨f, fun a => ?_, h2 _ (mem_insert_self _ _), fun θ h => h2 _ (mem_insert_of_mem (mem_image.2 ⟨θ, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩))⟩
    rcases mem_insert.1 (h1 a) with h | h
    · exact .inl h
    · obtain ⟨θ, h3, h4⟩ := mem_image.1 h; exact .inr ⟨θ, (mem_filter.1 h3).2, h4.symm⟩
  have hr1 : ∀ a, -(oN:ℤ) ≤ eHub a ∧ eHub a < T' := fun a => by
    rcases a1 a with h | ⟨θ, h1, h⟩
    · rw [h]; omega
    · have := lbZ θ h1; rw [h]; omega
  -- sites
  have fzC : ∀ x ∈ Cs, D.fz x ∧ F.len x = 1 := fun x h => ro.frz x ((ro.cs x h).imp id .inl)
  obtain ⟨th, hth⟩ : ∃ th : X → Option D.Fz, ∀ x, (∀ h : D.fz x, th x = some ⟨F.pk x 0, h⟩) := ⟨fun x => if h : D.fz x then some ⟨F.pk x 0, h⟩ else none, fun x h => dif_pos h⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : X → ℕ, ∀ x, ∀ h : D.fz x, kk x = k₀ ⟨F.pk x 0, h⟩ := ⟨fun x => (th x).elim 0 k₀, fun x h => by dsimp only; rw [hth x h]; rfl⟩
  have pz : ∀ x ∈ Cs, ∀ h : D.fz x, Ps x ∨ Z ⟨F.pk x 0, h⟩ := fun x hx h => (ro.cs x hx).imp id fun h1 => f5 ⟨F.pk x 0, h⟩ h1
  obtain ⟨off, hoff⟩ : ∃ off : X → ℕ, off = fun x => 4*(N+1) + 8*c₁*(q₂ + kk x) + σc - 2*s := ⟨_, rfl⟩
  have off1 : ∀ x, (off x : ℤ) = ((4*(N+1) + 8*c₁*(q₂ + kk x) : ℕ) : ℤ) + σc - 2*s ∧ 1 ≤ off x := fun x => by
    have h1 : 8*c₁*q₂ ≤ 8*c₁*(q₂ + kk x) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    rw [hoff]; dsimp only; omega
  have c₁0 : 0 < 8*c₁ := by omega
  have offm : ∀ x x', off x ≤ off x' ↔ kk x ≤ kk x' := fun x x' => by
    have h1 := (off1 x).1; have h2 := (off1 x').1
    constructor
    · intro h
      refine not_lt.1 fun h3 => ?_
      have h4 : 8*c₁*(q₂ + kk x') < 8*c₁*(q₂ + kk x) := mul_lt_mul_of_pos_left (Nat.add_lt_add_left h3 q₂) c₁0
      omega
    · intro h
      have h4 : 8*c₁*(q₂ + kk x) ≤ 8*c₁*(q₂ + kk x') := Nat.mul_le_mul_left _ (by omega)
      omega
  have kki : ∀ x ∈ Cs, ∀ x' ∈ Cs, kk x = kk x' → x = x' := fun x hx x' hx' h => by
    rw [hkk x (fzC x hx).1, hkk x' (fzC x' hx').1] at h
    exact congrArg (fun θ : D.Fz => θ.1.1) (f7 _ _ (pz x hx _) (pz x' hx' _) h)
  have cPC : (univ.filter fun θ : D.Fz => Ps θ.1.1).card = (Cs.filter Ps).card := by
    refine card_nbij (fun θ => θ.1.1) (fun θ h => ?_) (fun θ h θ' _ e => fz_uniq (lP _ (mem_filter.1 (mem_coe.1 h)).2) e) fun x h => ?_
    · have h1 := (mem_filter.1 h).2; exact mem_filter.2 ⟨ro.csP _ h1, h1⟩
    · have h1 := mem_filter.1 (mem_coe.1 h); exact ⟨⟨F.pk x 0, (fzC x h1.1).1⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1.2⟩), rfl⟩
  have rk : ∀ x ∈ Cs, 1 ≤ (Cs.filter fun x' => off x' ≤ off x).card ∧ kk x ≤ 2*3^(2*nH)*(Cs.filter fun x' => off x' ≤ off x).card := fun x hx => by
    refine ⟨card_pos.2 ⟨x, mem_filter.2 ⟨hx, le_rfl⟩⟩, ?_⟩
    have h3 : 1 ≤ 3^(2*nH) := Nat.one_le_pow _ _ (by norm_num)
    have hP1 : ∀ x' ∈ Cs.filter Ps, 1 ≤ kk x' ∧ kk x' ≤ (Cs.filter Ps).card := fun x' h => by
      have h1 := mem_filter.1 h; rw [hkk x' (fzC x' h1.1).1, ← cPC]; exact f8 _ h1.2
    rcases pz x hx (fzC x hx).1 with h | h
    · have h4 := rank_ge (Cs.filter Ps) kk (fun i hi j hj => kki i (mem_filter.1 hi).1 j (mem_filter.1 hj).1) hP1 (hP1 x (mem_filter.2 ⟨hx, h⟩)).2
      have h5 : ((Cs.filter Ps).filter fun i => kk i ≤ kk x).card ≤ (Cs.filter fun x' => off x' ≤ off x).card := card_le_card fun i hi => by
        have h6 := mem_filter.1 hi; exact mem_filter.2 ⟨(mem_filter.1 h6.1).1, (offm i x).2 h6.2⟩
      nlinarith only [h4, h5, h3]
    · have h4 := f9 _ h
      rw [← hkk x (fzC x hx).1, cPC] at h4
      have h5 : (Cs.filter Ps).card + 1 ≤ (Cs.filter fun x' => off x' ≤ off x).card := by
        have h6 : x ∉ Cs.filter Ps := fun h6 => by have := (hP1 x h6).2; omega
        rw [← card_insert_of_not_mem h6]
        refine card_le_card fun i hi => ?_
        rcases mem_insert.1 hi with rfl | hi
        · exact mem_filter.2 ⟨hx, le_rfl⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hi).1, (offm i x).2 (by have := (hP1 i hi).2; omega)⟩
      have h6 : omZ (fun θ : D.Fz => Ps θ.1.1) Z ≤ 2*3^(2*nH)*((Cs.filter Ps).card + 1) := by
        have h7 : omZ (fun θ : D.Fz => Ps θ.1.1) Z ≤ (2*(Cs.filter Ps).card + 2)*3^(2*nH) := by unfold omZ; rw [cPC]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) cZ)
        exact h7.trans_eq (by ring)
      exact h4.2.trans (h6.trans (Nat.mul_le_mul_left _ h5))
  -- the contacts
  obtain ⟨qf, st, cu, q1, q2, q3, q4, q5⟩ := con_sched Cs off (fun x hx x' hx' h => kki x hx x' hx' (le_antisymm ((offm x x').1 h.le) ((offm x' x).1 h.ge))) Kc ro.kd ro.kB hSB le_rfl (fun x _ => (off1 x).2)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := rk x hx
      have h3 := (off1 x).1
      obtain ⟨r, hr⟩ : ∃ r, r = (Cs.filter fun x' => off x' ≤ off x).card := ⟨_, rfl⟩
      rw [← hr] at h1 h2 ⊢
      have h4 : off x ≤ 4*(N+1) + 8*c₁*(q₂ + kk x) + σc := by omega
      have h5 : 8*c₁*(q₂ + kk x) ≤ 8*c₁*((q₂ + 2*3^(2*nH))*r) := Nat.mul_le_mul_left _ (by nlinarith only [h1, h2])
      have h6 := Nat.mul_le_mul_right r hSc
      have h7 : 4*(N+1) + σc ≤ (4*(N+1) + σc)*r := Nat.le_mul_of_pos_right _ h1
      have h8 : (4*(N+1) + 8*c₁*(q₂ + 2*3^(2*nH)) + σc)*r = (4*(N+1) + σc)*r + 8*c₁*((q₂ + 2*3^(2*nH))*r) := by ring
      omega) ro.kT
  have Bc0 : (0:ℝ) < Bc := by exact_mod_cast (by omega : 0 < Bc)
  obtain ⟨tg, s1, s2, s3, s4, s5, s6⟩ := site_sched (κ := (Sc:ℝ)/Bc) hI hIc hσ hHM hT htm q1 q2 (by positivity) q3 hℓ hℓb hG eHub fun a => .inr (by have := hr1 a; omega)
  have s2' : ∀ d z, tg d = some z → ∃ t, 1 ≤ t ∧ t < tm ∧ σc + (Ic-1) - z.1 = t ∧ z.1 = σc + (Ic-1-t) ∧ (z.1:ℤ) = 2*(s:ℤ) - σc + qf t + d.1 := fun d z h => by
    obtain ⟨t, h1, h2, h3, h4, -, h5⟩ := s2 d z h
    exact ⟨t, h1, h2, by omega, h3, h5⟩
  -- bad labels
  have hNt : (univ.filter fun y₀ : Fin H => ∃ d, tg d = some y₀).card ≤ tm := by
    refine (card_le_card_of_injOn (fun z : Fin H => σc + (Ic-1) - z.1) (t := range tm) (fun z hz => ?_) fun z hz z' hz' e => ?_).trans_eq (card_range _)
    · obtain ⟨d, h⟩ := (mem_filter.1 (mem_coe.1 hz)).2; obtain ⟨t, -, h2, h3, -⟩ := s2' d z h
      exact mem_coe.2 (mem_range.2 (by dsimp only; omega))
    · obtain ⟨d, h⟩ := (mem_filter.1 (mem_coe.1 hz)).2; obtain ⟨t, -, -, h3, h4, -⟩ := s2' d z h
      obtain ⟨d', h'⟩ := (mem_filter.1 (mem_coe.1 hz')).2; obtain ⟨t', -, -, h3', h4', -⟩ := s2' d' z' h'
      have e : σc + (Ic-1) - z.1 = σc + (Ic-1) - z'.1 := e
      obtain rfl : t = t' := by omega
      exact Fin.ext (h4.trans h4'.symm)
  obtain ⟨BadL, l1, l2⟩ := good_lab (Bs := Bs) (N := 2*(2*ℓ)+6) (L := Dm) (eHub := eHub) (supOf := fun z => 2*(s:ℤ) - σc + qf (σc + (Ic-1) - z.1)) s1 hNt
  obtain ⟨BadH, l3, l4⟩ := good_lab_high (Bs := Bs) (N := 2*(2*ℓ)+6) (L := Dm) (eHub := eHub) (supOf := fun z => 2*(s:ℤ) - σc + qf (σc + (Ic-1) - z.1)) s1 hNt
  have bad : ∀ {x : ℕ}, Bs*x ≤ 256*((Kh+1)^4*(2*(2*ℓ)+6+1))*Bs + 768*((Kh+1)^4*(2*(2*ℓ)+6+1))*tm → x ≤ NB := fun {x} h => Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_left (h.trans_lt hNB) (Nat.zero_le _))
  -- labels of the other frozen units
  obtain ⟨q₀, o, Y₀, Y₁, Y₂, Z₂, y₂, dd, g1, g2, g3, g4, g5, g6, g7, g8⟩ := f10 BadL BadH (by
    have h1 := bad l2; have h2 := bad l4
    have h3 : 8*c₁*(q₂ + 50*(Fintype.card D.Fz + ((univ.filter Z).card + 1)*(omZ (fun θ : D.Fz => Ps θ.1.1) Z + 1)) + 2) ≤ 8*c₁*(q₂ + 50*(nF + (2*nH+1)*((2*nP+2)*3^(2*nH)+1)) + 2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add hnF (Nat.mul_le_mul (by omega) (by omega)))) _) _)
    omega)
  have qZ : ∀ θ : D.Fz, Ps θ.1.1 ∨ Z θ → q₀ θ.1 = lb θ := fun θ h => by
    obtain ⟨h1, -, -, h2, -⟩ := g8 θ
    have h3 : lw θ := h.elim (fun h => (f2 θ h).1) fun h => (f3 θ h).1
    have h4 : (q₀ θ.1 : ℤ) = dd θ := by rw [h1]; unfold cenF; exact if_pos h3
    rw [hlb]; dsimp only; rw [← h2 h]; exact_mod_cast h4
  have qw : ∀ θ : D.Fz, w₀ θ.1.1 → q₀ θ.1 = s + 1 := fun θ h => by
    obtain ⟨h1, -, h2, -⟩ := g8 θ
    have h4 : (q₀ θ.1 : ℤ) = dd θ := by rw [h1]; unfold cenF; exact if_pos (f4 θ h)
    rw [← h2 h]; exact_mod_cast h4
  have σw : (∃ x, w₀ x) → σc = s := fun ⟨x, h⟩ => ro.fst.elim (fun h1 => h1.1) fun h1 => absurd h (h1.1 x)
  -- hubs
  obtain ⟨Hub, hHub⟩ : ∃ Hub : D.Fz → Prop, Hub = fun θ => Z θ ∨ w₀ θ.1.1 := ⟨_, rfl⟩
  have hubE : ∀ θ, Hub θ → ∃ a, eHub a = q₀ θ.1 := fun θ h => by
    rw [hHub] at h
    rcases h with h | h
    · obtain ⟨a, h1⟩ := a2.2 θ h; exact ⟨a, by rw [h1, qZ θ (.inr h)]⟩
    · obtain ⟨a, h1⟩ := a2.1; exact ⟨a, by rw [h1, qw θ h, σw ⟨_, h⟩]; push_cast; ring⟩
  have mS : ∀ θ : D.Fz, θ.1 ∈ (univ.filter fun v : F.P => (D.lay kP s c₀ m').st v = .z) := fun θ => mem_filter.2 ⟨mem_univ _, ok.st_z.2 (.inr ⟨.inl ⟨θ.1, (ok.fz1 _ θ.2).1⟩, θ.2, .inl rfl⟩)⟩
  have qi : ∀ θ θ' : D.Fz, q₀ θ.1 = q₀ θ'.1 → θ = θ' := fun θ θ' h => Subtype.ext (g1.part.inj (mem_coe.2 (mS θ)) (mem_coe.2 (mS θ')) h)
  have ml : ∀ u v c, F.Nbr u v → (D.lay kP s c₀ m').st u = .z → (D.lay kP s c₀ m').st v = .m c → D.fz u.1 := by
    obtain ⟨rkF, upF, lwF, fr⟩ := Dsg.lfr ok kP_ok (N := N) (by omega : 2*N < H) hcon hxN
    intro u v c h1 h2 h3
    obtain ⟨i, h4⟩ := fr.ml u v c h1 h2 h3
    rw [h4]; exact i.2
  have ne : ∀ (θ : D.Fz) (v : F.P), D.base v.1 ≠ none → θ.1.1 ≠ v.1 := fun θ v h e => h (e ▸ (ok.fz1 _ θ.2).2.1)
  have hubS : ∀ θ, Hub θ → ∀ v, F.Nbr θ.1 v → D.base v.1 ≠ none → ¬ D.lg v.1 := fun θ h v h1 h2 => by
    refine ro.nbh θ.1.1 θ.2 ?_ v.1 ((nbr_up h1 (ne θ v h2)).imp And.left And.left) h2
    rw [hHub] at h
    rcases h with h | h
    · rcases f6 θ h with h3 | ⟨ω, h3, h4⟩
      · exact .inl h3
      · refine .inr (.inr ⟨ω.1.1, h3, ?_⟩)
        rcases h4 with ⟨x, k, h5, h6, h7⟩ | ⟨x, y, h5, h6, h7⟩
        · have h8 := lH _ h3; rw [show ω.1.1 = x from congrArg Sigma.fst h7] at h8; omega
        · rw [show ω.1.1 = y from congrArg Sigma.fst h7, show θ.1.1 = x from congrArg Sigma.fst h6]; exact h5
    · exact .inr (.inl h)
  have low : ∀ θ : D.Fz, lw θ → q₀ θ.1 = dd θ := fun θ h => by have h1 := (g8 θ).1; unfold cenF at h1; rw [if_pos h] at h1; exact_mod_cast h1
  -- a label outside the list
  have cxo : ∀ ρ i e, cxD D kP s c₀ m' q L jv sn q₀ ρ i = some e → (∀ a, e ≠ eHub a) → ∃ θ : D.Fz, ¬ Hub θ ∧ ¬ Ps θ.1.1 ∧ (q₀ θ.1 : ℤ) = e := fun ρ i e h h1 => by
    obtain ⟨v, h2, -, h3⟩ := cx_some ml h
    have h4 : D.base v.1 = some ρ := ok.lok.base_m h2
    have h5 : D.base v.1 ≠ none := by rw [h4]; exact Option.some_ne_none _
    rcases h3 with ⟨x, h3, h6⟩ | ⟨θ, h3, h6⟩
    · obtain ⟨a, h7⟩ := a2.1
      exact absurd ((ro.con x e h6 (.inl (by rw [h3] at h5; exact h5))).trans h7.symm) (h1 a)
    · refine ⟨θ, fun h7 => ?_, fun h7 => h5 (ro.pn _ h7 v.1 ((nbr_up h3 (ne θ v h5)).imp And.left And.left)), h6⟩
      obtain ⟨a, h8⟩ := hubE θ h7; exact h1 a (h6.symm.trans h8.symm)
  have hubN : ∀ θ, ¬ Hub θ → ¬ Z θ ∧ ¬ w₀ θ.1.1 := fun θ h => by rw [hHub] at h; exact not_or.1 h
  -- the contact of a tie
  obtain ⟨cg, hcg⟩ : ∃ cg : Fin H → D.G, ∀ z : Fin H, ∀ h : ¬ D.lg (cu (σc + (Ic-1) - z.1)), cg z = .inl ⟨F.pk (cu (σc + (Ic-1) - z.1)) 0, h⟩ :=
    ⟨fun z => if h : ¬ D.lg (cu (σc + (Ic-1) - z.1)) then .inl ⟨F.pk (cu (σc + (Ic-1) - z.1)) 0, h⟩ else γ₀, fun z h => dif_pos h⟩
  have cgt : ∀ d z, tg d = some z → ∃ t < tm, ∃ h : ¬ D.lg (cu t), cg z = .inl ⟨F.pk (cu t) 0, h⟩ ∧ σc + (Ic-1) - z.1 = t ∧ z.1 = σc + (Ic-1-t) ∧ cu t ∈ Kc (st t) ∧ st t ∈ insertNone Cs ∧ qf t = (st t).elim 1 off := fun d z h => by
    obtain ⟨t, h1, h2, h3, h4, -⟩ := s2' d z h
    obtain ⟨h5, h6, h7⟩ := q4 t h2
    have h8 := (ro.kc _ _ h6).2.1
    exact ⟨t, h2, h8, by have h9 := hcg z (by rw [h3]; exact h8); subst h3; exact h9, h3, h4, h6, h5, h7⟩
  refine ⟨q₀, eHub, tg, fun z => 2*(s:ℤ) - σc + qf (σc + (Ic-1) - z.1), H/2 + 2*T' + 6, tm + σc, cg, fun z => 2*(s:ℤ) - σc + qf (σc + (Ic-1) - z.1), o, y₂, Y₀, Y₁, Y₂, Z₂, ?_⟩
  exact
    { r1 := fun a => .inr (hr1 a)
      r2 := fun ρ i e h h1 => by
        obtain ⟨θ, h2, h3, rfl⟩ := cxo ρ i e h h1
        obtain ⟨h4, h5, -, -, -, -, h6⟩ := g8 θ
        have h7 := h6 (hubN θ h2).2
        rw [h4]; unfold cenF; split_ifs <;> omega
      r3 := fun v ρ a h h1 => by
        refine ok.cx_ctr ml hj (Hub := fun θ => ∃ a, eHub a = q₀ θ.1) (fun θ h2 => ?_) h h1 fun θ h2 => ⟨a, h2.symm⟩
        obtain ⟨a, h2⟩ := h2
        rcases a1 a with h3 | ⟨θ', h3, h4⟩
        · by_cases h5 : ∃ x, w₀ x
          · obtain ⟨x, h5⟩ := h5
            have h6 := ro.frz x (.inr (.inr (.inl h5)))
            have h7 : θ = ⟨F.pk x 0, h6.1⟩ := qi _ _ (by
              have h8 := qw ⟨F.pk x 0, h6.1⟩ h5
              rw [h8]; rw [h2, σw ⟨x, h5⟩] at h3; omega)
            exact hubS θ (by rw [hHub, h7]; exact .inr h5)
          · exfalso
            rcases ro.fst with ⟨-, h6⟩ | ⟨-, h6⟩
            · exact h5 h6
            · obtain ⟨h7, h8, -, -, -, -, h9⟩ := g8 θ
              have h10 := h9 fun h => h5 ⟨_, h⟩
              rw [h2] at h3
              have : lw θ ∨ ¬ lw θ := em _
              unfold cenF at h7; split_ifs at h7 <;> omega
        · have h5 : θ = θ' := qi _ _ (by rw [qZ θ' (.inr h3)]; exact_mod_cast h2.symm.trans h4)
          exact hubS θ (by rw [hHub, h5]; exact .inl h3)
      r5 := fun x ρ hx h => ok.cx_tl ml hj (fun x hx => by
        rcases ro.tc x hx with ⟨c, h1⟩ | ⟨y, h1, h2⟩
        · refine .inl ⟨c, h1, ?_⟩
          rw [ro.con x c h1 (.inl (ok.tl1 x hx).2.1)]; omega
        · have h3 := ro.frz y (.inr (.inr (h2.imp id And.left)))
          refine .inr ⟨⟨F.pk y 0, h3.1⟩, h1, h3.2, ?_⟩
          rcases h2 with h2 | ⟨h2, h4⟩
          · rw [qw ⟨F.pk y 0, h3.1⟩ h2]; push_cast; omega
          · have h5 : lw ⟨F.pk y 0, h3.1⟩ := f1 _ h2 (by show (π y + min 0 (F.len y - 1)) % 2 = 0; rw [Nat.zero_min]; exact h4)
            rw [low _ h5]; have := (g8 ⟨F.pk y 0, h3.1⟩).2.1; omega) hx h
      r6 := fun e h1 => by
        by_cases h : ∃ θ : D.Fz, (q₀ θ.1 : ℤ) = e
        · refine cx_cnt ml (Hub := Hub) (fun θ h2 => ?_) (fun x h2 => ?_) (fun θ h2 h3 => ?_) qi fun v ρ h => ok.lok.base_m h
          · obtain ⟨h3, h4⟩ := hubN θ h2
            have h5 := ro.sm θ.1.1 θ.2 (fun h => h3 (f5 θ h)) h4
            refine le_trans ?_ h5
            rw [two_mul, ← card_disjSum]
            refine card_le_card_of_injOn (fun v : F.P => if v = F.pk v.1 0 then .inl v.1 else .inr v.1) (fun v hv => ?_) fun v hv v' hv' e => ?_
            · obtain ⟨⟨c, h6⟩, h7⟩ := (mem_filter.1 (mem_coe.1 hv)).2
              have h8 : D.base v.1 = some c := ok.lok.base_m h6
              have h8 : D.base v.1 ≠ none := by rw [h8]; exact Option.some_ne_none _
              have h9 : v.1 ∈ univ.filter fun y => (F.up y = some (.inr θ.1.1) ∨ F.up θ.1.1 = some (.inr y)) ∧ D.base y ≠ none := mem_filter.2 ⟨mem_univ _, (nbr_up h7 (ne θ v h8)).imp And.left And.left, h8⟩
              dsimp only; split_ifs
              · exact mem_coe.2 (inl_mem_disjSum.2 h9)
              · exact mem_coe.2 (inr_mem_disjSum.2 h9)
            · have end' : ∀ v : F.P, v ∈ (univ.filter fun v => (∃ c, (D.lay kP s c₀ m').st v = .m c) ∧ F.Nbr θ.1 v) → v = F.pk v.1 0 ∨ v = F.lst v.1 := fun v hv => by
                obtain ⟨⟨c, h6⟩, h7⟩ := (mem_filter.1 hv).2
                have h8 : D.base v.1 = some c := ok.lok.base_m h6
                exact ok.nbr_end h7 (by rw [h8]; exact Option.some_ne_none _)
              dsimp only at e
              split_ifs at e with h6 h7 h7
              · rw [h6, h7, Sum.inl.inj e]
              · rw [(end' v (mem_coe.1 hv)).resolve_left h6, (end' v' (mem_coe.1 hv')).resolve_left h7, Sum.inr.inj e]
          · by_contra h3
            obtain ⟨a, h4⟩ := a2.1
            exact h1 a ((ro.con x e h2 (.inl h3)).trans h4.symm)
          · obtain ⟨a, h4⟩ := hubE θ h3; exact h1 a (h2.symm.trans h4.symm)
        · refine cx_cnt ml (Hub := fun _ => True) (fun θ h2 => absurd trivial h2) (fun x h2 => ?_) (fun θ h2 => absurd ⟨θ, h2⟩ h) qi fun v ρ h => ok.lok.base_m h
          by_contra h3
          obtain ⟨a, h4⟩ := a2.1
          exact h1 a ((ro.con x e h2 (.inl h3)).trans h4.symm)
      t1 := s1
      t2 := fun d z h => by obtain ⟨t, -, -, h1, h2, h3, -⟩ := s2 d z h; exact ⟨t, h1, h2, h3⟩
      t3 := s3
      t4 := s5
      t5 := fun lo hi h1 h2 => (s6 lo hi h1 h2).trans (by gcongr)
      t6 := s4
      t7 := fun ρ i e h h1 => by
        obtain ⟨θ, h2, h3, h4⟩ := cxo ρ i e h h1
        obtain ⟨h5, h6, -, -, h7, h8, -⟩ := g8 θ
        rw [← h4, h5]; unfold cenF
        split_ifs with h9
        · exact l1 _ h6 (h7 (hubN θ h2).2 (not_or.2 ⟨h3, (hubN θ h2).1⟩) h9)
        · exact l3 _ h6 (h8 h9)
      c1 := fun d d' z z' h h' e => by
        obtain ⟨t, h1, h2, h3, -, h4, -⟩ := cgt d z h
        obtain ⟨t', h1', h2', h3', -, h4', -⟩ := cgt d' z' h'
        rw [h3, h3'] at e
        have h5 : cu t = cu t' := congrArg (fun v : {v : F.P // ¬ D.lg v.1} => v.1.1) (Sum.inl.inj e)
        obtain rfl := q5 t h1 t' h1' h5
        exact Fin.ext (h4.trans h4'.symm)
      c2 := fun d z h e => by
        obtain ⟨t, h1, h2, h3, -, -, h4, -⟩ := cgt d z h
        exact hγ₀ _ (e.symm.trans h3) _ h4
      c3 := fun d z h => by
        obtain ⟨t, -, -, h1, -, h2⟩ := s2' d z h
        refine ⟨by rw [h1]; exact h2, by have := s3 d z h; omega⟩
      c4 := fun d z h => by
        obtain ⟨t, h1, h2, h3, h4, -, h5, h6, h7⟩ := cgt d z h
        obtain ⟨k1, k2, k3, k4⟩ := ro.kc _ _ h5
        refine ⟨cu t, by rw [h3]; rfl, k3, ok.st_gs k1 k2 (F.pos _), ?_, fun y h => ok.st_g0 (k4 y h) fun h8 => by have := (F.top _).2 h8; rw [h] at this; cases this⟩
        dsimp only; rw [h4]
        rcases h8 : st t with _ | x
        · rw [h8] at h5 h7
          have h7 : qf t = 1 := h7
          rcases ro.k0 _ h5 with ⟨c, h9⟩ | ⟨y, h9, h10⟩
          · refine .inl ?_
            rw [h9, ro.con _ c h9 (.inr h5), h7]; push_cast; rfl
          · have h11 := ro.frz y (.inr (.inr (.inl h9)))
            have h12 : F.lst y = F.pk y 0 := by unfold UF.lst; rw [h11.2]
            refine .inr ⟨y, h10, by rw [h12]; exact mS ⟨F.pk y 0, h11.1⟩, ?_⟩
            rw [h12, qw ⟨F.pk y 0, h11.1⟩ h9, h7, σw ⟨y, h9⟩]; push_cast; ring
        · rw [h8] at h5 h6 h7
          have h7 : qf t = off x := h7
          have h9 := some_mem_insertNone.1 h6
          have h11 := fzC x h9
          have h12 : F.lst x = F.pk x 0 := by unfold UF.lst; rw [h11.2]
          refine .inr ⟨x, ro.ks x _ h5, by rw [h12]; exact mS ⟨F.pk x 0, h11.1⟩, ?_⟩
          rw [h12, qZ ⟨F.pk x 0, h11.1⟩ (pz x h9 _), h7, (off1 x).1, hlb]; dsimp only; rw [hkk x h11.1]; ring
      c5 := fun d z h => by
        obtain ⟨t, -, h2, h3, -, -, h5, h6, -⟩ := cgt d z h
        exact ⟨_, h3, mem_biUnion.2 ⟨_, h6, h5⟩⟩
      fst := g1
      y1 := g2
      y1s := by
        rcases ro.fst with h | ⟨h, h1⟩
        · exact .inl h.1
        · refine .inr fun w hw => ?_
          obtain ⟨i, h2, h3⟩ := g3 (fun θ => h _) w hw
          have h4 := h1 i h2; have h5 := hx i h2; omega
      y2 := g4
      z2 := g5.trans (by omega)
      tip := g6
      mir := g7 }

end Dsg.Wk
end LargeTrees.LongChains
