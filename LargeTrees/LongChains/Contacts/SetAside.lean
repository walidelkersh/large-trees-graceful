import LargeTrees.LongChains.Contacts.NeighbourLabels
import LargeTrees.LongChains.Tree.UnitPacketForest

/-!
# Class 4: contacts are gadgets that are set aside

A layout gives every contact its own gadget, whose sides are the packets reserved for it. The labelling step treats the gadgets outside the set `Cn` of contacts as gadgets, and centres and sides of contacts as special packets (`hubC`).
**`Roles.sub`**: the roles stay valid; **`Roles.rsv`**, **`con_tree`**: the conditions `RsvT`, `ConTree` on contacts follow.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 I Γ : Type} [Fintype V] [Fintype 𝓛] {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop} {Cn : Γ → Prop} {H : ℕ}

/-- Special packets: `hub`, and the packets of the contacts. -/
def hubC (ctr : Γ → V) (sd : Γ → Bool → V) (hub : V → Prop) (Cn : Γ → Prop) (v : V) : Prop := hub v ∨ ∃ γ, Cn γ ∧ (ctr γ = v ∨ ∃ σ, sd γ σ = v)

omit [Fintype V] in
theorem pln_sub {v : V} : Pln (fun γ : {γ // ¬ Cn γ} => ctr γ.1) (fun γ => sd γ.1) (hubC ctr sd hub Cn) v ↔ Pln ctr sd hub v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun γ e => ?_, fun γ σ e => ?_, fun h => h3 (.inl h)⟩ <;> by_cases h : Cn γ
    exacts [h3 (.inr ⟨γ, h, .inl e⟩), h1 ⟨γ, h⟩ e, h3 (.inr ⟨γ, h, .inr ⟨σ, e⟩⟩), h2 ⟨γ, h⟩ σ e]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun γ => h1 γ.1, fun γ => h2 γ.1, ?_⟩
    rintro (h | ⟨γ, -, h | ⟨σ, h⟩⟩)
    exacts [h3 h, h1 γ h, h2 γ σ h]

omit [Fintype V] in
theorem Gads.sub (ga : Gads ctr sd) (Cn : Γ → Prop) : Gads (fun γ : {γ // ¬ Cn γ} => ctr γ.1) (fun γ => sd γ.1) :=
  ⟨fun _ _ h => Subtype.ext (ga.inj h), fun γ σ γ' σ' h => (ga.sinj γ.1 σ γ'.1 σ' h).imp Subtype.ext id, fun γ γ' => ga.cs γ.1 γ'.1⟩

/-- Link of a unit that hangs on a constant. -/
theorem UF.lk_inl {X : Type} {F : UF X} {x : X} {c : ℤ} (h : F.up x = some (.inl c)) : ∃ l, F.la l = .inl c ∧ F.lb l = F.pk x 0 := by
  refine ⟨⟨F.pk x 0, fun h1 => ?_⟩, ?_, rfl⟩
  · rw [(F.top x).2 (congrArg Sigma.fst h1)] at h; cases h
  show (if (F.pk x 0).2.1 = 0 then (match F.up x with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0 : ℤ ⊕ F.P) else _) = _
  rw [UF.pk_snd (F.pos _), if_pos rfl, h]

section
variable {𝓡 : Type} {J Req : 𝓡 → Type} {f : ∀ ρ, Req ρ → Rq (J ρ)} {pv : ∀ ρ, J ρ → Option Bool → V} {S₀ : Finset V} {v : ℕ → Bool → V} {e : ℕ → 𝓛} {m : ℕ} {u : I → Fin 8 → V} {ow : I → 𝓡} {γ₀ : Γ} {B : ℕ} {pt : V → Option (Prt 𝓡)}

omit [Fintype V] in
/-- **Roles without the contacts.** -/
theorem Roles.sub (R : Roles a b f pv S₀ v e m ctr sd hub u ow γ₀ B pt) (h0 : ¬ Cn γ₀) :
    Roles a b f pv S₀ v e m (fun γ : {γ // ¬ Cn γ} => ctr γ.1) (fun γ => sd γ.1) (hubC ctr sd hub Cn) u ow ⟨γ₀, h0⟩ B pt where
  z := R.z
  row := R.row
  res := R.res
  vi := R.vi
  sep := R.sep
  he := R.he
  hl := R.hl
  ct := R.ct
  gp γ := R.gp γ.1
  gv γ := R.gv γ.1
  gr γ := R.gr γ.1
  sid γ σ l := by simp only [pln_sub]; exact R.sid γ.1 σ l
  one w h := R.one w (h.imp pln_sub.1 fun ⟨γ, σ, h⟩ => ⟨γ.1, σ, h⟩)
  kid := R.kid
  g₀ := R.g₀
  leaf := R.leaf
  par := by obtain ⟨l, p, h1, h2, h3, h4⟩ := R.par; exact ⟨l, p, h1, h2, fun h => h3 (pln_sub.1 h), fun γ => h4 γ.1⟩
  inL i j := ⟨pln_sub.2 (R.inL i j).1, (R.inL i j).2⟩
  hE := R.hE

variable {tg : Fin H → Option (Fin H)} {cg : Fin H → Γ}

omit [Fintype V] in
/-- **Sides of a contact are reserved packets.** -/
theorem Roles.rsv (R : Roles a b f pv S₀ v e m ctr sd hub u ow γ₀ B pt) (ga : Gads ctr sd) (hc : ∀ d z, tg d = some z → Cn (cg z))
    (inj : ∀ d d' z z', tg d = some z → tg d' = some z' → cg z = cg z' → z = z') (hp : ∀ d z, tg d = some z → pt (ctr (cg z)) = none) :
    RsvT a b (fun γ : {γ // ¬ Cn γ} => ctr γ.1) (fun γ => sd γ.1) (hubC ctr sd hub Cn) pt tg (fun z => ctr (cg z)) fun z => sd (cg z) where
  inj d d' z z' σ σ' h h' e := by
    obtain ⟨h1, h2⟩ := ga.sinj _ _ _ _ e; exact ⟨inj _ _ _ _ h h' h1, h2⟩
  nh d d' z z' σ _ _ e := ga.cs _ _ _ e.symm
  rsd d z σ h := by
    have h1 : pt (sd (cg z) σ) = none := (R.gp _ _).trans (hp d z h)
    refine ⟨h1, fun h2 => (pln_sub.1 h2).2.1 _ σ rfl, fun γ => ga.cs _ _ _, fun γ σ' e => γ.2 ((ga.sinj _ _ _ _ e).1 ▸ hc d z h), fun l h2 => ?_, fun l h2 => ?_, R.one _ (.inr ⟨_, σ, rfl⟩)⟩
    · obtain ⟨p, h3, h4, h5⟩ := (R.sid _ _ l).1 h2
      exact ⟨p, h3, pln_sub.2 h4, by_contra fun h6 => h6 ((h5 h6).trans h1)⟩
    · obtain ⟨h4, h5⟩ := (R.sid _ _ l).2 h2
      exact ⟨pln_sub.2 h4, by_contra fun h6 => h6 ((h5 h6).trans h1)⟩

omit [Fintype V] in
omit [Fintype 𝓛] in
/-- **Contacts hang on labelled packets or on constants.** -/
theorem con_tree [Nonempty 𝓛] {q₀ : V → ℕ} {cn : Fin H → ℤ} (bi : Function.Injective b) (ga : Gads ctr sd) (hc : ∀ d z, tg d = some z → Cn (cg z))
    (inj : ∀ d d' z z', tg d = some z → tg d' = some z' → cg z = cg z' → z = z') (hp : ∀ d z, tg d = some z → pt (ctr (cg z)) = none)
    (lk : ∀ d z, tg d = some z → ∃ l, b l = ctr (cg z) ∧ (a l = .inl (cn z) ∨ ∃ w ∈ S₀, a l = .inr w ∧ (q₀ w : ℤ) = cn z)) (kid : ∀ d z, tg d = some z → ∀ l, a l = .inr (ctr (cg z)) → pt (b l) = none)
    (val : ∀ d z, tg d = some z → (z.1 : ℤ) = cn z + d.1 ∧ 0 < d.1) :
    ∃ lc, ConTree a b S₀ q₀ tg (fun γ : {γ // ¬ Cn γ} => ctr γ.1) (fun γ => sd γ.1) (hubC ctr sd hub Cn) pt (fun z => ctr (cg z)) lc cn := by
  have h1 : ∀ z, ∃ l, ∀ d, tg d = some z → b l = ctr (cg z) ∧ (a l = .inl (cn z) ∨ ∃ w ∈ S₀, a l = .inr w ∧ (q₀ w : ℤ) = cn z) := fun z => by
    by_cases h : ∃ d, tg d = some z
    · obtain ⟨d, h⟩ := h; obtain ⟨l, h1⟩ := lk d z h; exact ⟨l, fun _ _ => h1⟩
    · exact ⟨Classical.arbitrary _, fun d h1 => absurd ⟨d, h1⟩ h⟩
  choose lc h1 using h1
  exact ⟨lc,
    { inj := fun z z' d d' h h' e => inj _ _ _ _ h h' (ga.inj e)
      non := fun z d => hp d z
      lnk := fun z d h => ⟨(h1 z d h).2, (h1 z d h).1⟩
      sole := fun z d h l e => bi (e.trans (h1 z d h).1.symm)
      kid := fun z d => kid d z
      val := fun z d => val d z
      npl := fun z d _ h => (pln_sub.1 h).1 _ rfl
      ngc := fun z d γ h e => γ.2 (ga.inj e ▸ hc d z h)
      ngs := fun z d γ σ _ e => ga.cs _ _ _ e.symm }⟩
end
end LargeTrees.LongChains
