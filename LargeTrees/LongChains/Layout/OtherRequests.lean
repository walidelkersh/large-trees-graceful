import LargeTrees.LongChains.Hubs.AllFamilies

/-!
# Class 4: another list of requests for the same rows

`RqLe f lk f' lk'`: every request of `f` occurs in `f'`, with the same link. **`RowPk.tr`**, **`Roles.tr`**: packing and roles carry over if this holds in both directions.
`shpT`: the shapes `shpH` (big hubs `gb`, other links `fx`) with the variables of `shpS`; **`shp_le`**, **`shp_ge`**: they ask for the same as `shpS` with all links `cx` in one list. So the packing of Class 3 (`shp_pk`, `Lay.roles`) serves Class 4.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

section tr
variable {V 𝓛 𝓡 : Type} {J Req Req' : 𝓡 → Type} {f : ∀ ρ, Req ρ → Rq (J ρ)} {lk : ∀ ρ, Req ρ → 𝓛} {f' : ∀ ρ, Req' ρ → Rq (J ρ)} {lk' : ∀ ρ, Req' ρ → 𝓛}

/-- Every request of `f` occurs in `f'`, with the same link unless it asks for a label. -/
def RqLe (f : ∀ ρ, Req ρ → Rq (J ρ)) (lk : ∀ ρ, Req ρ → 𝓛) (f' : ∀ ρ, Req' ρ → Rq (J ρ)) (lk' : ∀ ρ, Req' ρ → 𝓛) : Prop :=
  ∀ ρ r, f ρ r = .no ∨ ∃ r', f' ρ r' = f ρ r ∧ ((∃ c i, f ρ r = .lab c i) ∨ lk' ρ r' = lk ρ r)

theorem RqLe.lab (h : RqLe f lk f' lk') {ρ r c i} (e : f ρ r = .lab c i) : ∃ r', f' ρ r' = .lab c i := by
  rcases h ρ r with h1 | ⟨r', h1, -⟩
  · rw [e] at h1; cases h1
  · exact ⟨r', h1.trans e⟩

theorem RqLe.act (h : RqLe f lk f' lk') {ρ i σ} (g : Act (f ρ) i σ) : Act (f' ρ) i σ := by
  cases σ with
  | none => obtain ⟨r, c, h1⟩ := g; obtain ⟨r', h2⟩ := h.lab h1; exact ⟨r', c, h2⟩
  | some _ => obtain ⟨r, h1⟩ := g; exact h.lab h1

theorem RqLe.link (h : RqLe f lk f' lk') {ρ r} (h0 : f ρ r ≠ .no) (h1 : ∀ c i, f ρ r ≠ .lab c i) : ∃ r', f' ρ r' = f ρ r ∧ lk' ρ r' = lk ρ r := by
  rcases h ρ r with h2 | ⟨r', h2, ⟨c, i, h3⟩ | h3⟩
  exacts [absurd h2 h0, absurd h3 (h1 c i), ⟨r', h2, h3⟩]

/-- **The packing carries over.** -/
theorem RowPk.tr {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {pv : ∀ ρ, J ρ → Option Bool → V} (pk : RowPk a b f pv lk) (h : RqLe f lk f' lk') (h' : RqLe f' lk' f lk) : RowPk a b f' pv lk' where
  inj ρ ρ' i i' σ σ' h1 h2 := pk.inj _ _ _ _ _ _ (h'.act h1) (h'.act h2)
  ct l c ρ i σ h1 h2 h3 := by
    obtain ⟨ρ₀, q, i₀, σ₀, h4, h5⟩ := pk.ct l c ρ i σ h1 (h'.act h2) h3
    obtain ⟨r', h6, h7⟩ := h.link (ρ := ρ₀) (r := q) (by rw [h4]; simp) (by rw [h4]; simp)
    exact ⟨ρ₀, r', i₀, σ₀, h6.trans h4, h5.trans h7.symm⟩
  fix ρ q i σ c h1 := by
    obtain ⟨r, h6, h7⟩ := h'.link (ρ := ρ) (r := q) (by rw [h1]; simp) (by rw [h1]; simp)
    obtain ⟨k1, k2⟩ := pk.fix ρ r i σ c (h6.trans h1)
    rw [h7] at k2; exact ⟨h.act k1, k2⟩
  real ρ q i j σ τ h1 := by
    obtain ⟨r, h6, h7⟩ := h'.link (ρ := ρ) (r := q) (by rw [h1]; simp) (by rw [h1]; simp)
    obtain ⟨k1, k2, k3⟩ := pk.real ρ r i j σ τ (h6.trans h1)
    rw [h7] at k3; exact ⟨h.act k1, h.act k2, k3⟩
  all l ρ i σ ρ' j τ h1 h2 h3 h4 := by
    obtain ⟨ρ₀, q, i₀, j₀, σ₀, τ₀, h5, h6⟩ := pk.all l ρ i σ ρ' j τ (h'.act h1) (h'.act h2) h3 h4
    obtain ⟨r', h7, h8⟩ := h.link (ρ := ρ₀) (r := q) (by rw [h5]; simp) (by rw [h5]; simp)
    exact ⟨ρ₀, r', i₀, j₀, σ₀, τ₀, h7.trans h5, h6.trans h8.symm⟩

/-- **The roles carry over.** -/
theorem Roles.tr {I Γ : Type} [Fintype V] [Fintype 𝓛] {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {pv : ∀ ρ, J ρ → Option Bool → V} {S₀ : Finset V} {v : ℕ → Bool → V} {e : ℕ → 𝓛} {m : ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop} {u : I → Fin 8 → V} {ow : I → 𝓡} {γ₀ : Γ} {B : ℕ} {pt : V → Option (Prt 𝓡)}
    (R : Roles a b f pv S₀ v e m ctr sd hub u ow γ₀ B pt) (h : RqLe f lk f' lk') (h' : RqLe f' lk' f lk) : Roles a b f' pv S₀ v e m ctr sd hub u ow γ₀ B pt :=
  { R with
    row := fun w ρ => (R.row w ρ).trans ⟨fun ⟨i, σ, h1, h2⟩ => ⟨i, σ, h.act h1, h2⟩, fun ⟨i, σ, h1, h2⟩ => ⟨i, σ, h'.act h1, h2⟩⟩
    gr := fun γ ρ h1 => by obtain ⟨i, τ, h2, h3⟩ := R.gr γ ρ h1; exact ⟨i, τ, fun σ => h.act (h2 σ), h3⟩
    hE := fun i => by
      obtain ⟨⟨s, i₀, h1, h2⟩, s', i₁, h3, h4⟩ := R.hE i
      obtain ⟨r, h5⟩ := h.lab h1; obtain ⟨r', h6⟩ := h.lab h3
      exact ⟨⟨r, i₀, h5, h2⟩, r', i₁, h6, h4⟩ }
end tr

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {Z : Bulk R J₀ E₀ St} {L : ℕ} {hL : 0 < L} {Kh : ℕ} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx cx : R → J₀ → Option ℤ} {q : ℕ} {n : ℕ → ℕ} {mJ : ℕ}

/-- `shpH` with the variables of `shpS`. -/
def shpT (Z : Bulk R J₀ E₀ St) {L : ℕ} (hL : 0 < L) {Kh : ℕ} (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx cx : R → J₀ → Option ℤ) (q : ℕ) (n : ℕ → ℕ) (mJ : ℕ) (k : Option (Fin mJ)) : Shp :=
  ⟨(shpS Z hL cx q pathB.bun n mJ k).R, (shpS Z hL cx q pathB.bun n mJ k).J, (shpH Z hL gb eHub fx q n mJ k).Req, match k with
    | none => (shpH Z hL gb eHub fx q n mJ none).f
    | some j => (shpH Z hL gb eHub fx q n mJ (some j)).f⟩

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
theorem shpT_eq : shpT Z hL gb eHub fx cx q n mJ = shpH Z hL gb eHub fx q n mJ := funext fun k => by cases k <;> rfl

/-- Links of these requests. -/
def lkT {𝓛 : Type} [Nonempty 𝓛] (lk : ∀ k, (shpS Z hL cx q pathB.bun n mJ k).R → (shpS Z hL cx q pathB.bun n mJ k).Req → 𝓛) : ∀ k, (shpS Z hL cx q pathB.bun n mJ k).R → (shpT Z hL gb eHub fx cx q n mJ k).Req → 𝓛
  | none, r => Sum.elim (lk none r) (Sum.elim (fun _ => Classical.arbitrary _) fun i => lk none r (.inr i))
  | some j, r => lk (some j) r

theorem path_row : pathB.bun.toRow = pathB.toRow := by
  unfold Bun.toRow SBun.toRow SBun.bun
  congr 1
  funext i; exact congrArg some (if_neg id)

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
/-- **Every request of `shpS` occurs.** `cx`: all links to labels fixed in advance. -/
theorem shp_le {𝓛 : Type} [Nonempty 𝓛] (hcx : ∀ ρ i, cx ρ i = (gb ρ i).elim (fx ρ i) fun a => some (eHub a)) (lab : ∀ ρ i a, gb ρ i = some a → (Z.D ρ).cla i = some 1)
    (lk : ∀ k, (shpS Z hL cx q pathB.bun n mJ k).R → (shpS Z hL cx q pathB.bun n mJ k).Req → 𝓛) :
    RqLe (fun ρ : (k : Option (Fin mJ)) × (shpS Z hL cx q pathB.bun n mJ k).R => (shpS Z hL cx q pathB.bun n mJ ρ.1).f ρ.2) (fun ρ => lk ρ.1 ρ.2) (fun ρ => (shpT Z hL gb eHub fx cx q n mJ ρ.1).f ρ.2) (fun ρ => lkT (gb := gb) (eHub := eHub) (fx := fx) lk ρ.1 ρ.2) := by
  rintro ⟨_ | j, ρ⟩ r
  · rcases r with (i | x) | i
    · rcases h : gb ρ i with _ | a
      · refine .inr ⟨.inl (.inl (.inl i)), ?_, .inr rfl⟩
        show labQ (if (gb ρ i).isSome then none else (Z.D ρ).cla i) _ = labQ ((Z.D ρ).cla i) _
        rw [h]; rfl
      · have h1 : labQ ((Z.D ρ).cla i) (.inl i : J₀ ⊕ (St × SV q L)) = .lab 1 (.inl i) := by rw [lab _ _ _ h]; rfl
        refine .inr ⟨.inr (.inl i), ?_, .inl ⟨1, .inl i, h1⟩⟩
        refine Eq.trans ?_ h1.symm
        show (gb ρ i).elim (Rq.no : Rq (J₀ ⊕ (St × SV q L))) (fun _ => Rq.lab 1 (.inl i)) = _
        rw [h]; rfl
    · exact .inr ⟨.inl (.inl (.inr x)), by rcases x with x | ⟨s, x⟩ <;> rfl, .inr rfl⟩
    · rcases h : gb ρ i with _ | a
      · refine .inr ⟨.inl (.inr i), ?_, .inr rfl⟩
        show conR fx _ ρ i = conR cx _ ρ i
        unfold conR; rw [hcx, h]; rfl
      · refine .inr ⟨.inr (.inr i), ?_, .inr rfl⟩
        show (gb ρ i).elim .no (fun a => .fix (.inl i) none (eHub a)) = conR cx _ ρ i
        unfold conR; rw [hcx, h]; rfl
  · refine .inr ⟨r, ?_, .inr rfl⟩
    show pathB.toRow.f one_pos r = pathB.bun.toRow.f one_pos r
    rw [path_row]

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
/-- **No other request occurs.** -/
theorem shp_ge {𝓛 : Type} [Nonempty 𝓛] (hcx : ∀ ρ i, cx ρ i = (gb ρ i).elim (fx ρ i) fun a => some (eHub a)) (one : ∀ ρ i a, gb ρ i = some a → fx ρ i = none) (lab : ∀ ρ i a, gb ρ i = some a → (Z.D ρ).cla i = some 1)
    (lk : ∀ k, (shpS Z hL cx q pathB.bun n mJ k).R → (shpS Z hL cx q pathB.bun n mJ k).Req → 𝓛) :
    RqLe (fun ρ : (k : Option (Fin mJ)) × (shpS Z hL cx q pathB.bun n mJ k).R => (shpT Z hL gb eHub fx cx q n mJ ρ.1).f ρ.2) (fun ρ => lkT (gb := gb) (eHub := eHub) (fx := fx) lk ρ.1 ρ.2) (fun ρ => (shpS Z hL cx q pathB.bun n mJ ρ.1).f ρ.2) (fun ρ => lk ρ.1 ρ.2) := by
  rintro ⟨_ | j, ρ⟩ r
  · rcases r with ((i | x) | i) | i | i
    · rcases h : gb ρ i with _ | a
      · refine .inr ⟨.inl (.inl i), ?_, .inr rfl⟩
        show labQ ((Z.D ρ).cla i) _ = labQ (if (gb ρ i).isSome then none else (Z.D ρ).cla i) _
        rw [h]; rfl
      · left
        show labQ (if (gb ρ i).isSome then none else (Z.D ρ).cla i) _ = _
        rw [h]; rfl
    · exact .inr ⟨.inl (.inr x), by rcases x with x | ⟨s, x⟩ <;> rfl, .inr rfl⟩
    · rcases h : gb ρ i with _ | a
      · refine .inr ⟨.inr i, ?_, .inr rfl⟩
        show conR cx _ ρ i = conR fx _ ρ i
        unfold conR; rw [hcx, h]; rfl
      · left
        show conR fx _ ρ i = _
        unfold conR; rw [one _ _ _ h]; rfl
    · rcases h : gb ρ i with _ | a
      · left
        show (gb ρ i).elim (Rq.no : Rq (J₀ ⊕ (St × SV q L))) (fun _ => Rq.lab 1 (.inl i)) = _
        rw [h]; rfl
      · have h1 : (gb ρ i).elim (.no : Rq (J₀ ⊕ (St × SV q L))) (fun _ => .lab 1 (.inl i)) = .lab 1 (.inl i) := by rw [h]; rfl
        refine .inr ⟨.inl (.inl i), ?_, .inl ⟨1, .inl i, h1⟩⟩
        refine Eq.trans ?_ h1.symm
        show labQ ((Z.D ρ).cla i) _ = _
        rw [lab _ _ _ h]; rfl
    · rcases h : gb ρ i with _ | a
      · left
        show (gb ρ i).elim (Rq.no : Rq (J₀ ⊕ (St × SV q L))) (fun a => Rq.fix (.inl i) none (eHub a)) = _
        rw [h]; rfl
      · refine .inr ⟨.inr i, ?_, .inr rfl⟩
        show conR cx _ ρ i = (gb ρ i).elim .no (fun a => .fix (.inl i) none (eHub a))
        unfold conR; rw [hcx, h]; rfl
  · refine .inr ⟨r, ?_, .inr rfl⟩
    show pathB.bun.toRow.f one_pos r = pathB.toRow.f one_pos r
    rw [path_row]
end LargeTrees.LongChains
