import LargeTrees.LongChains.Class4.RowsWithContacts

/-!
# Class 4: `label_rest` for any trial index type

**`label_restC`**: from placed rows to a labelling; `LabMain.label_rest` with `PalCore` in place of `Pal`. `unplC`: `unpl` for any index type.
New: `Rsd`: reserved packets of long paths. Those of `Sx` already have labels (next to placed contacts; no link to labelled packets, `part_iso`), the others are the sides of further gadgets `c₂, s₂` (contact heads that got no label).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical
variable {I₀ V 𝓛 K Kc A : Type} [Fintype I₀] [DecidableEq I₀] [Fintype V] [Fintype 𝓛] [Fintype K] [Fintype A]
  {H cut n r : ℕ} {c p₀ : ℝ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}
  {P : I₀ → Law A} {base : (I₀ → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (I₀ → A) → Option Kc}
  {B : K → ℝ}

/-- `unpl` for any trial index type. -/
theorem unplC {D : ∀ k, Fam P H n r c p₀ (B k)} {M : Finset ((k : K) × (D k).R)} {E : K → ℝ} (W : K → ℕ) (few : ∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ E k) :
    ((∑ ρ ∈ univ.filter (fun ρ : (k : K) × (D k).R => ρ ∉ M), W ρ.1 : ℕ) : ℝ) ≤ ∑ k, n * E k * W k := by
  have h1 : ∀ k, ((univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ n * E k := fun k => by
    have h2 : (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M) ⊆ univ.biUnion fun i : Fin n => univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M := fun ρ h =>
      mem_biUnion.2 ⟨(D k).cls ρ, mem_univ _, mem_filter.2 ⟨mem_univ _, rfl, (mem_filter.1 h).2⟩⟩
    refine (Nat.cast_le.2 ((card_le_card h2).trans card_biUnion_le)).trans ?_
    push_cast
    refine (sum_le_sum fun i _ => few k i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : (∑ ρ ∈ univ.filter (fun ρ : (k : K) × (D k).R => ρ ∉ M), W ρ.1) = ∑ k, (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card * W k := by
    rw [sum_filter, Fintype.sum_sigma]; exact sum_congr rfl fun k _ => by rw [← sum_filter]; simp only [sum_const, smul_eq_mul]
  rw [h4]; push_cast
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h1 k) (Nat.cast_nonneg _)

/-- Reserved packet: no role, plain neighbours without a role, one child. -/
structure Rsd {Γ 𝓡 : Type} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (ctr : Γ → V) (sd : Γ → Bool → V) (hub : V → Prop) (pt : V → Option (Prt 𝓡)) (w : V) : Prop where
  non : pt w = none
  npl : ¬ Pln ctr sd hub w
  ngc : ∀ γ, ctr γ ≠ w
  ngs : ∀ γ σ, sd γ σ ≠ w
  par : ∀ l, b l = w → ∃ p, a l = .inr p ∧ Pln ctr sd hub p ∧ pt p = none
  chi : ∀ l, a l = .inr w → Pln ctr sd hub (b l) ∧ pt (b l) = none
  one : ∃! l, a l = .inr w

omit [Fintype V] [Fintype 𝓛] in
/-- **Packets without links to the labelled ones** get given labels. -/
theorem part_iso {S Sx : Finset V} {q fx : V → ℕ} {PL DL XL XD : Finset ℕ} (hp : Part H a b S q) (us : Used a b S q PL DL XL XD) (dj : ∀ w ∈ Sx, w ∉ S)
    (h1 : ∀ w ∈ Sx, ∀ l, b l = w → ∃ p, a l = .inr p ∧ p ∉ S ∪ Sx) (h2 : ∀ w ∈ Sx, ∀ l, a l = .inr w → b l ∉ S ∪ Sx) (lt : ∀ w ∈ Sx, fx w < H) (inj : Set.InjOn fx Sx)
    (new : ∀ w ∈ Sx, ∀ u ∈ S, q u ≠ fx w) (np : ∀ w ∈ Sx, fx w ∉ PL) :
    ∃ q', Part H a b (S ∪ Sx) q' ∧ (∀ u ∈ S, q' u = q u) ∧ (∀ w ∈ Sx, q' w = fx w) ∧ Used a b (S ∪ Sx) q' PL DL XL XD := by
  have e1 : ∀ u ∈ S, (if u ∈ Sx then fx u else q u) = q u := fun u hu => if_neg fun h => dj u h hu
  have e2 : ∀ w ∈ Sx, (if w ∈ Sx then fx w else q w) = fx w := fun w hw => if_pos hw
  have hI : ∀ l, Ins a b (S ∪ Sx) l → Ins a b S l := fun l ⟨g1, g2⟩ => by
    have g3 : b l ∈ S := (mem_union.1 g2).resolve_right fun h => by
      obtain ⟨p, g4, g5⟩ := h1 _ h l rfl; exact g5 (g1 p g4)
    exact ⟨fun v hv => (mem_union.1 (g1 v hv)).resolve_right fun h => h2 v h l hv g2, g3⟩
  refine ⟨fun w => if w ∈ Sx then fx w else q w, ⟨fun v => ?_, fun u hu w hw h => ?_, fun l hl => ?_, fun l hl l' hl' h => ?_⟩, e1, e2, ⟨fun u hu hP => ?_, fun l hl hD => ?_⟩⟩
  · split_ifs with h
    exacts [lt v h, hp.lt v]
  · replace h : (if u ∈ Sx then fx u else q u) = if w ∈ Sx then fx w else q w := h
    rcases mem_union.1 (mem_coe.1 hu) with hu | hu <;> rcases mem_union.1 (mem_coe.1 hw) with hw | hw
    · rw [e1 u hu, e1 w hw] at h; exact hp.inj hu hw h
    · rw [e1 u hu, e2 w hw] at h; exact absurd h (new w hw u hu)
    · rw [e2 u hu, e1 w hw] at h; exact absurd h.symm (new u hu w hw)
    · rw [e2 u hu, e2 w hw] at h; exact inj hu hw h
  · rw [llen_congr e1 (hI l hl)]; exact hp.len l (hI l hl)
  · have g1 := hI l hl; have g2 := hI l' hl'
    rw [llen_congr e1 g1, llen_congr e1 g2] at h; exact hp.linj g1 g2 h
  · rcases mem_union.1 hu with hu | hu
    · rw [e1 u hu] at hP ⊢; exact us.lab u hu hP
    · rw [e2 u hu] at hP; exact absurd hP (np u hu)
  · have g1 := hI l hl
    rw [llen_congr e1 g1] at hD ⊢; exact us.len l g1 hD

set_option maxHeartbeats 1000000 in
theorem label_restC {I Γ : Type} [Fintype I] [Fintype Γ] [Fintype Kc] {N m Bh : ℕ} {t : V} {rk : V → ℕ}
    {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
    (hH : 6 ≤ H) (hV : Fintype.card V = H) (hc : H ≤ 2*cut) (hcut : 5*cut ≤ 4*H)
    (fr : Frs H N a b t rk) (ga : Gads ctr sd) (pal : PalCore cut base col)
    (D : ∀ k, Fam P H n r c p₀ (B k)) {k₀ : Kc}
    {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V}
    {S₀ S₁ : Finset V} {q₀ : V → ℕ} {v : ℕ → Bool → V} {e : ℕ → 𝓛}
    {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛} {ow : I → (k : K) × (D k).R}
    {γ₀ : Γ} {pt : V → Option (Prt ((k : K) × (D k).R))}
    (R : Roles a b (famF D) pv S₁ v e m ctr sd hub u ow γ₀ Bh pt) (hB : 1 ≤ Bh)
    {S₄ : Finset V} (ho : Holes a b S₄ u ed)
    (cen : ∀ k x, ((2 : Fin 4), x) ∈ (D k).X₀ → x ∈ centralSet H)
    (tS : t ∈ S₀) {XD : Finset ℕ} (len₀ : ∀ l, Ins a b S₀ l → cut < llen a b q₀ l ∨ llen a b q₀ l ∈ XD)
    {y : I₀ → A} {er : K → ℝ} {ρ c₁ qh ε : ℝ} (pg : PoolGood cut (Bh+1) N ρ c₁ qh ε (base y))
    {M : Finset ((k : K) × (D k).R)} {g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H} {q : V → ℕ}
    (S01 : S₀ ⊆ S₁) (part : Part H a b (S₁ ∪ rowS (famF D) pv M) q) (old : ∀ v ∈ S₀, q v = q₀ v)
    (val : ∀ ρ ∈ M, ∀ i σ, Act (famF D ρ) i σ → (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i))
    (lab : ∀ v ∈ S₁ ∪ rowS (famF D) pv M, v ∉ S₀ → ∃ (κ : {κ : Kc // κ ≠ k₀}) (z : _), z.1 ≠ 3 ∧ col z y = some κ.1 ∧ q v ∈ cell H z)
    (lenU : ∀ l, Ins a b (S₁ ∪ rowS (famF D) pv M) l → ¬ Ins a b S₀ l → ∃ (κ : {κ : Kc // κ ≠ k₀}) (x : _), col (3, x) y = some κ.1 ∧ llen a b q l = x.1)
    (hol : ∀ ρ ∈ M, ∀ s i, famF D ρ s = .lab 2 i → ∀ x : Fin H, q (pv ρ i none) = x.1 → (2, x) ∈ (D ρ.1).X₀ ∧ base y (false, x) = 0)
    (few : ∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ er k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card)
    {ν νc E₁ : ℕ → ℝ} (cnt : ∀ X : Finset ℕ, (∀ h ∈ X, 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b (S₁ ∪ rowS (famF D) pv M) l → llen a b q l + h ≠ H) →
      X.card ≤ m ∧ ∀ h ∈ X, ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ νc h*h + E₁ h)
    {h₀ : ℕ} (low : ∀ h, 0 < h → h ≤ h₀ → ∃ l, Ins a b S₀ l ∧ llen a b q₀ l + h = H)
    (mz : ∀ γ, ctr γ ∈ S₁ → ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H)
    (lists : ∀ h, h₀ < h → h + cut < H → ν h*h ≤ ((RS h).filter fun x => RepOk col k₀ h x y).card)
    (num : ∀ h, h₀ < h → h + cut < H → 2*(νc h*h + E₁ h) + ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card < ν h*h)
    {nW G₀ nT : ℕ} {W : K → ℕ} {e₀ : ℝ}
    (hU : ∑ k, n * (er k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) * W k ≤ nW)
    (hW : ∀ ρ, (univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ W ρ.1)
    (hG : (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ G₀)
    (hT : G₀ + 2*m + nW + XD.card ≤ nT)
    (big : (((2*(Bh+1)+3)*((2*(Bh+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + (S₀.image q₀).card) + 2*(Bh+1+1)*((Bh+1+1)*(3*nT+1))) : ℕ) : ℝ) < c₁*H)
    (n1 : 2*(qh*H) + ε*H + 2*(nW : ℕ) ≤ 2*Fintype.card I + e₀)
    (n2 : (6*Fintype.card I : ℝ) + ε*H ≤ 6*(qh*H) + e₀)
    (n3 : (7*Fintype.card I : ℝ) + ε*H ≤ 7*(qh*H) + e₀)
    (n4 : ((3*(3*nT+1) + (S₀.image q₀).card : ℕ) : ℝ) ≤ e₀)
    (n5 : (((Bh+1)*(3*nT) + 1 + (4*H/5 - cut) : ℕ) : ℝ) ≤ e₀) (he : 3*e₀ ≤ ρ*H)
    -- reserved packets and further gadgets
    {Γ₂ : Type} [Fintype Γ₂] {c₂ : Γ₂ → V} {s₂ : Γ₂ → Bool → V} {Sx : Finset V} {fx : V → ℕ} (ga₂ : Gads c₂ s₂) (hs₂ : ∀ γ σ, Rsd a b ctr sd hub pt (s₂ γ σ) ∧ s₂ γ σ ∉ Sx) (hsx : ∀ w ∈ Sx, Rsd a b ctr sd hub pt w)
    (hc₂ : ∀ γ, (pt (c₂ γ) = none ∧ ¬ Pln ctr sd hub (c₂ γ) ∧ c₂ γ ∉ Sx) ∧ (∀ γ', ctr γ' ≠ c₂ γ) ∧ ∀ γ' σ, sd γ' σ ≠ c₂ γ) (ifx : Set.InjOn fx Sx)
    (hfx : ∀ w ∈ Sx, fx w < H ∧ (∀ u ∈ S₁ ∪ rowS (famF D) pv M, q u ≠ fx w) ∧ ∀ z : Fin H, z.1 = fx w → col (0, z) y ≠ some k₀ ∧ base y (false, z) ≠ 1) :
    ∃ q', Full H a b q' ∧ (∀ w ∈ S₁ ∪ rowS (famF D) pv M, q' w = q w) ∧ (∀ w ∈ Sx, q' w = fx w) ∧ (∀ γ, ∃ σ, q' (sd γ σ) + q' (ctr γ) = H ∧ q' (sd γ !σ) + q' (ctr γ) + 1 = H) ∧
      ∀ γ, ∃ σ, q' (s₂ γ σ) + q' (c₂ γ) = H ∧ q' (s₂ γ !σ) + q' (c₂ γ) + 1 = H := by
  have pr {ρ i σ} (h : Act (famF D ρ) i σ) : pt (pv ρ i σ) = some (.row ρ) := (R.row _ _).2 ⟨i, σ, h, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = S₁ ∪ rowS (famF D) pv M := ⟨_, rfl⟩
  have mS {w} : w ∈ S ↔ pt w = some .z ∨ ∃ ρ ∈ M, pt w = some (.row ρ) := by
    rw [hS, mem_union, R.z, mem_rowS]
    exact or_congr Iff.rfl ⟨fun ⟨ρ, hρ, i, σ, h1, h2⟩ => ⟨ρ, hρ, h2 ▸ pr h1⟩, fun ⟨ρ, hρ, h⟩ => ⟨ρ, hρ, (R.row _ _).1 h⟩⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset ℕ, X = (range H).filter fun h => 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H := ⟨_, rfl⟩
  have mX {h} : h ∈ X ↔ 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H := by
    rw [hX, mem_filter, mem_range]; exact and_iff_right_of_imp fun h => by omega
  obtain ⟨c1, c2⟩ := cnt X fun h hh => hS ▸ mX.1 hh
  have sS : S₀ ⊆ S := hS ▸ S01.trans subset_union_left
  have stp := part; have lnU := lenU
  rw [← hS] at stp lnU
  have X0 : ∀ h ∈ X, h₀ < h ∧ h + cut < H := fun h hh => by
    obtain ⟨g1, g2, g3⟩ := mX.1 hh
    refine ⟨not_le.1 fun g4 => ?_, g2⟩
    obtain ⟨l, g5, g6⟩ := low h g1 g4
    exact g3 l (g5.mono sS) (by rw [llen_congr old g5]; exact g6)
  have vS : ∀ k < m, ∀ σ, v k σ ∉ S := fun k hk σ h => by
    have h1 := (R.res (v k σ) k).2 ⟨hk, σ, rfl⟩
    rcases mS.1 h with h | ⟨ρ, -, h⟩ <;> rw [h1] at h <;> cases h
  obtain ⟨q', p1, p2, p3, p4, p5⟩ := rep_stateC (ι := fun κ : {κ : Kc // κ ≠ k₀} => κ.1) (k₀ := k₀) pal (fun κ => κ.2) hc stp sS old (fun w hw hw' => lab w (hS ▸ hw) hw') lnU len₀ (X := X) (fun h => mX) (fun h hh => lists h (X0 h hh).1 (X0 h hh).2) c2 (fun h hh => num h (X0 h hh).1 (X0 h hh).2) v e c1
    (fun k hk k' hk' σ σ' h => by
      have h1 := (R.res (v k σ) k).2 ⟨hk, σ, rfl⟩
      have h2 := (R.res (v k σ) k').2 ⟨hk', σ', h.symm⟩
      rw [h1] at h2
      have : k = k' := by injection (Option.some.inj h2)
      subst this
      refine ⟨rfl, ?_⟩
      have := R.vi k hk
      cases σ <;> cases σ'
      · rfl
      · exact absurd h this
      · exact absurd h.symm this
      · rfl) vS R.he (fun l ⟨h1, h2⟩ => by
      have key {w} (hw : w ∈ S ∪ resS v m) : w ∈ S ∨ ∃ k < m, pt w = some (.res k) := by
        rcases mem_union.1 hw with h | h
        · exact .inl h
        · obtain ⟨k, hk, σ, h⟩ := mem_resS.1 h; exact .inr ⟨k, hk, (R.res _ _).2 ⟨hk, σ, h⟩⟩
      have key' {w} (hw : w ∈ S) : pt w ≠ none ∧ ∀ k, pt w ≠ some (.res k) := by
        rcases mS.1 hw with h | ⟨ρ, -, h⟩ <;> rw [h] <;> exact ⟨by simp, fun k h => by cases h⟩
      cases hal : a l with
      | inl x =>
        refine .inl ⟨fun w hw => (by rw [hal] at hw; cases hw), ?_⟩
        refine (key h2).resolve_right fun ⟨k, _, h⟩ => ?_
        exact R.ct l x k hal h
      | inr w =>
        have h3 := key (h1 w hal)
        have h4 := key h2
        have n3 : pt w ≠ none := h3.elim (fun h => (key' h).1) fun ⟨k, _, h⟩ => by rw [h]; simp
        have n4 : pt (b l) ≠ none := h4.elim (fun h => (key' h).1) fun ⟨k, _, h⟩ => by rw [h]; simp
        have h5 := R.sep l w hal n3 n4
        rcases h4 with h4 | ⟨k, hk, h4⟩
        · refine .inl ⟨fun w' hw' => ?_, h4⟩
          rw [hal] at hw'; rw [← Sum.inr.inj hw']
          exact h3.resolve_right fun ⟨k, _, h⟩ => (key' h4).2 k ((h5.res k).1 h)
        · exact .inr ⟨k, hk, R.hl l w k hal ((h5.res k).2 h4) h4⟩)
  obtain ⟨S', hS'⟩ : ∃ S', S' = S ∪ resS v X.card := ⟨_, rfl⟩
  rw [← hS'] at p1 p3 p4
  have p6 : ∀ u ∈ S', (u ∈ S ∧ q' u = q u) ∨ ∃ z : Fin H, z.1 = q' u ∧ col (0, z) y = some k₀ := fun u hu => (mem_union.1 (hS' ▸ hu)).imp (fun h => ⟨h, p2 u h⟩) (p5 u)
  have mS' {w} : w ∈ S' ↔ pt w = some .z ∨ (∃ ρ ∈ M, pt w = some (.row ρ)) ∨ ∃ k < X.card, pt w = some (.res k) := by
    rw [hS', mem_union, mS, or_assoc, mem_resS]
    exact or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨k, hk, σ, h⟩ => ⟨k, hk, (R.res _ _).2 ⟨hk.trans_le c1, σ, h⟩⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, ((R.res _ _).1 h).2⟩⟩)
  have pln {w} (h : w ∈ S') : pt w ≠ none := by rcases mS'.1 h with h | ⟨ρ, -, h⟩ | ⟨k, -, h⟩ <;> rw [h] <;> simp
  have plc {w w'} (h : pt w = pt w') : w ∈ S' ↔ w' ∈ S' := by rw [mS', mS', h]
  -- holes of the placed rows
  obtain ⟨S₃, hS₃⟩ : ∃ S₃, S₃ = univ.filter fun w => ¬ ∃ i, ow i ∈ M ∧ ∃ j : Fin 6, w = u i j.succ.castSucc := ⟨_, rfl⟩
  have m3 {w} : w ∈ S₃ ↔ ¬ ∃ i, ow i ∈ M ∧ ∃ j : Fin 6, w = u i j.succ.castSucc := by rw [hS₃, mem_filter]; exact and_iff_right (mem_univ _)
  have ho' : Holes a b S₃ (fun i : {i // ow i ∈ M} => u i.1) (fun i => ed i.1) := by rw [hS₃]; convert ho.sub fun i => ow i ∈ M
  -- counts
  have U2 : ((univ.filter fun ρ : (k : K) × (D k).R => ρ ∉ M).biUnion fun ρ => univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ nW :=
    (card_biUnion_le.trans (sum_le_sum fun ρ _ => hW ρ)).trans (Nat.cast_le.1 ((unplC (E := fun k => er k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) W few).trans hU))
  have T1 : (S₃ \ S').card + XD.card ≤ nT := by
    refine le_trans (Nat.add_le_add_right (card_le_card (t := (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = u i j.succ.castSucc) ∪ resS v m ∪
      ((univ.filter fun ρ : (k : K) × (D k).R => ρ ∉ M).biUnion fun ρ => univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = u i j.succ.castSucc)) fun w hw => ?_) _) ?_
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      rcases h3 : pt w with _ | _ | ρ | k
      · by_cases h4 : ∃ i, ∃ j : Fin 6, w = u i j.succ.castSucc
        · obtain ⟨i, j, h4⟩ := h4
          exact mem_union_right _ (mem_biUnion.2 ⟨ow i, mem_filter.2 ⟨mem_univ _, fun h5 => m3.1 h1 ⟨i, h5, j, h4⟩⟩, mem_filter.2 ⟨mem_univ _, .inr ⟨i, rfl, j, h4⟩⟩⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, h4⟩))
      · exact absurd (mS'.2 (.inl h3)) h2
      · exact mem_union_right _ (mem_biUnion.2 ⟨ρ, mem_filter.2 ⟨mem_univ _, fun h5 => h2 (mS'.2 (.inr (.inl ⟨ρ, h5, h3⟩)))⟩, mem_filter.2 ⟨mem_univ _, .inl h3⟩⟩)
      · obtain ⟨h4, σ, h5⟩ := (R.res _ _).1 h3
        exact mem_union_left _ (mem_union_right _ (mem_resS.2 ⟨k, h4, σ, h5⟩))
    · have h1 : (resS v m).card ≤ 2*m := card_image_le.trans (by rw [card_product, card_range, card_univ, Fintype.card_bool, mul_comm])
      exact (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hG h1)) U2)) _).trans hT
  have I1 : Fintype.card I ≤ Fintype.card {i // ow i ∈ M} + nW := by
    have h1 : (univ.filter fun i => ¬ ow i ∈ M).card ≤ nW := le_trans (card_le_card_of_injOn (fun i => u i (0 : Fin 6).succ.castSucc) (fun i hi => mem_coe.2 (mem_biUnion.2 ⟨ow i, mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hi)).2⟩, mem_filter.2 ⟨mem_univ _, .inr ⟨i, rfl, 0, rfl⟩⟩⟩))
      fun i _ i' _ h => (Prod.mk.inj (ho.inner.injOn (Set.mem_univ (i, (0 : Fin 6))) (Set.mem_univ (i', (0 : Fin 6))) h)).1) U2
    have h2 : Fintype.card {i // ow i ∈ M} = (univ.filter fun i => ow i ∈ M).card := Fintype.card_subtype _
    have h3 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I)) fun i => ow i ∈ M
    rw [card_univ] at h3; omega
  have I2 : Fintype.card {i // ow i ∈ M} ≤ Fintype.card I := Fintype.card_subtype_le _
  have I1' : (Fintype.card I : ℝ) ≤ Fintype.card {i // ow i ∈ M} + (nW : ℕ) := by exact_mod_cast I1
  have I2' : (Fintype.card {i // ow i ∈ M} : ℝ) ≤ Fintype.card I := by exact_mod_cast I2
  have hE {i} (hi : ow i ∈ M) {w} (hw : ∃ s i₀, famF D (ow i) s = .lab 2 i₀ ∧ pv (ow i) i₀ none = w) : w ∈ S' ∧ ∀ x : Fin H, q' w = x.1 → x ∈ initE (base y) := by
    obtain ⟨s, i₀, h1, rfl⟩ := hw
    have h2 : pv (ow i) i₀ none ∈ S := mS.2 (.inr ⟨ow i, hi, pr ⟨s, 2, h1⟩⟩)
    refine ⟨hS' ▸ mem_union_left _ h2, fun x hx => ?_⟩
    rw [p2 _ h2] at hx
    obtain ⟨h3, h4⟩ := hol _ hi s i₀ h1 x hx
    exact mem_filter.2 ⟨cen _ _ h3, h4⟩
  obtain ⟨l₀, w₀, h1, h2, h3, h4⟩ := R.par
  -- the reserved packets that have a label
  have nN {w} (h : pt w = none) : w ∉ S' := fun h1 => pln h1 h
  have nP {w} (h : Pln ctr sd hub w) : w ∉ Sx := fun h1 => (hsx w h1).npl h
  obtain ⟨q₃, r1, r2, r3, r4⟩ := part_iso (Sx := Sx) (fx := fx) p1 p3 (fun w h => nN (hsx w h).non) (fun w h l hl => by
      obtain ⟨p, g1, g2, g3⟩ := (hsx w h).par l hl; exact ⟨p, g1, fun h => (mem_union.1 h).elim (nN g3) (nP g2)⟩)
    (fun w h l hl => by obtain ⟨g1, g2⟩ := (hsx w h).chi l hl; exact fun h => (mem_union.1 h).elim (nN g2) (nP g1)) (fun w h => (hfx w h).1) ifx
    (fun w h u hu e => by
      rcases p6 u hu with ⟨g1, g2⟩ | ⟨z, g1, g2⟩
      · exact (hfx w h).2.1 u (hS ▸ g1) (g2.symm.trans e)
      · exact ((hfx w h).2.2 z (g1.trans e)).1 g2)
    (fun w h hP => by obtain ⟨-, w', hP⟩ := mem_filter.1 hP; exact ((hfx w h).2.2 ⟨fx w, w'⟩ rfl).2 hP)
  obtain ⟨S'', hS''⟩ : ∃ S'', S'' = S' ∪ Sx := ⟨_, rfl⟩
  rw [← hS''] at r1 r4
  have sub' : S' ⊆ S'' := hS'' ▸ subset_union_left
  have mS'' {w} : w ∈ S'' ↔ w ∈ S' ∨ w ∈ Sx := by rw [hS'', mem_union]
  have mP {w} (h : Pln ctr sd hub w) : w ∈ S'' ↔ w ∈ S' := mS''.trans (or_iff_left (nP h))
  -- all gadgets
  obtain ⟨cA, hcA⟩ : ∃ cA : Γ ⊕ Γ₂ → V, cA = Sum.elim ctr c₂ := ⟨_, rfl⟩
  obtain ⟨sA, hsA⟩ : ∃ sA : Γ ⊕ Γ₂ → Bool → V, sA = Sum.elim sd s₂ := ⟨_, rfl⟩
  have c1' (γ) : cA (.inl γ) = ctr γ := by rw [hcA]; rfl
  have c2' (γ) : cA (.inr γ) = c₂ γ := by rw [hcA]; rfl
  have s1' (γ σ) : sA (.inl γ) σ = sd γ σ := by rw [hsA]; rfl
  have s2' (γ σ) : sA (.inr γ) σ = s₂ γ σ := by rw [hsA]; rfl
  have eP {v} : Pln cA sA hub v ↔ Pln ctr sd hub v := by
    refine ⟨fun h => ⟨fun γ => c1' γ ▸ h.1 (.inl γ), fun γ σ => s1' γ σ ▸ h.2.1 (.inl γ) σ, h.2.2⟩, fun h => ⟨fun γ => ?_, fun γ σ => ?_, h.2.2⟩⟩
    · cases γ with
      | inl γ => rw [c1']; exact h.1 γ
      | inr γ => rw [c2']; exact fun e => (hc₂ γ).1.2.1 (e ▸ h)
    · cases γ with
      | inl γ => rw [s1']; exact h.2.1 γ σ
      | inr γ => rw [s2']; exact fun e => (hs₂ γ σ).1.npl (e ▸ h)
  have gaA : Gads cA sA :=
    { inj := fun γ γ' h => by
        cases γ <;> cases γ' <;> simp only [c1', c2'] at h
        · rw [ga.inj h]
        · exact absurd h ((hc₂ _).2.1 _)
        · exact absurd h.symm ((hc₂ _).2.1 _)
        · rw [ga₂.inj h]
      sinj := fun γ σ γ' σ' h => by
        cases γ <;> cases γ' <;> simp only [s1', s2'] at h
        · obtain ⟨h1, h2⟩ := ga.sinj _ _ _ _ h; exact ⟨by rw [h1], h2⟩
        · exact absurd h ((hs₂ _ _).1.ngs _ _)
        · exact absurd h.symm ((hs₂ _ _).1.ngs _ _)
        · obtain ⟨h1, h2⟩ := ga₂.sinj _ _ _ _ h; exact ⟨by rw [h1], h2⟩
      cs := fun γ γ' σ h => by
        cases γ <;> cases γ' <;> simp only [c1', c2', s1', s2'] at h
        · exact ga.cs _ _ _ h
        · exact (hs₂ _ _).1.ngc _ h
        · exact (hc₂ _).2.2 _ _ h.symm
        · exact ga₂.cs _ _ _ h }
  have n2c (γ) : c₂ γ ∉ S'' := fun h => (mS''.1 h).elim (nN (hc₂ γ).1.1) (hc₂ γ).1.2.2
  have n2s (γ σ) : s₂ γ σ ∉ S'' := fun h => (mS''.1 h).elim (nN (hs₂ γ σ).1.non) (hs₂ γ σ).2
  have m1c (γ) : ctr γ ∈ S'' ↔ ctr γ ∈ S' := mS''.trans (or_iff_left fun h => (hsx _ h).ngc γ rfl)
  have m1s (γ σ) : sd γ σ ∈ S'' ↔ sd γ σ ∈ S' := mS''.trans (or_iff_left fun h => (hsx _ h).ngs γ σ rfl)
  obtain ⟨q₂, f1, f2, f3⟩ := lab_end (S := S'') (S₃ := S₃) (q₁ := q₃) (γ₀ := (.inl γ₀ : Γ ⊕ Γ₂)) (l₀ := l₀) (p₀ := w₀) (B := Bh) (nT := nT) (e := e₀) (ctr := cA) (sd := sA) (hub := hub) (base y) hH hV fr gaA r1 r4 (sub' (mS'.2 (.inl ((R.z _).2 (S01 tS)))))
    (fun γ σ => by
      cases γ with
      | inl γ => rw [c1', s1', m1c, m1s]; exact plc (R.gp γ σ)
      | inr γ => rw [c2', s2']; exact iff_of_false (n2s γ σ) (n2c γ))
    (fun γ σ l => by
      cases γ with
      | inl γ =>
        rw [s1']
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨p, g1, g2, g3⟩ := (R.sid γ σ l).1 h; exact ⟨p, g1, eP.2 g2, fun h => (m1s γ σ).2 ((plc (g3 (pln ((mP g2).1 h)))).1 ((mP g2).1 h))⟩
        · obtain ⟨g2, g3⟩ := (R.sid γ σ l).2 h; exact ⟨eP.2 g2, fun h => (m1s γ σ).2 ((plc (g3 (pln ((mP g2).1 h)))).1 ((mP g2).1 h))⟩
      | inr γ =>
        rw [s2']
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨p, g1, g2, g3⟩ := (hs₂ γ σ).1.par l h; exact ⟨p, g1, eP.2 g2, fun h => absurd ((mP g2).1 h) (nN g3)⟩
        · obtain ⟨g2, g3⟩ := (hs₂ γ σ).1.chi l h; exact ⟨eP.2 g2, fun h => absurd ((mP g2).1 h) (nN g3)⟩)
    (fun v h => by
      rcases h with h | ⟨γ, σ, h⟩
      · exact R.one v (.inl (eP.1 h))
      · cases γ with
        | inl γ => rw [s1'] at h; exact R.one v (.inr ⟨γ, σ, h⟩)
        | inr γ => rw [s2'] at h; exact h ▸ (hs₂ γ σ).1.one)
    (fun w hw => by
      have hw' : w ∉ S' := fun h => hw (sub' h)
      by_cases h : ∃ l, a l = .inr w ∧ b l ∈ Sx
      · obtain ⟨l, g1, g2⟩ := h
        obtain ⟨p, g3, g4, -⟩ := (hsx _ g2).par l rfl
        have g5 : p = w := Sum.inr.inj (g3.symm.trans g1)
        obtain ⟨l', -, g6⟩ := R.one w (.inl (g5 ▸ g4))
        exact (card_le_one.2 fun x hx x' hx' => (g6 x (mem_filter.1 hx).2.1).trans (g6 x' (mem_filter.1 hx').2.1).symm).trans hB
      · refine (card_le_card fun l hl => ?_).trans (R.kid w fun h => hw' (mS'.2 (.inl h)))
        obtain ⟨-, g1, g2⟩ := mem_filter.1 hl
        have g3 : b l ∈ S' := (mS''.1 g2).resolve_right fun h' => h ⟨l, g1, h'⟩
        exact mem_filter.2 ⟨mem_univ _, g1, pln g3, fun h => hw' ((plc h).1 g3)⟩) hB
    (by rw [c1', m1c]; exact fun h => pln h R.g₀) (fun l => by rw [c1']; exact R.leaf l) ⟨h1.trans (c1' γ₀).symm, h2⟩ ⟨fun h => h3 (eP.1 h), fun γ σ => by
      cases γ with
      | inl γ => rw [s1']; exact h4 γ σ
      | inr γ => rw [s2']; exact fun h => ((hs₂ γ σ).1.chi l₀ (h2.trans (by rw [h]))).1.1 γ₀ h1.symm⟩ ho' (fun w hw => m3.2 fun ⟨i, _, j, h⟩ => (mS''.1 hw).elim (fun hw => pln hw (h ▸ (R.inL i j).2)) (nP (h ▸ (R.inL i j).1))) (fun w hw => by
      obtain ⟨i, _, j, h⟩ := Classical.not_not.1 (mt m3.2 hw); rw [h]; exact eP.2 (R.inL i j).1)
    (fun i => ⟨sub' (hE i.2 (R.hE i.1).1).1, sub' (hE i.2 (R.hE i.1).2).1⟩) (fun i x hx => hx.elim (fun hx => (hE i.2 (R.hE i.1).1).2 x ((r2 _ (hE i.2 (R.hE i.1).1).1).symm.trans hx)) (fun hx => (hE i.2 (R.hE i.1).2).2 x ((r2 _ (hE i.2 (R.hE i.1).2).1).symm.trans hx))) pg.one pg.gad pg.par
    ((Nat.add_le_add_right (card_le_card (sdiff_subset_sdiff subset_rfl sub')) _).trans T1) big pg.good (fun d g1 g2 => by obtain ⟨l, g3, g4⟩ := p4 d g1 g2; exact ⟨l, g3.mono sub', by rw [llen_congr r2 g3]; exact g4⟩) hcut
    (by have := pg.nE; linarith) (by have := pg.nP; linarith) (by have := pg.nD; linarith) n4 n5 he
  have kS {w} (h : w ∈ S) : q₂ w = q w := by
    have h7 : w ∈ S' := hS' ▸ mem_union_left _ h
    rw [f2 w (sub' h7), r2 w h7, p2 w h]
  refine ⟨q₂, f1, fun w hw => kS (hS ▸ hw), fun w hw => by rw [f2 w (mS''.2 (.inr hw)), r3 w hw], fun γ => ?_, fun γ => ⟨false, by have := f3 (.inr γ) (by rw [c2']; exact n2c γ); rw [c2', s2', s2'] at this; exact this⟩⟩
  by_cases h5 : ctr γ ∈ S'
  · rcases mS'.1 h5 with h6 | ⟨ρ', hρ, h6⟩ | ⟨k, -, h6⟩
    · have keep {w} (hw : pt w = some .z) : q₂ w = q w := kS (mS.2 (.inl hw))
      obtain ⟨σ, g1, g2⟩ := mz γ ((R.z _).1 h6)
      exact ⟨σ, by rw [keep h6, keep ((R.gp γ σ).trans h6)]; exact g1, by rw [keep h6, keep ((R.gp γ !σ).trans h6)]; exact g2⟩
    · obtain ⟨i, τ, g1, g2, g3, g4⟩ := R.gr γ ρ' h6
      have val' : ∀ σ, (q₂ (pv ρ' i σ) : ℤ) = vl H σ (g ρ' i) := fun σ => by
        rw [kS (mS.2 (.inr ⟨ρ', hρ, pr (g1 σ)⟩))]; exact val ρ' hρ i σ (g1 σ)
      have v0 : (q₂ (ctr γ) : ℤ) = (g ρ' i).1 := g2 ▸ val' none
      have v1 : (q₂ (sd γ τ) : ℤ) = H - (g ρ' i).1 := g3 ▸ val' (some true)
      have v2 : (q₂ (sd γ !τ) : ℤ) = H - 1 - (g ρ' i).1 := g4 ▸ val' (some false)
      exact ⟨τ, by omega, by omega⟩
    · exact absurd h6 (R.gv γ k)
  · exact ⟨false, by have := f3 (.inl γ) (by rw [c1', m1c]; exact h5); rw [c1', s1', s1'] at this; exact this⟩

end LargeTrees.LongChains
