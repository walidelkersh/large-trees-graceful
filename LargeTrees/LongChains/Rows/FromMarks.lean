import LargeTrees.LongChains.Rows.MainRowWithStrings
import LargeTrees.LongChains.Rows.PartialLabelling

/-!
# Classes 3/4: rows from marks on the packets

`mk v = some (ρ, i, σ)`: the packet `v` belongs to the row `ρ`, it is the value `σ` of the variable `i` (`none`: the variable itself, `some _`: the two sides of its gadget). Variables: `J₀` (main packets) and positions of the strings.
**`Marks.pk`**: the marks give the row data `RowD` with exactly the links inside the rows (`RowPkW`: `RowPk` without the condition on links to constants).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding
open scoped Classical

variable {V 𝓛 R J₀ St : Type} {q L : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V}

/-- The link `l` joins `u` and `v`. -/
def Jn (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (l : 𝓛) (u v : V) : Prop := (a l = .inr u ∧ b l = v) ∨ (a l = .inr v ∧ b l = u)

theorem Jn.symm {l : 𝓛} {u v : V} (h : Jn a b l u v) : Jn a b l v u := Or.symm h

/-- Marks of the packets that belong to rows. `dir`: first end of a link between main packets (the tilted one, if there is one). -/
structure Marks (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (hL : 0 < L) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) : Prop where
  inj : ∀ v v' z, mk v = some z → mk v' = some z → v = v'
  side : ∀ ρ i σ v, mk v = some (ρ, i, σ) → ∃ u, mk u = some (ρ, i, none)
  gad : ∀ ρ i τ v, mk v = some (ρ, i, some τ) → ∀ σ, ∃ u, mk u = some (ρ, i, σ)
  sstr : ∀ ρ s w σ v, mk v = some (ρ, .inr (s, w), σ) → σ = none ∧ ∀ w', ∃ u, mk u = some (ρ, .inr (s, w'), none)
  ct : ∀ l c x, a l = .inl c → mk (b l) = some x → ∃ i, x.2 = (.inl i, none)
  uq : ∀ l l' u v, Jn a b l u v → Jn a b l' u v → l = l'
  row : ∀ l u v ρ ρ' i j σ τ, Jn a b l u v → mk u = some (ρ, i, σ) → mk v = some (ρ', j, τ) → ρ = ρ'
  ss : ∀ l u v ρ s w s' w' σ τ, Jn a b l u v → mk u = some (ρ, .inr (s, w), σ) → mk v = some (ρ, .inr (s', w'), τ) → s = s' ∧ ∃ r, (w = lo r ∧ w' = hi r) ∨ (w = hi r ∧ w' = lo r)
  sm : ∀ l u v ρ s w j σ τ, Jn a b l u v → mk u = some (ρ, .inr (s, w), σ) → mk v = some (ρ, .inl j, τ) → w = lstV hL ∧ τ = none
  se : ∀ ρ s w σ x, mk x = some (ρ, .inr (s, w), σ) → ∀ r, ∃ l u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lo r), none) ∧ mk v = some (ρ, .inr (s, hi r), none)
  sa : ∀ ρ s w σ x, mk x = some (ρ, .inr (s, w), σ) → ∃! j, ∃ l u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none)

/-- `RowPk` without the condition on links to constants. -/
structure RowPkW (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) {𝓡 : Type} {J Req : 𝓡 → Type} (f : ∀ ρ, Req ρ → Rq (J ρ)) (pv : ∀ ρ, J ρ → Option Bool → V) (lk : ∀ ρ, Req ρ → 𝓛) : Prop where
  inj : ∀ ρ ρ' i i' σ σ', Act (f ρ) i σ → Act (f ρ') i' σ' → pv ρ i σ = pv ρ' i' σ' → (⟨ρ, i, σ⟩ : (ρ : 𝓡) × J ρ × Option Bool) = ⟨ρ', i', σ'⟩
  fix : ∀ ρ q i σ c, f ρ q = .fix i σ c → Act (f ρ) i σ ∧ a (lk ρ q) = .inl c ∧ b (lk ρ q) = pv ρ i σ
  real : ∀ ρ q i j σ τ, f ρ q = .len i j σ τ → Act (f ρ) i σ ∧ Act (f ρ) j τ ∧ ((a (lk ρ q) = .inr (pv ρ i σ) ∧ b (lk ρ q) = pv ρ j τ) ∨ (a (lk ρ q) = .inr (pv ρ j τ) ∧ b (lk ρ q) = pv ρ i σ))
  all : ∀ l ρ i σ ρ' j τ, Act (f ρ) i σ → Act (f ρ') j τ → a l = .inr (pv ρ i σ) → b l = pv ρ' j τ → ∃ ρ₀ q i₀ j₀ σ₀ τ₀, f ρ₀ q = .len i₀ j₀ σ₀ τ₀ ∧ l = lk ρ₀ q

variable {hL : 0 < L} {mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)}

/-- There is a link between two main packets of the row `ρ`. -/
def mlk (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (ρ : R) (x y : J₀ × Option Bool) (l : 𝓛) : Prop :=
  ∃ u v, Jn a b l u v ∧ mk u = some (ρ, .inl x.1, x.2) ∧ mk v = some (ρ, .inl y.1, y.2)

/-- Row data of the marks; `dir ρ x y` decides which end of an edge comes first. -/
def rowM (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (hL : 0 < L) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop) (ρ : R) : RowD J₀ ((J₀ × Option Bool) × (J₀ × Option Bool)) St where
  cla i := if ∃ v, mk v = some (ρ, .inl i, none) then (if ∃ v τ, mk v = some (ρ, .inl i, some τ) then some 1 else some 0) else none
  ed p := if (∃ l, mlk a b mk ρ p.1 p.2 l) ∧ dir ρ p.1 p.2 then some p else none
  an s := if h : ∃ j, ∃ l u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none) then some h.choose else none

theorem rowM_ed {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} {ρ : R} {p x} (h : (rowM a b hL mk dir ρ).ed p = some x) : x = p ∧ (∃ l, mlk a b mk ρ p.1 p.2 l) ∧ dir ρ p.1 p.2 := by
  have h : (if (∃ l, mlk a b mk ρ p.1 p.2 l) ∧ dir ρ p.1 p.2 then some p else none) = some x := h
  split_ifs at h with h1
  exact ⟨(Option.some.inj h).symm, h1⟩

theorem Marks.an_some (hm : Marks a b hL mk) {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} {ρ : R} {s : St} {w σ x} (h : mk x = some (ρ, .inr (s, w), σ)) :
    ∃ j, (rowM a b hL mk dir ρ).an s = some j ∧ ∃ l u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none) := by
  have h1 := (hm.sa ρ s w σ x h).exists
  exact ⟨h1.choose, dif_pos h1, h1.choose_spec⟩

theorem rowM_an {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} {ρ : R} {s : St} {j} (h : (rowM a b hL mk dir ρ).an s = some j) :
    ∃ l u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none) := by
  have h : (if h : ∃ j, ∃ l u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none) then some h.choose else none) = some j := h
  split_ifs at h with h1
  rw [← Option.some.inj h]; exact h1.choose_spec

/-- Active values are the marked packets. -/
theorem Marks.act (hm : Marks a b hL mk) (dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop) (ρ : R) (i : J₀ ⊕ (St × SV q L)) (σ : Option Bool) : Act ((rowM a b hL mk dir ρ).f hL) i σ ↔ ∃ v, mk v = some (ρ, i, σ) := by
  have key : ∀ r c, (rowM a b hL mk dir ρ).f hL r = .lab c i → (∃ v, mk v = some (ρ, i, none)) ∧ (c = 1 → ∃ v τ, mk v = some (ρ, i, some τ)) := fun r c h => by
    have h0 := (rowM a b hL mk dir ρ).f_lab hL h
    subst h0
    rcases i with i | ⟨s, w⟩
    · have h : labQ ((rowM a b hL mk dir ρ).cla i) (Sum.inl i : J₀ ⊕ (St × SV q L)) = .lab c (.inl i) := h
      have h2 : (rowM a b hL mk dir ρ).cla i = if ∃ v, mk v = some (ρ, .inl i, none) then (if ∃ v τ, mk v = some (ρ, .inl i, some τ) then some 1 else some 0) else none := rfl
      rw [h2] at h
      split_ifs at h with h3 h4
      · exact ⟨h3, fun _ => h4⟩
      · refine ⟨h3, fun h5 => ?_⟩
        injection h with h6 _
        rw [h5] at h6; exact absurd h6 (by decide)
      · cases h
    · have h : strQ hL ((rowM a b hL mk dir ρ).an s) s (.inl w) = .lab c (.inr (s, w)) := h
      rcases h1 : (rowM a b hL mk dir ρ).an s with _ | j
      · rw [h1] at h; cases h
      · rw [h1] at h
        obtain ⟨l, u, v, -, h3, -⟩ := rowM_an h1
        refine ⟨(hm.sstr _ _ _ _ _ h3).2 w, fun h5 => ?_⟩
        injection h with h6 _
        rw [h5] at h6
        split_ifs at h6 <;> exact absurd h6 (by decide)
  rcases σ with _ | τ
  · constructor
    · rintro ⟨r, c, h⟩; exact (key r c h).1
    · rintro ⟨v, hv⟩
      rcases i with i | ⟨s, w⟩
      · by_cases h4 : ∃ v τ, mk v = some (ρ, .inl i, some τ)
        · refine ⟨.inl i, 1, ?_⟩
          show labQ (if ∃ v, mk v = some (ρ, .inl i, none) then (if ∃ v τ, mk v = some (ρ, .inl i, some τ) then some 1 else some 0) else none) _ = _
          rw [if_pos ⟨v, hv⟩, if_pos h4]; rfl
        · refine ⟨.inl i, 0, ?_⟩
          show labQ (if ∃ v, mk v = some (ρ, .inl i, none) then (if ∃ v τ, mk v = some (ρ, .inl i, some τ) then some 1 else some 0) else none) _ = _
          rw [if_pos ⟨v, hv⟩, if_neg h4]; rfl
      · obtain ⟨j, h1, -⟩ := hm.an_some (dir := dir) hv
        refine ⟨.inr (.inr (s, .inl w)), if w = .inl 0 then 2 else 0, ?_⟩
        show strQ hL ((rowM a b hL mk dir ρ).an s) s (.inl w) = _
        rw [h1]; rfl
  · constructor
    · rintro ⟨r, h⟩
      obtain ⟨v, τ', h1⟩ := (key r 1 h).2 rfl
      exact hm.gad _ _ _ _ h1 _
    · rintro ⟨v, hv⟩
      rcases i with i | ⟨s, w⟩
      · refine ⟨.inl i, ?_⟩
        show labQ (if ∃ v, mk v = some (ρ, .inl i, none) then (if ∃ v τ, mk v = some (ρ, .inl i, some τ) then some 1 else some 0) else none) _ = _
        rw [if_pos (hm.side _ _ _ _ hv), if_pos ⟨v, τ, hv⟩]; rfl
      · exact absurd (hm.sstr _ _ _ _ _ hv).1 (by simp)

/-- Packet with a given mark. -/
def pvM [Nonempty V] (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (ρ : R) (i : J₀ ⊕ (St × SV q L)) (σ : Option Bool) : V := Classical.epsilon fun v => mk v = some (ρ, i, σ)

theorem pvM_eq [Nonempty V] (hm : Marks a b hL mk) {ρ : R} {i σ v} (h : mk v = some (ρ, i, σ)) : pvM mk ρ i σ = v :=
  hm.inj _ _ _ (Classical.epsilon_spec (p := fun v => mk v = some (ρ, i, σ)) ⟨v, h⟩) h

/-- Link of a request. -/
def lkM [Nonempty 𝓛] (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (hL : 0 < L) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (ρ : R) : RowQ ((J₀ × Option Bool) × (J₀ × Option Bool)) J₀ St q L → 𝓛
  | .inl _ => Classical.epsilon fun _ => True
  | .inr (.inl p) => Classical.epsilon fun l => mlk a b mk ρ p.1 p.2 l
  | .inr (.inr (_, .inl _)) => Classical.epsilon fun _ => True
  | .inr (.inr (s, .inr (.inl r))) => Classical.epsilon fun l => ∃ u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lo r), none) ∧ mk v = some (ρ, .inr (s, hi r), none)
  | .inr (.inr (s, .inr (.inr _))) => Classical.epsilon fun l => ∃ u v j, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none)

/-- **Rows from marks.** -/
theorem Marks.pk [Nonempty V] [Nonempty 𝓛] (hm : Marks a b hL mk) {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} (hd : ∀ ρ x y l, mlk a b mk ρ x y l → dir ρ x y ∨ dir ρ y x) :
    RowPkW a b (fun ρ => (rowM a b hL mk dir ρ).f hL) (pvM mk) (lkM a b hL mk) where
  inj ρ ρ' i i' σ σ' h h' e := by
    obtain ⟨v, hv⟩ := (hm.act dir ρ i σ).1 h
    obtain ⟨v', hv'⟩ := (hm.act dir ρ' i' σ').1 h'
    rw [pvM_eq hm hv, pvM_eq hm hv'] at e
    subst e
    have h1 := Option.some.inj (hv.symm.trans hv')
    injection h1 with h2 h3
    injection h3 with h3 h4
    subst h2 h3 h4; rfl
  fix ρ r i σ c h := absurd h ((rowM a b hL mk dir ρ).f_fix hL r i σ c)
  real ρ r i j σ τ h := by
    have fin : ∀ {l u v i j} {σ τ : Option Bool}, Jn a b l u v → mk u = some (ρ, i, σ) → mk v = some (ρ, j, τ) →
        Act ((rowM a b hL mk dir ρ).f hL) i σ ∧ Act ((rowM a b hL mk dir ρ).f hL) j τ ∧ ((a l = .inr (pvM mk ρ i σ) ∧ b l = pvM mk ρ j τ) ∨ (a l = .inr (pvM mk ρ j τ) ∧ b l = pvM mk ρ i σ)) := fun hl hu hv => by
      refine ⟨(hm.act dir _ _ _).2 ⟨_, hu⟩, (hm.act dir _ _ _).2 ⟨_, hv⟩, ?_⟩
      rw [pvM_eq hm hu, pvM_eq hm hv]; exact hl
    rcases r with i' | p | ⟨s, w | r | r⟩
    · have h : labQ ((rowM a b hL mk dir ρ).cla i') _ = _ := h
      unfold labQ at h; split at h <;> cases h
    · have h9 : lenQ ((rowM a b hL mk dir ρ).ed p) = _ := h
      rcases h1 : (rowM a b hL mk dir ρ).ed p with _ | x
      · rw [h1] at h9; cases h9
      · rw [h1] at h9
        obtain ⟨h2, h3, -⟩ := rowM_ed h1
        subst h2
        have h : (Rq.len (J := J₀ ⊕ (St × SV q L)) (.inl x.1.1) (.inl x.2.1) x.1.2 x.2.2) = .len i j σ τ := h9
        injection h with e1 e2 e3 e4
        subst e1 e2 e3 e4
        obtain ⟨u, v, g1, g2, g3⟩ := Classical.epsilon_spec h3
        exact fin g1 g2 g3
    · have h : strQ hL ((rowM a b hL mk dir ρ).an s) s (.inl w) = _ := h
      unfold strQ at h; split at h <;> cases h
    · have h : strQ hL ((rowM a b hL mk dir ρ).an s) s (.inr (.inl r)) = _ := h
      rcases h1 : (rowM a b hL mk dir ρ).an s with _ | x
      · rw [h1] at h; cases h
      · rw [h1] at h
        injection h with e1 e2 e3 e4
        subst e1 e2 e3 e4
        obtain ⟨l, u, v, -, h3, -⟩ := rowM_an h1
        obtain ⟨u, v, g1, g2, g3⟩ := Classical.epsilon_spec (hm.se _ _ _ _ _ h3 r)
        exact fin g1 g2 g3
    · have h : strQ hL ((rowM a b hL mk dir ρ).an s) s (.inr (.inr r)) = _ := h
      rcases h1 : (rowM a b hL mk dir ρ).an s with _ | x
      · rw [h1] at h; cases h
      · rw [h1] at h
        injection h with e1 e2 e3 e4
        subst e1 e2 e3 e4
        obtain ⟨l, u, v, h2, h3, h4⟩ := rowM_an h1
        obtain ⟨u', v', j', g1, g2, g3⟩ := Classical.epsilon_spec (p := fun l => ∃ u v j, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none)) ⟨l, u, v, x, h2, h3, h4⟩
        have := (hm.sa _ _ _ _ _ h3).unique ⟨_, _, _, g1, g2, g3⟩ ⟨_, _, _, h2, h3, h4⟩
        subst this
        exact fin g1 g2 g3
  all l ρ i σ ρ' j τ h h' e1 e2 := by
    obtain ⟨u, hu⟩ := (hm.act dir ρ i σ).1 h
    obtain ⟨v, hv⟩ := (hm.act dir ρ' j τ).1 h'
    rw [pvM_eq hm hu] at e1
    rw [pvM_eq hm hv] at e2
    have hl : Jn a b l u v := .inl ⟨e1, e2⟩
    have hr := hm.row _ _ _ _ _ _ _ _ _ hl hu hv
    subst hr
    have anc : ∀ {l u v s w j} {σ τ : Option Bool}, Jn a b l u v → mk u = some (ρ, .inr (s, w), σ) → mk v = some (ρ, .inl j, τ) → ∃ ρ₀ q i₀ j₀ σ₀ τ₀, (rowM a b hL mk dir ρ₀).f hL q = .len i₀ j₀ σ₀ τ₀ ∧ l = lkM a b hL mk ρ₀ q := fun {l u v s w j σ τ} hl hu hv => by
      obtain ⟨g1, g2⟩ := hm.sm _ _ _ _ _ _ _ _ _ hl hu hv
      have g3 := (hm.sstr _ _ _ _ _ hu).1
      subst g1 g2 g3
      obtain ⟨x, h1, -⟩ := hm.an_some (dir := dir) hu
      refine ⟨ρ, .inr (.inr (s, .inr (.inr ()))), .inr (s, lstV hL), .inl x, none, none, ?_, ?_⟩
      · have h2 : (rowM a b hL mk dir ρ).f (q := q) hL (.inr (.inr (s, .inr (.inr ())))) = strQ (q := q) hL ((rowM a b hL mk dir ρ).an s) s (.inr (.inr ())) := rfl
        rw [h2, h1]; rfl
      · obtain ⟨u', v', j', k1, k2, k3⟩ := Classical.epsilon_spec (p := fun l => ∃ u v j, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lstV hL), none) ∧ mk v = some (ρ, .inl j, none)) ⟨l, u, v, j, hl, hu, hv⟩
        have := (hm.sa _ _ _ _ _ hu).unique ⟨_, _, _, k1, k2, k3⟩ ⟨_, _, _, hl, hu, hv⟩
        subst this
        rw [hm.inj _ _ _ k2 hu, hm.inj _ _ _ k3 hv] at k1
        exact hm.uq _ _ _ _ hl k1
    rcases i with i | ⟨s, w⟩ <;> rcases j with j | ⟨s', w'⟩
    · have k : ∀ {x y u v}, Jn a b l u v → mk u = some (ρ, .inl x.1, x.2) → mk v = some (ρ, .inl y.1, y.2) → dir ρ x y → ∃ ρ₀ q i₀ j₀ σ₀ τ₀, (rowM a b hL mk dir ρ₀).f hL q = .len i₀ j₀ σ₀ τ₀ ∧ l = lkM a b hL mk ρ₀ q := fun {x y u v} hl hu hv hxy => by
        have h1 : ∃ l, mlk a b mk ρ x y l := ⟨l, u, v, hl, hu, hv⟩
        refine ⟨ρ, .inr (.inl (x, y)), .inl x.1, .inl y.1, x.2, y.2, ?_, ?_⟩
        · show lenQ (if (∃ l, mlk a b mk ρ x y l) ∧ dir ρ x y then some (x, y) else none) = _
          rw [if_pos ⟨h1, hxy⟩]; rfl
        · obtain ⟨u', v', k1, k2, k3⟩ := Classical.epsilon_spec h1
          rw [hm.inj _ _ _ k2 hu, hm.inj _ _ _ k3 hv] at k1
          exact hm.uq _ _ _ _ hl k1
      rcases hd ρ (i, σ) (j, τ) l ⟨u, v, hl, hu, hv⟩ with h1 | h1
      · exact k (x := (i, σ)) (y := (j, τ)) hl hu hv h1
      · exact k (x := (j, τ)) (y := (i, σ)) hl.symm hv hu h1
    · exact anc hl.symm hv hu
    · exact anc hl hu hv
    · have k : ∀ {u v r}, Jn a b l u v → mk u = some (ρ, .inr (s, lo r), none) → mk v = some (ρ, .inr (s, hi r), none) → ∃ ρ₀ q i₀ j₀ σ₀ τ₀, (rowM a b hL mk dir ρ₀).f hL q = .len i₀ j₀ σ₀ τ₀ ∧ l = lkM a b hL mk ρ₀ q := fun {u v r} hl hu hv => by
        obtain ⟨x, h1, -⟩ := hm.an_some (dir := dir) hu
        refine ⟨ρ, .inr (.inr (s, .inr (.inl r))), .inr (s, lo r), .inr (s, hi r), none, none, ?_, ?_⟩
        · have h2 : (rowM a b hL mk dir ρ).f (q := q) hL (.inr (.inr (s, .inr (.inl r)))) = strQ (q := q) hL ((rowM a b hL mk dir ρ).an s) s (.inr (.inl r)) := rfl
          rw [h2, h1]; rfl
        · obtain ⟨u', v', k1, k2, k3⟩ := Classical.epsilon_spec (p := fun l => ∃ u v, Jn a b l u v ∧ mk u = some (ρ, .inr (s, lo r), none) ∧ mk v = some (ρ, .inr (s, hi r), none)) ⟨l, u, v, hl, hu, hv⟩
          rw [hm.inj _ _ _ k2 hu, hm.inj _ _ _ k3 hv] at k1
          exact hm.uq _ _ _ _ hl k1
      obtain ⟨g1, r, ⟨g2, g3⟩ | ⟨g2, g3⟩⟩ := hm.ss _ _ _ _ _ _ _ _ _ _ hl hu hv
      · subst g1 g2 g3
        have g4 := (hm.sstr _ _ _ _ _ hu).1; have g5 := (hm.sstr _ _ _ _ _ hv).1
        subst g4 g5
        exact k hl hu hv
      · subst g1 g2 g3
        have g4 := (hm.sstr _ _ _ _ _ hu).1; have g5 := (hm.sstr _ _ _ _ _ hv).1
        subst g4 g5
        exact k hl.symm hv hu

end LargeTrees.LongChains
