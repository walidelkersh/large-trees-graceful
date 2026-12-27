import LargeTrees.LongChains.Labelling.RowsAndRepairs
import LargeTrees.LongChains.Rows.FromMarks

/-!
# Classes 3/4: rows with links to vertices that are labelled first

**`RowPkW.con`**: after cutting at `S₀` the rows pack exactly the links inside rows, the links to `S₀` and the links to constants; the last two are requests `Rq.fix` with the label of the other end. (`RowPk.cutS`: the case without such links.)
`conF`, `conL`: label and link of the request at a main packet, read from the marks.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 : Type} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S₀ : Finset V} {q₀ : V → ℕ}

/-- A link to `S₀` after cutting. -/
theorem Jn.cut {l : 𝓛} {z u : V} (h : Jn a b l z u) (hz : z ∈ S₀) (hu : u ∉ S₀) : cutA a b S₀ q₀ l = .inl (q₀ z) ∧ cutB a b S₀ l = u := by
  unfold cutA cutB
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; subst h2; simp [hz, hu]
  · rw [h1]; subst h2; simp [hz, hu]

/-- Other links do not change. -/
theorem cut_id {l : 𝓛} (h : ∀ u, a l = .inr u → (u ∈ S₀ ↔ b l ∈ S₀)) : cutA a b S₀ q₀ l = a l ∧ cutB a b S₀ l = b l := by
  unfold cutA cutB
  rcases ha : a l with c | u
  · exact ⟨rfl, rfl⟩
  · have := h u ha
    by_cases g : u ∈ S₀
    · simp [g, this.1 g]
    · simp [g, mt this.2 g]

/-- Links that still join two packets after cutting are links of the tree. -/
theorem cut_rr {l : 𝓛} {u : V} (h1 : cutA a b S₀ q₀ l = .inr u) : a l = .inr u ∧ cutB a b S₀ l = b l := by
  rcases ha : a l with c' | u'
  · have h5 := cut_id (q₀ := q₀) (S₀ := S₀) (a := a) (b := b) (l := l) fun u hu => by rw [ha] at hu; cases hu
    rw [h5.1, ha] at h1; cases h1
  · by_cases g : u' ∈ S₀ ↔ b l ∈ S₀
    · have h5 := cut_id (q₀ := q₀) (S₀ := S₀) (a := a) (b := b) (l := l) fun u'' hu => by rw [ha] at hu; cases hu; exact g
      rw [h5.1, ha] at h1; exact ⟨h1, h5.2⟩
    · by_cases g1 : u' ∈ S₀
      · have h5 : Jn a b l u' (b l) := .inl ⟨ha, rfl⟩
        rw [(h5.cut (q₀ := q₀) g1 fun g2 => g (iff_of_true g1 g2)).1] at h1; cases h1
      · have h5 : Jn a b l (b l) u' := .inr ⟨ha, rfl⟩
        rw [(h5.cut (q₀ := q₀) (by_contra fun g2 => g (iff_of_false g1 g2)) g1).1] at h1; cases h1

/-- The additional requests do not change the variables of a row. -/
theorem act_con {J Req S : Type} {f : Req → Rq J} {v : S → J} {fx : S → Option ℤ} {i : J} {σ : Option Bool} :
    Act (Sum.elim f fun s => (fx s).elim .no fun e => .fix (v s) none e) i σ ↔ Act f i σ := by
  have lb {c i} : (∃ r, Sum.elim f (fun s => (fx s).elim .no fun e => .fix (v s) none e) r = .lab c i) ↔ ∃ r, f r = .lab c i := by
    constructor
    · rintro ⟨r | s, h1⟩
      · exact ⟨r, h1⟩
      · have h1 : (fx s).elim .no (fun e => .fix (v s) none e) = Rq.lab c i := h1
        rcases h : fx s with _ | e <;> rw [h] at h1 <;> cases h1
    · rintro ⟨r, h1⟩; exact ⟨.inl r, h1⟩
  cases σ with
  | none =>
    constructor
    · rintro ⟨r, c, h⟩; obtain ⟨r', h'⟩ := lb.1 ⟨r, h⟩; exact ⟨r', c, h'⟩
    · rintro ⟨r, c, h⟩; obtain ⟨r', h'⟩ := lb.2 ⟨r, h⟩; exact ⟨r', c, h'⟩
  | some _ => exact lb

/-- **Rows with links to `S₀` or to constants.** `v ρ s`: variable of the possible link `s`, `lc ρ s`: the link, `fx ρ s`: label of its other end. -/
theorem RowPkW.con {𝓡 : Type} {J Req S : 𝓡 → Type} {f : ∀ ρ, Req ρ → Rq (J ρ)} {pv : ∀ ρ, J ρ → Option Bool → V} {lk : ∀ ρ, Req ρ → 𝓛} (pk : RowPkW a b f pv lk) (dj : ∀ ρ i σ, Act (f ρ) i σ → pv ρ i σ ∉ S₀)
    {v : ∀ ρ, S ρ → J ρ} {fx : ∀ ρ, S ρ → Option ℤ} {lc : ∀ ρ, S ρ → 𝓛}
    (hc : ∀ l z ρ i σ, z ∈ S₀ → Act (f ρ) i σ → Jn a b l z (pv ρ i σ) → ∃ s, i = v ρ s ∧ σ = none ∧ fx ρ s = some (q₀ z : ℤ) ∧ l = lc ρ s)
    (hi : ∀ l c ρ i σ, a l = .inl c → Act (f ρ) i σ → b l = pv ρ i σ → ∃ s, i = v ρ s ∧ σ = none ∧ fx ρ s = some c ∧ l = lc ρ s)
    (hr : ∀ ρ s e, fx ρ s = some e → Act (f ρ) (v ρ s) none ∧ ((∃ z ∈ S₀, e = q₀ z ∧ Jn a b (lc ρ s) z (pv ρ (v ρ s) none)) ∨ a (lc ρ s) = .inl e ∧ b (lc ρ s) = pv ρ (v ρ s) none)) :
    RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fun ρ => Sum.elim (f ρ) fun s => (fx ρ s).elim .no fun e => .fix (v ρ s) none e) pv (fun ρ => Sum.elim (lk ρ) (lc ρ)) := by
  obtain ⟨f', hf'⟩ : ∃ f' : ∀ ρ, Req ρ ⊕ S ρ → Rq (J ρ), f' = fun ρ => Sum.elim (f ρ) fun s => (fx ρ s).elim .no fun e => .fix (v ρ s) none e := ⟨_, rfl⟩
  have fl (ρ r) : f' ρ (.inl r) = f ρ r := by rw [hf']; rfl
  have fr (ρ s) : f' ρ (.inr s) = (fx ρ s).elim .no fun e => .fix (v ρ s) none e := by rw [hf']; rfl
  have act {ρ i σ} : Act (f' ρ) i σ ↔ Act (f ρ) i σ := by rw [hf']; exact act_con
  -- links between packets of rows
  have k1 {l ρ i σ ρ' j τ} (h : Act (f ρ) i σ) (h' : Act (f ρ') j τ) (h1 : a l = .inr (pv ρ i σ)) (h2 : b l = pv ρ' j τ) : cutA a b S₀ q₀ l = a l ∧ cutB a b S₀ l = b l :=
    cut_id fun u hu => by rw [h1] at hu; cases hu; rw [h2]; exact iff_of_false (dj _ _ _ h) (dj _ _ _ h')
  rw [← hf']
  refine ⟨fun ρ ρ' i i' σ σ' h1 h2 => pk.inj ρ ρ' i i' σ σ' (act.1 h1) (act.1 h2), fun l c ρ i σ h1 h2 h3 => ?_, fun ρ r i σ c h => ?_, fun ρ r i j σ τ h => ?_, fun l ρ i σ ρ' j τ h1 h2 h3 h4 => ?_⟩
  · have h2 := act.1 h2
    have key : ∀ z, z ∈ S₀ → Jn a b l z (pv ρ i σ) → ∃ ρ₀ q i₀ σ₀, f' ρ₀ q = .fix i₀ σ₀ c ∧ l = Sum.elim (lk ρ₀) (lc ρ₀) q := fun z hz hj => by
      obtain ⟨s, -, -, h5, h6⟩ := hc l z ρ i σ hz h2 hj
      have h7 := (hj.cut (q₀ := q₀) hz (dj _ _ _ h2)).1
      rw [h1] at h7
      exact ⟨ρ, .inr s, v ρ s, none, by rw [fr, h5, Sum.inl.inj h7]; rfl, h6⟩
    rcases ha : a l with c' | u
    · have h5 := cut_id (q₀ := q₀) (S₀ := S₀) (a := a) (b := b) (l := l) fun u hu => by rw [ha] at hu; cases hu
      rw [h5.1, ha] at h1; rw [h5.2] at h3; cases h1
      obtain ⟨s, -, -, h6, h7⟩ := hi l c ρ i σ ha h2 h3
      exact ⟨ρ, .inr s, v ρ s, none, by rw [fr, h6]; rfl, h7⟩
    · by_cases g : u ∈ S₀ ↔ b l ∈ S₀
      · have h5 := cut_id (q₀ := q₀) (S₀ := S₀) (a := a) (b := b) (l := l) fun u' hu => by rw [ha] at hu; cases hu; exact g
        rw [h5.1, ha] at h1; cases h1
      · by_cases g1 : u ∈ S₀
        · have g2 : b l ∉ S₀ := fun g2 => g (iff_of_true g1 g2)
          have h5 : Jn a b l u (b l) := .inl ⟨ha, rfl⟩
          rw [(h5.cut (q₀ := q₀) g1 g2).2] at h3
          exact key u g1 (h3 ▸ h5)
        · have g2 : b l ∈ S₀ := by_contra fun g2 => g (iff_of_false g1 g2)
          have h5 : Jn a b l (b l) u := .inr ⟨ha, rfl⟩
          rw [(h5.cut (q₀ := q₀) g2 g1).2] at h3
          exact key _ g2 (h3 ▸ h5)
  · rcases r with r | s
    · rw [fl] at h
      obtain ⟨h1, h2, h3⟩ := pk.fix ρ r i σ c h
      have h5 := cut_id (q₀ := q₀) (S₀ := S₀) (a := a) (b := b) (l := lk ρ r) fun u hu => by rw [h2] at hu; cases hu
      exact ⟨act.2 h1, h5.1.trans h2, h5.2.trans h3⟩
    · rw [fr] at h
      rcases h1 : fx ρ s with _ | e <;> rw [h1] at h <;> cases h
      obtain ⟨h2, ⟨z, hz, rfl, h3⟩ | ⟨h3, h4⟩⟩ := hr ρ s _ h1
      · have h4 := h3.cut (q₀ := q₀) hz (dj _ _ _ h2)
        exact ⟨act.2 h2, h4.1, h4.2⟩
      · have h5 := cut_id (q₀ := q₀) (S₀ := S₀) (a := a) (b := b) (l := lc ρ s) fun u hu => by rw [h3] at hu; cases hu
        exact ⟨act.2 h2, h5.1.trans h3, h5.2.trans h4⟩
  · rcases r with r | s
    · rw [fl] at h
      obtain ⟨h1, h2, h3⟩ := pk.real ρ r i j σ τ h
      refine ⟨act.2 h1, act.2 h2, ?_⟩
      show (cutA a b S₀ q₀ (lk ρ r) = _ ∧ cutB a b S₀ (lk ρ r) = _) ∨ (cutA a b S₀ q₀ (lk ρ r) = _ ∧ cutB a b S₀ (lk ρ r) = _)
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h5 := k1 h1 h2 h3 h4; rw [h5.1, h5.2]; exact .inl ⟨h3, h4⟩
      · have h5 := k1 h2 h1 h3 h4; rw [h5.1, h5.2]; exact .inr ⟨h3, h4⟩
    · rw [fr] at h
      rcases h1 : fx ρ s with _ | e <;> rw [h1] at h <;> cases h
  · have h1 := act.1 h1; have h2 := act.1 h2
    have h6 := cut_rr h3
    have h5 : a l = .inr (pv ρ i σ) ∧ b l = pv ρ' j τ := ⟨h6.1, h6.2 ▸ h4⟩
    obtain ⟨ρ₀, q, i₀, j₀, σ₀, τ₀, h6, h7⟩ := pk.all l ρ i σ ρ' j τ h1 h2 h5.1 h5.2
    exact ⟨ρ₀, .inl q, i₀, j₀, σ₀, τ₀, by rw [fl]; exact h6, h7⟩

variable {R J₀ St : Type} {q L : ℕ} {hL : 0 < L} {mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)}

/-- The packet `u` has the link `p.1` to the constant or to the vertex of `S₀` given by `p.2`. -/
def LkS (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S₀ : Finset V) (u : V) (p : 𝓛 × (ℤ ⊕ V)) : Prop := (a p.1 = p.2 ∧ b p.1 = u ∧ p.2.isLeft) ∨ ∃ z ∈ S₀, p.2 = .inr z ∧ Jn a b p.1 z u
/-- The main packet `i` of the row `ρ` has such a link. -/
def ConAt (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (S₀ : Finset V) (ρ : R) (i : J₀) (p : 𝓛 × (ℤ ⊕ V)) : Prop := ∃ u, mk u = some (ρ, .inl i, none) ∧ LkS a b S₀ u p
/-- Label at the other end of the link. -/
def conF (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (S₀ : Finset V) (q₀ : V → ℕ) (ρ : R) (i : J₀) : Option ℤ := if h : ∃ p, ConAt a b mk S₀ ρ i p then some (h.choose.2.elim id fun z => (q₀ z : ℤ)) else none
/-- This link. -/
def conL [Nonempty 𝓛] (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (S₀ : Finset V) (ρ : R) (i : J₀) : 𝓛 := if h : ∃ p, ConAt a b mk S₀ ρ i p then h.choose.1 else Classical.arbitrary _

/-- **Main rows with links to `S₀` or to constants.** `one`: a packet has at most one such link, `pos`: only main packets that are no sides have one. -/
theorem Marks.pk_con [Nonempty V] [Nonempty 𝓛] (hm : Marks a b hL mk) {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} (hd : ∀ ρ x y l, mlk a b mk ρ x y l → dir ρ x y ∨ dir ρ y x)
    (dj : ∀ z ∈ S₀, mk z = none) (one : ∀ u p p', mk u ≠ none → LkS a b S₀ u p → LkS a b S₀ u p' → p = p')
    (pos : ∀ l z u x, z ∈ S₀ → Jn a b l z u → mk u = some x → ∃ i, x.2 = (.inl i, none)) :
    RowPk (cutA a b S₀ q₀) (cutB a b S₀) (fun ρ => Sum.elim ((rowM a b hL mk dir ρ).f hL) fun i => (conF a b mk S₀ q₀ ρ i).elim .no fun e => .fix (.inl i) none e) (pvM mk) (fun ρ => Sum.elim (lkM a b hL mk ρ) (conL a b mk S₀ ρ)) := by
  have at' {ρ i p} (h : ConAt a b mk S₀ ρ i p) : conF a b mk S₀ q₀ ρ i = some (p.2.elim id fun z => (q₀ z : ℤ)) ∧ conL a b mk S₀ ρ i = p.1 := by
    have h1 : ∃ p, ConAt a b mk S₀ ρ i p := ⟨p, h⟩
    obtain ⟨u, h3, h4⟩ := h
    obtain ⟨u', h6, h7⟩ := h1.choose_spec
    obtain rfl := hm.inj _ _ _ h3 h6
    have h8 := one u _ _ (by rw [h3]; simp) h7 h4
    unfold conF conL
    rw [dif_pos h1, dif_pos h1, h8]; exact ⟨rfl, rfl⟩
  refine (hm.pk hd).con (S := fun _ => J₀) (v := fun _ i => .inl i) (fun ρ i σ h h1 => ?_) (fun l z ρ i σ hz h hj => ?_) (fun l c ρ i σ hl h hb => ?_) fun ρ i e h => ?_
  · obtain ⟨u, hu⟩ := (hm.act dir ρ i σ).1 h
    have h2 := dj _ h1
    rw [pvM_eq hm hu, hu] at h2; cases h2
  · obtain ⟨u, hu⟩ := (hm.act dir ρ i σ).1 h
    rw [pvM_eq hm hu] at hj
    obtain ⟨i₀, h1⟩ := pos l z u _ hz hj hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have h2 := at' (p := (l, .inr z)) ⟨u, hu, .inr ⟨z, hz, rfl, hj⟩⟩
    exact ⟨i₀, rfl, rfl, h2.1, h2.2.symm⟩
  · obtain ⟨u, hu⟩ := (hm.act dir ρ i σ).1 h
    rw [pvM_eq hm hu] at hb
    obtain ⟨i₀, h1⟩ := hm.ct l c _ hl (by rw [hb]; exact hu)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have h2 := at' (p := (l, .inl c)) ⟨u, hu, .inl ⟨hl, hb, rfl⟩⟩
    exact ⟨i₀, rfl, rfl, h2.1, h2.2.symm⟩
  · by_cases h1 : ∃ p, ConAt a b mk S₀ ρ i p
    · obtain ⟨p, h2⟩ := h1
      have h3 := at' h2
      rw [h3.1] at h
      obtain ⟨u, h5, h6⟩ := h2
      refine ⟨(hm.act dir ρ _ _).2 ⟨u, h5⟩, ?_⟩
      show (∃ z ∈ S₀, e = q₀ z ∧ Jn a b (conL a b mk S₀ ρ i) z (pvM mk ρ (.inl i) none)) ∨ a (conL a b mk S₀ ρ i) = .inl e ∧ b (conL a b mk S₀ ρ i) = pvM mk ρ (.inl i) none
      rw [h3.2, pvM_eq hm h5]
      obtain ⟨l, c | z⟩ := p
      · rcases h6 with ⟨h6, h7, -⟩ | ⟨z, -, h6, -⟩
        · exact .inr ⟨h6.trans (congrArg Sum.inl (Option.some.inj h)), h7⟩
        · cases h6
      · rcases h6 with ⟨-, -, h6⟩ | ⟨z, h6, h7, h8⟩
        · cases h6
        · cases h7; exact .inl ⟨z, h6, (Option.some.inj h).symm, h8⟩
    · unfold conF at h; rw [dif_neg h1] at h; cases h
end LargeTrees.LongChains
