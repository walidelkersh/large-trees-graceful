import LargeTrees.LongChains.Class4.LayoutLabelling
import LargeTrees.LongChains.Hubs.FrozenDesignLabels

/-!
# Class 4: links from the rows to frozen units

For a design `D`: a link from a main packet to a label fixed in advance goes to a constant or to a frozen packet (`cx_some`). `Hub`: the frozen packets whose labels are in the list `eHub`.
- `cx_ctr`, `cx_k`: neighbours of hubs are centres of gadgets and carry no tilt;
- `cx_tl`: a tilted unit has a link to a low label;
- `cx_cnt`: links to one label that is not in the list; `cx_all`: all links.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Λ Ix C E J₀ St : Type} {F : UF X} {mJ : ℕ} {n : ℕ → ℕ} {q L : ℕ}

namespace Dsg.Wk
variable {D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C} {K : Fk C E} {s c₀ m' : ℕ} {ct : ℕ → ℤ} {kB : ℕ} [Fintype X] [Fintype R] [Fintype J₀] {jv : F.P → J₀} {sn : Ix → Bool → St} {q₀ : F.P → ℕ}

/-- Labels at the other ends of the links to `S₀` and to constants. -/
abbrev cxD (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C) (K : Fk C E) (s c₀ m' q L : ℕ) (jv : F.P → J₀) (sn : Ix → Bool → St) (q₀ : F.P → ℕ) : R → J₀ → Option ℤ :=
  conF F.la F.lb ((D.lay K s c₀ m').mrk D.ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .z) q₀

variable (ok : D.Wk K s c₀ m' ct kB) (ml : ∀ u v c, F.Nbr u v → (D.lay K s c₀ m').st u = .z → (D.lay K s c₀ m').st v = .m c → D.fz u.1)
include ml

omit [Fintype R] [Fintype J₀] in
/-- **The other end of a link.** -/
theorem cx_some {ρ : R} {i : J₀} {e : ℤ} (h : cxD D K s c₀ m' q L jv sn q₀ ρ i = some e) :
    ∃ v, (D.lay K s c₀ m').st v = .m ρ ∧ i = jv v ∧ ((∃ x, v = F.pk x 0 ∧ F.up x = some (.inl e)) ∨ ∃ θ : D.Fz, F.Nbr θ.1 v ∧ (q₀ θ.1 : ℤ) = e) := by
  unfold cxD conF at h
  split_ifs at h with h1
  obtain ⟨v, h2, h3⟩ := h1.choose_spec
  have h4 : (D.lay K s c₀ m').st v = .m ρ ∧ i = jv v := by
    rcases mk_inl h2 with ⟨a1, a2, -⟩ | ⟨γ, τ, -, -, a3⟩
    · exact ⟨a1, a2⟩
    · cases a3
  refine ⟨v, h4.1, h4.2, ?_⟩
  rcases h3 with ⟨a1, a2, a3⟩ | ⟨z, a1, a2, a3⟩
  · obtain ⟨c, h6⟩ := Sum.isLeft_iff.1 a3
    rw [h6] at h
    obtain ⟨x, h7, h8⟩ := UF.la_inl (a1.trans h6)
    exact .inl ⟨x, a2.symm.trans h8, h7.trans (congrArg _ (congrArg _ (Option.some.inj h)))⟩
  · rw [a2] at h
    have h5 : F.Nbr z v := (UF.jn_iff.1 a3).imp And.left And.left
    exact .inr ⟨⟨z, ml z v ρ h5 (mem_filter.1 a1).2 h4.1⟩, h5, Option.some.inj h⟩

omit [Fintype X] [Fintype R] [Fintype J₀] ml in
include ok in
/-- A row packet next to a frozen packet is the first or last packet of its unit. -/
theorem nbr_end {θ : D.Fz} {v : F.P} (h : F.Nbr θ.1 v) (hb : D.base v.1 ≠ none) : v = F.pk v.1 0 ∨ v = F.lst v.1 := by
  have h0 := (ok.fz1 _ θ.2).2.1
  rcases h with (⟨x, k, -, h1, h2⟩ | ⟨x, y, -, h1, h2⟩) | (⟨x, k, -, h1, h2⟩ | ⟨x, y, -, h1, h2⟩)
  · exact absurd (by rw [h2]; exact (congrArg D.base (congrArg Sigma.fst h1)).symm.trans h0) hb
  · exact .inl (by rw [h2]; rfl)
  · exact absurd (by rw [h1]; exact (congrArg D.base (congrArg Sigma.fst h2)).symm.trans h0) hb
  · exact .inr (by rw [h1]; rfl)

omit [Fintype R] [Fintype J₀] in
include ok in
/-- Row packets with a link are the ends of their units. -/
theorem cx_end {ρ : R} {i : J₀} {e : ℤ} (h : cxD D K s c₀ m' q L jv sn q₀ ρ i = some e) : ∃ v, (D.lay K s c₀ m').st v = .m ρ ∧ i = jv v ∧ D.base v.1 = some ρ ∧ (v = F.pk v.1 0 ∨ v = F.lst v.1) := by
  obtain ⟨v, h1, h2, h3⟩ := cx_some ml h
  have h4 : D.base v.1 = some ρ := ok.lok.base_m h1
  refine ⟨v, h1, h2, h4, ?_⟩
  rcases h3 with ⟨x, h3, -⟩ | ⟨θ, h3, -⟩
  · exact .inl (by rw [h3]; rfl)
  · exact ok.nbr_end h3 (by rw [h4]; exact Option.some_ne_none _)

omit [Fintype R] [Fintype J₀] in
include ok in
/-- **No tilted path packet has a link.** -/
theorem cx_k (hj : Nam (D.lay K s c₀ m') F jv) {v : F.P} {ρ : R} {e : ℤ} (hv : (D.lay K s c₀ m').st v = .m ρ) (h : cxD D K s c₀ m' q L jv sn q₀ ρ (jv v) = some e) : D.tlt.k v ≠ 2 := by
  obtain ⟨v', h1, h2, -, h4⟩ := ok.cx_end ml h
  obtain rfl := hj _ _ _ hv h1 h2
  unfold Tlt.k
  split_ifs with h5 h6
  · norm_num
  · exfalso
    have h7 := (ok.ll _ (ok.tq1 _ h6.1).1).1
    have h8 : v.2.1 = 0 ∨ v.2.1 = F.len v.1 - 1 := by
      rcases h4 with h4 | h4
      · exact .inl (by have := congrArg (fun w : F.P => w.2.1) h4; exact this.trans (UF.pk_snd (F.pos _)))
      · exact .inr (by have := congrArg (fun w : F.P => w.2.1) h4; exact this.trans (UF.pk_snd (UF.lst_lt _)))
    have h9 := ok.z4
    have h10 : v.2.1 = 8*1+1 ∨ v.2.1 = 8*1+3 ∨ v.2.1 = 8*1+5 := h6.2
    omega
  · norm_num

omit [Fintype R] [Fintype J₀] in
include ok in
/-- **Neighbours of hubs are centres of gadgets.** -/
theorem cx_ctr (hj : Nam (D.lay K s c₀ m') F jv) {Hub : D.Fz → Prop} (h1 : ∀ θ, Hub θ → ∀ v, F.Nbr θ.1 v → D.base v.1 ≠ none → ¬ D.lg v.1) {v : F.P} {ρ : R} {e : ℤ} (hv : (D.lay K s c₀ m').st v = .m ρ)
    (h : cxD D K s c₀ m' q L jv sn q₀ ρ (jv v) = some e) (he : ∀ θ : D.Fz, (q₀ θ.1 : ℤ) = e → Hub θ) : ∃ γ, D.ctr γ = v := by
  obtain ⟨v', h2, h3, h4⟩ := cx_some ml h
  obtain rfl := hj _ _ _ hv h2 h3
  have h5' : D.base v.1 = some ρ := ok.lok.base_m hv
  have h5 : D.base v.1 ≠ none := by rw [h5']; exact Option.some_ne_none _
  have h6 : ¬ D.lg v.1 := by
    rcases h4 with ⟨x, h6, h7⟩ | ⟨θ, h6, h7⟩
    · have h8 : v.1 = x := congrArg Sigma.fst h6
      have h9 := ((ok.con x _ h7).2 (h8 ▸ h5)).1
      intro h10; have := (ok.ll _ h10).1; rw [h8] at this; omega
    · exact h1 θ (he θ h7) v h6 h5
  exact ⟨.inl ⟨v, h6⟩, rfl⟩

omit [Fintype R] [Fintype J₀] in
include ok in
/-- **A tilted unit has a link to a low label.** -/
theorem cx_tl (hj : Nam (D.lay K s c₀ m') F jv) {T' : ℤ} (h1 : ∀ x, D.tl x → (∃ c, F.up x = some (.inl c) ∧ c < T') ∨ ∃ θ : D.Fz, F.up x = some (.inr θ.1.1) ∧ F.len θ.1.1 = 1 ∧ (q₀ θ.1 : ℤ) < T') {x : X} {ρ : R} (hx : D.tl x)
    (hv : (D.lay K s c₀ m').st (F.pk x 0) = .m ρ) : ∃ e, cxD D K s c₀ m' q L jv sn q₀ ρ (jv (F.pk x 0)) = some e ∧ e < T' := by
  have hb : D.base x = some ρ := ok.lok.base_m hv
  have hmk : ((D.lay K s c₀ m').mrk D.ctr jv sn (F.pk x 0) : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl (jv (F.pk x 0)), none) := by
    unfold Lay.mrk; rw [hv]
  have ex : ∃ p, ConAt F.la F.lb ((D.lay K s c₀ m').mrk D.ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .z) ρ (jv (F.pk x 0)) p := by
    rcases h1 x hx with ⟨c, h2, -⟩ | ⟨θ, h2, h3, -⟩
    · have hne : x ≠ F.x₀ := fun h => by have := (F.top _).2 h; rw [h2] at this; cases this
      refine ⟨(⟨F.pk x 0, fun h => hne (congrArg Sigma.fst h)⟩, .inl c), _, hmk, .inl ⟨?_, rfl, rfl⟩⟩
      show (if (F.pk x 0).2.1 = 0 then (match F.up x with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0 : ℤ ⊕ F.P) else _) = _
      rw [UF.pk_snd (F.pos _), if_pos rfl, h2]
    · have h4 : θ.1 = F.lst θ.1.1 := (pk_one h3 rfl).trans (by unfold UF.lst; rw [h3])
      obtain ⟨l, h5, h6⟩ := UF.lk_of (F := F) (.inr ⟨θ.1.1, x, h2, h4, rfl⟩ : F.Par θ.1 (F.pk x 0))
      exact ⟨(l, .inr θ.1), _, hmk, .inr ⟨θ.1, mem_filter.2 ⟨mem_univ _, ok.st_z.2 (.inr ⟨.inl ⟨θ.1, (ok.fz1 _ θ.2).1⟩, θ.2, .inl rfl⟩)⟩, rfl, .inl ⟨h5, h6⟩⟩⟩
  obtain ⟨e, he⟩ : ∃ e, cxD D K s c₀ m' q L jv sn q₀ ρ (jv (F.pk x 0)) = some e := ⟨_, dif_pos ex⟩
  refine ⟨e, he, ?_⟩
  obtain ⟨v, h2, h3, h4⟩ := cx_some ml he
  obtain rfl := hj _ _ _ hv h2 h3
  have hx1 := (ok.tl1 x hx).1
  rcases h1 x hx with ⟨c, h5, h6⟩ | ⟨θ, h5, h6, h7⟩ <;> rcases h4 with ⟨x', h8, h9⟩ | ⟨θ', h8, h9⟩
  · obtain ⟨rfl, -⟩ := UF.pk_inj (F.pos _) (F.pos _) h8
    rw [h5] at h9; cases h9; exact h6
  · exfalso
    rcases h8 with h8 | h8
    · obtain ⟨l, a1, a2⟩ := UF.lk_of h8
      have a3 : F.la l = .inl c := by
        obtain ⟨w, hw⟩ := l
        obtain rfl : w = F.pk x 0 := a2
        show (if (F.pk x 0).2.1 = 0 then (match F.up x with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0 : ℤ ⊕ F.P) else _) = _
        rw [UF.pk_snd (F.pos _), if_pos rfl, h5]
      rw [a1] at a3; cases a3
    · have a4 : F.pk x 0 = F.lst x := by unfold UF.lst; rw [hx1]
      rw [a4] at h8
      obtain ⟨y, a5, a6⟩ := UF.par_lst.1 h8
      exact ((ok.con x c h5).2 (by rw [hb]; exact Option.some_ne_none _)).2 y a5 (by have := θ'.2; rwa [show θ'.1.1 = y from congrArg Sigma.fst a6] at this)
  · obtain ⟨rfl, -⟩ := UF.pk_inj (F.pos _) (F.pos _) h8
    rw [h5] at h9; cases h9
  · have a4 : F.pk x 0 = F.lst x := by unfold UF.lst; rw [hx1]
    have key : θ'.1.1 = θ.1.1 := by
      refine ok.tight x ρ _ _ hb θ'.2 θ.2 ?_ (.inl h5)
      rcases h8 with (⟨x', k, a1, -, a3⟩ | ⟨x', y, a1, a2, a3⟩) | h8
      · exact absurd (UF.pk_inj (F.pos _) a1 a3).2 (by omega)
      · obtain ⟨rfl, -⟩ := UF.pk_inj (F.pos _) (F.pos _) a3
        exact .inl (a1.trans (by rw [show θ'.1.1 = x' from congrArg Sigma.fst a2]))
      · rw [a4] at h8
        obtain ⟨y, a5, a6⟩ := UF.par_lst.1 h8
        exact .inr (by rw [show θ'.1.1 = y from congrArg Sigma.fst a6]; exact a5)
    have a7 : θ'.1 = θ.1 := (pk_one (key ▸ h6) rfl).trans ((congrArg (fun x => F.pk x 0) key).trans (pk_one h6 rfl).symm)
    rw [← h9, a7]; exact h7

omit ml in
omit [Fintype X] [Fintype R] [Fintype J₀] in
/-- Places with a property are at most as many as the row packets that have it. -/
theorem cx_le {S : Finset (R × J₀)} (Q : Finset F.P) (h : ∀ x ∈ S, ∃ v ∈ Q, (D.lay K s c₀ m').st v = .m x.1 ∧ x.2 = jv v) : S.card ≤ Q.card :=
  card_le_card_of_forall_subsingleton (fun x v => (D.lay K s c₀ m').st v = .m x.1 ∧ x.2 = jv v) h fun v _ x hx y hy => by
    have h1 := hx.2.1.symm.trans hy.2.1
    cases x; cases y
    exact Prod.ext (by cases h1; rfl) (hx.2.2.trans hy.2.2.symm)

/-- **Links to one label outside the list.** -/
theorem cx_cnt {Hub : D.Fz → Prop} {dz : ℕ} (h1 : ∀ θ, ¬ Hub θ → (univ.filter fun v => (∃ c, (D.lay K s c₀ m').st v = .m c) ∧ F.Nbr θ.1 v).card ≤ dz) {e : ℤ} (h2 : ∀ x, F.up x = some (.inl e) → D.base x = none) (h3 : ∀ θ : D.Fz, (q₀ θ.1 : ℤ) = e → ¬ Hub θ)
    (inj : ∀ θ θ' : D.Fz, q₀ θ.1 = q₀ θ'.1 → θ = θ') (lok : ∀ (v : F.P) ρ, (D.lay K s c₀ m').st v = .m ρ → D.base v.1 = some ρ) : (univ.filter fun p : R × J₀ => cxD D K s c₀ m' q L jv sn q₀ p.1 p.2 = some e).card ≤ dz := by
  by_cases h : ∃ θ : D.Fz, (q₀ θ.1 : ℤ) = e
  · obtain ⟨θ, hθ⟩ := h
    refine (cx_le (D := D) (K := K) (s := s) (c₀ := c₀) (m' := m') (jv := jv) _ fun x hx => ?_).trans (h1 θ (h3 θ hθ))
    obtain ⟨v, a1, a2, a3⟩ := cx_some ml ((@mem_filter _ _ (_) _ _).1 hx).2
    refine ⟨v, mem_filter.2 ⟨mem_univ _, ⟨_, a1⟩, ?_⟩, a1, a2⟩
    rcases a3 with ⟨y, a3, a4⟩ | ⟨θ', a3, a4⟩
    · have a5 := lok _ _ a1; rw [a3] at a5; exact absurd ((h2 y a4).symm.trans a5) (by simp)
    · rw [inj θ θ' (by exact_mod_cast hθ.trans a4.symm)]; exact a3
  · rw [filter_eq_empty_iff.2 fun x _ hx => ?_]
    · exact Nat.zero_le _
    · obtain ⟨v, a1, a2, a3⟩ := cx_some ml hx
      rcases a3 with ⟨y, a3, a4⟩ | ⟨θ', a3, a4⟩
      · have a5 := lok _ _ a1; rw [a3] at a5; exact absurd ((h2 y a4).symm.trans a5) (by simp)
      · exact h ⟨θ', a4⟩

include ok in
/-- **All links**: at most two for every unit of a row. -/
theorem cx_all {Kh : ℕ} (eHub : Fin Kh → ℤ) : Fintype.card (HLk (gbOf (cxD D K s c₀ m' q L jv sn q₀) eHub) (fxOf (cxD D K s c₀ m' q L jv sn q₀) eHub)) ≤ 2*(univ.filter fun x => D.base x ≠ none).card := by
  rw [Fintype.card_subtype]
  refine (cx_le (D := D) (K := K) (s := s) (c₀ := c₀) (m' := m') (jv := jv) (((univ.filter fun x => D.base x ≠ none).image fun x => F.pk x 0) ∪ (univ.filter fun x => D.base x ≠ none).image fun x => F.lst x) fun x hx => ?_).trans
    ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm))
  obtain ⟨e, he⟩ : ∃ e, cxD D K s c₀ m' q L jv sn q₀ x.1 x.2 = some e := by
    rcases ((@mem_filter _ _ (_) _ _).1 hx).2 with ⟨e, h⟩ | ⟨a, h⟩
    exacts [⟨e, (fxOf_some h).1⟩, ⟨_, (gbOf_some h).1⟩]
  obtain ⟨v, a1, a2, a3, a4⟩ := ok.cx_end ml he
  have a5 : v.1 ∈ univ.filter fun x => D.base x ≠ none := mem_filter.2 ⟨mem_univ _, by rw [a3]; exact Option.some_ne_none _⟩
  exact ⟨v, a4.elim (fun h => mem_union_left _ (mem_image.2 ⟨_, a5, h.symm⟩)) fun h => mem_union_right _ (mem_image.2 ⟨_, a5, h.symm⟩), a1, a2⟩

end Dsg.Wk
end LargeTrees.LongChains
