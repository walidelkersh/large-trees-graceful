import LargeTrees.LongChains.Class3.DealCounts
import LargeTrees.LongChains.Hubs.FrozenLinks

/-!
# Class 4: links of the rows with hubs

`Dsg.Wk.card_EdH`: the links inside the rows together with the links to frozen units and to the start. This is `Dsg.Wk.card_Ed_bounds` with the row units that hang on a frozen unit or on the start.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Λ Ix C E J₀ St : Type} [Fintype X] [Fintype R] [Fintype Ix] [Fintype J₀] [Fintype St] {F : UF X} {mJ : ℕ} {n : ℕ → ℕ} {q L : ℕ}
  (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C) {K : Fk C E} {s c₀ m' : ℕ} {ct : ℕ → ℤ} {kB : ℕ}

/-- Row units that hang on the start or on a frozen unit. -/
def Dsg.onZ (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C) (x : X) : Prop := D.base x ≠ none ∧ ((∃ a, F.up x = some (.inl a)) ∨ ∃ y, F.up x = some (.inr y) ∧ D.fz y)

namespace Dsg.Wk
variable {D} (ok : D.Wk K s c₀ m' ct kB) (ml : ∀ u v c, F.Nbr u v → (D.lay K s c₀ m').st u = .z → (D.lay K s c₀ m').st v = .m c → D.fz u.1) {jv : F.P → J₀} {sn : Ix → Bool → St} {q₀ : F.P → ℕ}
include ok

omit [Fintype R] [Fintype Ix] [Fintype J₀] [Fintype St] in
/-- A row unit on the start or on a frozen unit has a link. -/
theorem cx_onZ {x : X} (hx : D.onZ x) : ∃ ρ e, D.base x = some ρ ∧ cxD D K s c₀ m' q L jv sn q₀ ρ (jv (F.pk x 0)) = some e := by
  obtain ⟨ρ, hb⟩ := Option.ne_none_iff_exists'.1 hx.1
  have hv := (ok.st_mb hb).2
  have hmk : ((D.lay K s c₀ m').mrk D.ctr jv sn (F.pk x 0) : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl (jv (F.pk x 0)), none) := by
    unfold Lay.mrk; rw [hv]
  have ex : ∃ p, ConAt F.la F.lb ((D.lay K s c₀ m').mrk D.ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .z) ρ (jv (F.pk x 0)) p := by
    rcases hx.2 with ⟨c, h2⟩ | ⟨y, h2, h3⟩
    · have hne : x ≠ F.x₀ := fun h => by have := (F.top _).2 h; rw [h2] at this; cases this
      refine ⟨(⟨F.pk x 0, fun h => hne (congrArg Sigma.fst h)⟩, .inl c), _, hmk, .inl ⟨?_, rfl, rfl⟩⟩
      show (if (F.pk x 0).2.1 = 0 then (match F.up x with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0 : ℤ ⊕ F.P) else _) = _
      rw [UF.pk_snd (F.pos _), if_pos rfl, h2]
    · obtain ⟨l, h5, h6⟩ := UF.lk_of (F := F) (.inr ⟨y, x, h2, rfl, rfl⟩ : F.Par (F.lst y) (F.pk x 0))
      exact ⟨(l, .inr (F.lst y)), _, hmk, .inr ⟨F.lst y, mem_filter.2 ⟨mem_univ _, ok.st_z.2 (.inr ⟨.inl ⟨F.lst y, (ok.fz1 _ h3).1⟩, h3, .inl rfl⟩)⟩, rfl, .inl ⟨h5, h6⟩⟩⟩
  exact ⟨ρ, _, hb, dif_pos ex⟩

variable (hj : Nam (D.lay K s c₀ m') F jv)
include hj

omit [Fintype Ix] [Fintype St] in
/-- Such units give different links. -/
theorem onZ_le {Kh : ℕ} (eHub : Fin Kh → ℤ) : (univ.filter fun x => D.onZ x).card ≤ Fintype.card (HLk (gbOf (cxD D K s c₀ m' q L jv sn q₀) eHub) (fxOf (cxD D K s c₀ m' q L jv sn q₀) eHub)) := by
  rw [← Fintype.card_coe]
  have key : ∀ x : ↥(univ.filter fun x => D.onZ x), ∃ p : HLk (gbOf (cxD D K s c₀ m' q L jv sn q₀) eHub) (fxOf (cxD D K s c₀ m' q L jv sn q₀) eHub), D.base x.1 = some p.1.1 ∧ p.1.2 = jv (F.pk x.1 0) := fun x => by
    obtain ⟨ρ, e, h1, h2⟩ := ok.cx_onZ (q := q) (L := L) (jv := jv) (sn := sn) (q₀ := q₀) (mem_filter.1 x.2).2
    refine ⟨⟨(ρ, jv (F.pk x.1 0)), ?_⟩, h1, rfl⟩
    have h3 := cx_split (cx := cxD D K s c₀ m' q L jv sn q₀) (eHub := eHub) ρ (jv (F.pk x.1 0))
    rw [h2] at h3
    rcases h4 : gbOf (cxD D K s c₀ m' q L jv sn q₀) eHub ρ (jv (F.pk x.1 0)) with _ | a
    · rw [h4] at h3; exact .inl ⟨e, h3.symm⟩
    · exact .inr ⟨a, rfl⟩
  choose f h1 h2 using key
  refine Fintype.card_le_of_injective f fun x y h => ?_
  have h3 : F.pk x.1 0 = F.pk y.1 0 := hj _ _ (f x).1.1 (ok.st_mb (h1 x)).2 (ok.st_mb (by rw [h]; exact h1 y)).2 ((h2 x).symm.trans ((congrArg (fun p => p.1.2) h).trans (h2 y)))
  exact Subtype.ext (congrArg Sigma.fst h3)

omit [Fintype Ix] [Fintype St] hj in
include ml in
/-- All links: these units and frozen units below the rows. -/
theorem onZ_ge {Kh : ℕ} (eHub : Fin Kh → ℤ) : Fintype.card (HLk (gbOf (cxD D K s c₀ m' q L jv sn q₀) eHub) (fxOf (cxD D K s c₀ m' q L jv sn q₀) eHub)) ≤ (univ.filter fun x => D.onZ x).card + (univ.filter fun x => D.fz x).card := by
  rw [Fintype.card_subtype]
  have key : ∀ p : R × J₀, (∃ e, cxD D K s c₀ m' q L jv sn q₀ p.1 p.2 = some e) → ∃ x : X ⊕ X, (x.elim (fun x => D.onZ x) fun x => D.fz x) ∧ ∃ v : F.P, (D.lay K s c₀ m').st v = .m p.1 ∧ p.2 = jv v ∧ x.elim (fun x => v = F.pk x 0) fun x => F.up x = some (.inr v.1) ∧ v = F.lst v.1 := fun p ⟨e, he⟩ => by
    obtain ⟨v, a1, a2, a3⟩ := cx_some ml he
    have a4 : D.base v.1 = some p.1 := ok.lok.base_m a1
    have a5 : D.base v.1 ≠ none := by rw [a4]; exact Option.some_ne_none _
    rcases a3 with ⟨x, a3, a6⟩ | ⟨θ, a3, -⟩
    · exact ⟨.inl x, ⟨by rw [a3] at a5; exact a5, .inl ⟨e, a6⟩⟩, v, a1, a2, a3⟩
    · have h0 := (ok.fz1 _ θ.2).2.1
      rcases a3 with (⟨x, k, -, h1, h2⟩ | ⟨x, y, h1, h2, h3⟩) | (⟨x, k, -, h1, h2⟩ | ⟨x, y, h1, h2, h3⟩)
      · exact absurd (by rw [h2]; exact (congrArg D.base (congrArg Sigma.fst h1)).symm.trans h0) a5
      · exact ⟨.inl y, ⟨by rw [h3] at a5; exact a5, .inr ⟨x, h1, by have h := θ.2; rwa [show θ.1.1 = x from congrArg Sigma.fst h2] at h⟩⟩, v, a1, a2, h3⟩
      · exact absurd (by rw [h1]; exact (congrArg D.base (congrArg Sigma.fst h2)).symm.trans h0) a5
      · exact ⟨.inr y, by have h := θ.2; rwa [show θ.1.1 = y from congrArg Sigma.fst h3] at h, v, a1, a2, by rw [h2]; exact ⟨h1, rfl⟩⟩
  refine (card_le_card_of_forall_subsingleton (t := (univ.filter fun x => D.onZ x).disjSum (univ.filter fun x => D.fz x))
    (fun p x => ∃ v : F.P, (D.lay K s c₀ m').st v = .m p.1 ∧ p.2 = jv v ∧ x.elim (fun x => v = F.pk x 0) fun x => F.up x = some (.inr v.1) ∧ v = F.lst v.1) (fun p hp => ?_) fun x _ p hp p' hp' => ?_).trans_eq (card_disjSum _ _)
  · obtain ⟨x, h1, h2⟩ := key p (by
      rcases ((@mem_filter _ _ (_) _ _).1 hp).2 with ⟨e, h⟩ | ⟨a, h⟩
      exacts [⟨e, (fxOf_some h).1⟩, ⟨_, (gbOf_some h).1⟩])
    refine ⟨x, ?_, h2⟩
    rcases x with x | x
    · exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩)
    · exact inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h1⟩)
  · obtain ⟨v, a1, a2, a3⟩ := hp.2; obtain ⟨v', b1, b2, b3⟩ := hp'.2
    have e : v = v' := by
      rcases x with x | x
      · exact a3.trans b3.symm
      · obtain ⟨a3, a4⟩ := a3; obtain ⟨b3, b4⟩ := b3
        rw [a3] at b3
        have h : v.1 = v'.1 := Sum.inr.inj (Option.some.inj b3)
        rw [a4, b4, h]
    subst e
    have h := a1.symm.trans b1
    exact Prod.ext (by cases p; cases p'; cases h; rfl) (a2.trans b2.symm)

omit [Fintype St] in
include ml in
/-- **All links of the rows.** `f`: frozen units, `g`: row units below greedy units. -/
theorem card_EdH [Fintype Λ] [Fintype C] [Fintype E] (hK : K.Ok 1200) (hL : 0 < L) (hsn : ∀ x x' c i i' e e', D.base x = some c → D.base x' = some c → D.zk x = some i → D.zk x' = some i' → sn i e = sn i' e' → i = i' ∧ e = e')
    {hh : Ix → X} {cr : Ix → R} (h1 : ∀ i, D.base (hh i) = some (cr i) ∧ D.zk (hh i) = some i) (hn : D.n₁ = q + 14 + 14*L)
    (cm : ∀ γ c, (D.lay K s c₀ m').st (D.ctr γ) = .m c → ∃ x z, D.base x = some c ∧ z < D.Zb ∧ D.bk m' x z = .sd γ) (nbs : ∀ γ σ u, F.Nbr u (D.sd K γ σ) → ∀ γ', D.ctr γ' ≠ u) {Kh : ℕ} (eHub : Fin Kh → ℤ) :
    let Z := (D.lay K s c₀ m').bulk D.tlt D.ctr jv sn q hL
    let NH := Fintype.card (HLk (gbOf (cxD D K s c₀ m' q L jv sn q₀) eHub) (fxOf (cxD D K s c₀ m' q L jv sn q₀) eHub))
    Fintype.card Ix + (Fintype.card Z.Ed + NH) ≤ Z.nl + (univ.filter fun x => D.fz x).card ∧
      Z.nl ≤ (Fintype.card Z.Ed + NH) + Fintype.card Ix + (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .g).card + (univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.gk s c₀ y).card := by
  intro Z NH
  have g1 : _ ≤ NH := ok.onZ_le (q := q) (L := L) (sn := sn) (q₀ := q₀) hj eHub
  have g2 : NH ≤ _ := ok.onZ_ge ml (q := q) (L := L) (sn := sn) (q₀ := q₀) eHub
  have g3 : Z.nl ≤ Fintype.card Z.Ed + Fintype.card Ix + (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .g).card +
      (univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.base y = none).card + (univ.filter fun x : X => D.base x ≠ none ∧ ∃ a, F.up x = some (.inl a)).card := (Dsg.Wk.card_Ed_bounds D ok hK hL hj hsn h1 hn cm nbs).2
  have g4 : Fintype.card Z.Ed = _ := Dsg.Wk.card_Ed_eq D ok hK hL hj hsn hn nbs
  have g5 : Z.nl = _ := Dsg.Wk.nl_card D ok hK hL hj cm (sn := sn) (q := q)
  have g6 : (univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.base y = none).card + (univ.filter fun x : X => D.base x ≠ none ∧ ∃ a, F.up x = some (.inl a)).card ≤
      (univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ D.gk s c₀ y).card + (univ.filter fun x => D.onZ x).card := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun x h h' => by
      obtain ⟨-, y, h2, -⟩ := (mem_filter.1 h).2; obtain ⟨-, a, h3⟩ := (mem_filter.1 h').2; rw [h2] at h3; cases h3)]
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    rcases mem_union.1 hx with h | h
    · obtain ⟨h2, y, h3, h4⟩ := (mem_filter.1 h).2
      by_cases h5 : D.fz y
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2, .inr ⟨y, h3, h5⟩⟩)
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, y, h3, h4, .inr ⟨h5, fun h6 => h2 (ok.sm x y h6 h3), fun r c h6 => ?_⟩⟩)
        rcases (ok.bg x y h3 r c).2 h6 with ⟨r', c', h7⟩ | h7
        · exact h2 (h7 ▸ (ok.cu1 r' c').2.2)
        · exact h2 h7.1
    · obtain ⟨h2, h3⟩ := (mem_filter.1 h).2; exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2, .inl h3⟩)
  -- main packets without a main parent
  obtain ⟨Mset, hM⟩ : ∃ M : Finset F.P, M = univ.filter fun v : F.P => ∃ c, (D.lay K s c₀ m').mn v c := ⟨_, rfl⟩
  have g7 : Fintype.card Ix + (univ.filter fun x => D.onZ x).card ≤ (Mset.filter fun v => ¬ ∃ u, F.Par u v ∧ ∃ c, (D.lay K s c₀ m').mn u c).card := by
    have hl : ∀ i, 8*D.Zb + 2*D.n₁ + 6 < F.len (hh i) := fun i => (ok.ll _ (ok.zk1 _ _ (h1 i).2)).1
    rw [← card_univ, ← card_disjSum]
    refine card_le_card_of_injOn (fun x => x.elim (fun i => F.pk (hh i) (8*D.Zb + 2*D.n₁ + 6)) fun x => F.pk x 0) (fun x hx => ?_) fun x hx x' hx' h => ?_
    · rcases x with i | x
      · have hst : (D.lay K s c₀ m').st (F.pk (hh i) (8*D.Zb + 2*D.n₁ + 6)) = .m (cr i) := by
          rw [Lay.st_pk (hl i), show 8*D.Zb + 2*D.n₁ + 6 = 8*(D.lay K s c₀ m').Zb + (2*D.n₁ + 6) from by change _ = 8*D.Zb + _; omega]
          rw [Lay.sa_zone (Y := D.lay K s c₀ m') (h1 i).1, show (D.lay K s c₀ m').zk (hh i) = some i from (h1 i).2]
          show (if 2*D.n₁ + 6 < D.n₁ then _ else if 2*D.n₁ + 6 < D.n₁ + 6 then _ else if 2*D.n₁ + 6 < 2*D.n₁ + 6 then _ else .m (cr i) : Sts R D.G Ix ((j : Fin mJ) × Fin (n j)) K.J) = _
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hst' : ∀ c, ¬ (D.lay K s c₀ m').mn (F.pk (hh i) (8*D.Zb + 2*D.n₁ + 5)) c := fun c hc => by
          have hn1 : 0 < D.n₁ := ok.z4.2.2
          have htu : (D.lay K s c₀ m').st (F.pk (hh i) (8*D.Zb + 2*D.n₁ + 5)) = .t (cr i) i true (D.n₁ - 1) := by
            have hlt5 : 8*D.Zb + spl D.n₁ true (D.n₁ - 1) + 1 < F.len (hh i) := ok.lok.spl_lt (Y := D.lay K s c₀ m') (h1 i).1 (h1 i).2 (show D.n₁ - 1 < D.n₁ by omega) true
            have heq5 : 8*D.Zb + 2*D.n₁ + 5 = 8*D.Zb + spl D.n₁ true (D.n₁ - 1) := by unfold spl; simp; omega
            rw [heq5, Lay.st_pk (Y := D.lay K s c₀ m') (Nat.lt_of_succ_lt hlt5)]
            exact Lay.Ok.to_t (Y := D.lay K s c₀ m') (h1 i).1 (h1 i).2 (show D.n₁ - 1 < D.n₁ by omega) true
          rcases hc with h | ⟨γ, σ, h⟩ <;> rw [htu] at h <;> cases h
        rw [hM]
        refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, cr i, .inl hst⟩, ?_⟩)
        rintro ⟨u, hu, c, hc⟩
        have h5 : F.Par (F.pk (hh i) (8*D.Zb + 2*D.n₁ + 5)) (F.pk (hh i) (8*D.Zb + 2*D.n₁ + 5 + 1)) := .inl ⟨hh i, _, by have := hl i; omega, rfl, rfl⟩
        rw [UF.par_uniq hu h5] at hc
        exact hst' c hc
      · have h2 := (mem_filter.1 (inr_mem_disjSum.1 (mem_coe.1 hx))).2
        obtain ⟨ρ, hb⟩ := Option.ne_none_iff_exists'.1 h2.1
        rw [hM]
        refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ρ, .inl (ok.st_mb hb).2⟩, ?_⟩)
        rintro ⟨u, hu, c, hc⟩
        have h6 : D.base u.1 = some c := hc.elim (fun h => ok.lok.base_m h) fun ⟨γ, σ, h⟩ => ok.lok.base_s h
        rcases hu with ⟨x', k, h3, -, h4⟩ | ⟨y, x', h3, h4, h5⟩
        · exact absurd (UF.pk_inj (F.pos _) h3 h4).2 (by omega)
        · obtain ⟨rfl, -⟩ := UF.pk_inj (F.pos _) (F.pos _) h5
          rcases h2.2 with ⟨a, h7⟩ | ⟨y', h7, h8⟩
          · rw [h3] at h7; cases h7
          · rw [h3] at h7; cases h7
            have h9 : D.base u.1 = none := by rw [show u.1 = y from congrArg Sigma.fst h4]; exact (ok.fz1 _ h8).2.1
            rw [h9] at h6; cases h6
    · rcases x with i | x <;> rcases x' with i' | x'
      · obtain ⟨h3, -⟩ := UF.pk_inj (hl i) (hl i') h
        have h4 := (h1 i).2; rw [h3, (h1 i').2] at h4
        exact congrArg _ (Option.some.inj h4).symm
      · exact absurd (UF.pk_inj (hl i) (F.pos _) h).2 (by omega)
      · exact absurd (UF.pk_inj (F.pos _) (hl i') h).2 (by omega)
      · exact congrArg _ (UF.pk_inj (F.pos _) (F.pos _) h).1
  have g8 := filter_card_add_filter_neg_card_eq_card (s := Mset) fun v => ∃ u, F.Par u v ∧ ∃ c, (D.lay K s c₀ m').mn u c
  rw [← hM] at g4 g5
  constructor
  · omega
  · omega

end Dsg.Wk
end LargeTrees.LongChains
