import LargeTrees.LongChains.Layout.Bundles
import LargeTrees.LongChains.Layout.TiltedRows

/-!
# Classes 3/4: packing of a layout

**`Lay.pack`**: a layout with any type of bundles packs all links (`RowPk`); links of the rows to the forced part or to constants are the list `conF`. `Lay.row_card`, `Lay.free_card`: numbers of packets of the rows and outside them.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

variable {X R Γ Ix J J₁ E J₀ St : Type} [Fintype X] [Fintype R] [Fintype J] [Fintype J₀] [Fintype St] {F : UF X} {B : Bun J E} {n : ℕ → ℕ} {mJ : ℕ} {fx : R → J₀ → Option ℤ}

theorem cdl {α : Type} [Fintype α] {p : α → Prop} {i j : DecidablePred p} {n : ℕ} (h : (@Finset.filter α p i univ).card ≤ n) : (@Finset.filter α p j univ).card ≤ n := by convert h

omit [Fintype R] [Fintype J₀] [Fintype St] in
/-- Packets of a row of a layout. -/
theorem Lay.row_card {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁} {Z : Bulk R J₀ (EM J₀) St} {q L : ℕ} {hL : 0 < L} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → F.P} {hu : Ix → X} {cr : Ix → R} {Wr : ℕ}
    (ok : Y.Ok F ctr sd) (hbv : ∀ v r, (∃ i σ, Y.st v = .b r i σ) ↔ ∃ i σ, bv r i σ = v ∧ (σ ≠ none → B.ce i)) (hb : ∀ i, Y.base (hu i) = some (cr i)) (w1 : ∀ c, (univ.filter fun v : F.P => Y.base v.1 = some c).card ≤ Wr)
    (ρ : RR Z hL fx q B n mJ) : (univ.filter fun w => Y.pt Z hL fx q B w = some (.row ρ) ∨ ∃ i, (⟨none, cr i⟩ : RR Z hL fx q B n mJ) = ρ ∧ ∃ j : Fin 6, w = hoV Y F hu i j.succ.castSucc).card ≤ wS Wr (3 * Fintype.card J) ρ.1 := by
  obtain ⟨_ | j, ρ⟩ := ρ
  · refine (card_le_card fun w hw => ?_).trans (w1 ρ)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases (mem_filter.1 hw).2 with h | ⟨i, h, j, rfl⟩
    · unfold Lay.pt at h
      rcases e : Y.st w with _ | _ | _ | k | c | ⟨γ, σ, c⟩ | ⟨c, i, e', w'⟩ | ⟨r, i, σ⟩ <;> rw [e] at h <;> cases h
      exacts [ok.base_m e, ok.base_s e, ok.base_t e]
    · cases h; exact hb i
  · refine (card_le_card (t := (univ : Finset (J × Option Bool)).image fun p => bv ⟨j, ρ⟩ p.1 p.2) fun w hw => ?_).trans (card_image_le.trans (le_of_eq ?_))
    · rcases (mem_filter.1 hw).2 with h | ⟨i, h, -⟩
      · unfold Lay.pt at h
        rcases e : Y.st w with _ | _ | _ | k | c | ⟨γ, σ, c⟩ | ⟨c, i, e', w'⟩ | ⟨r, i, σ⟩ <;> rw [e] at h <;> cases h
        obtain ⟨i, σ, h1, -⟩ := (hbv w _).1 ⟨i, σ, e⟩
        exact mem_image.2 ⟨(i, σ), mem_univ _, h1⟩
      · cases h
    · rw [card_univ, Fintype.card_prod, mul_comm]; rfl

omit [Fintype R] [Fintype J] [Fintype J₀] [Fintype St] in
theorem Lay.free_card {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁} {Z : Bulk R J₀ (EM J₀) St} {q L : ℕ} {hL : 0 < L} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {hu : Ix → X} {G₀ : ℕ}
    (ok : Y.Ok F ctr sd) (hz : ∀ i, Y.zk (hu i) = some i) (g : (univ.filter fun v : F.P => Y.st v = .g).card ≤ G₀) :
    (univ.filter fun w => Y.pt Z hL fx q B w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = hoV Y F hu i j.succ.castSucc).card ≤ G₀ := by
  refine (card_le_card fun v hv => ?_).trans g
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨mem_univ _, (pt_none.1 h1).resolve_right fun h => h2 ?_⟩
  obtain ⟨c, i, -, h4, h5, h6⟩ := ok.of_i h
  have hn1 := ok.n1
  refine ⟨i, ⟨v.2.1 - (8*Y.Zb+Y.n₁), by omega⟩, ?_⟩
  show v = F.pk (hu i) (8*Y.Zb + (Y.n₁-1 + (v.2.1 - (8*Y.Zb+Y.n₁) + 1)))
  rw [ok.zki _ _ _ (hz i) h4, show 8*Y.Zb + (Y.n₁-1 + (v.2.1 - (8*Y.Zb+Y.n₁) + 1)) = v.2.1 by omega, UF.pk_self]

omit [Fintype X] in
theorem sa_z {R Γ Ix 𝔹 J : Type} {Y : Lay X R Γ Ix 𝔹 J} {v : F.P} (h : Y.st v = .z) : Y.base v.1 = none := by
  by_contra hb
  obtain ⟨c, hb⟩ := Option.ne_none_iff_exists'.1 hb
  have h : Y.sa v.1 v.2.1 = .z := h
  have h1 : ∀ B p, Y.bs c B p ≠ .z := fun B p h => by
    rcases B with _ | _ | j | γ
    · cases h
    · cases h
    · have h : (if p = 3 ∨ p = 4 then .r j else .g : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
    · have h : (if p = 1 + Y.ep γ then .s γ false c else if p = 5 + Y.ep γ then .s γ true c else .m c : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
  have h2 : ∀ o p, Y.zs c o p ≠ .z := fun o p h => by
    rcases o with _ | j
    · cases h
    · have h : (if p < Y.n₁ then .t c j false (Y.n₁-1-p) else if p < Y.n₁+6 then .i else if p < 2*Y.n₁+6 then .t c j true (p-Y.n₁-6) else .m c : Sts R Γ Ix 𝔹 J) = _ := h
      split_ifs at h
  by_cases hk : v.2.1 < 8*Y.Zb
  · rw [Lay.sa_blk hb hk] at h; exact h1 _ _ h
  · rw [show v.2.1 = 8*Y.Zb + (v.2.1 - 8*Y.Zb) by omega, Lay.sa_zone hb] at h; exact h2 _ _ h

omit [Fintype R] [Fintype J] in
/-- Marked packets linked to the forced part are main packets that are no sides. -/
theorem Lay.Rl.z_m {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → F.P} {rp : ℕ → X × ℕ} {m' : ℕ} {hu : Ix → X} {cr : Ix → R} {γ₀ : Γ} {kB : ℕ}
    (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) {z u : F.P} (h : F.Nbr z u) (hz : Y.st z = .z) (hu' : Y.st u ≠ .g ∧ Y.st u ≠ .z) : ∃ c, Y.st u = .m c := by
  have hb := sa_z hz
  rcases h with h | h
  · rcases rl.nb0 z u h (.inl hb) with h1 | h1 | ⟨-, h1⟩ | ⟨r, i, σ, i', σ', h1, -⟩ | ⟨-, h1⟩ | ⟨⟨c, h1⟩, -⟩
    exacts [absurd (hz.symm.trans h1) (by simp), absurd h1 hu'.1, absurd h1 hu'.2, absurd (hz.symm.trans h1) (by simp), h1, absurd (hz.symm.trans h1) (by simp)]
  · rcases rl.nb0 u z h (.inr hb) with h1 | h1 | ⟨h1, -⟩ | ⟨r, i, σ, i', σ', -, h1⟩ | ⟨-, c, h1⟩ | ⟨h1, -⟩
    exacts [absurd h1 hu'.1, absurd (hz.symm.trans h1) (by simp), absurd h1 hu'.2, absurd (hz.symm.trans h1) (by simp), absurd (hz.symm.trans h1) (by simp), h1]

omit [Fintype R] [Fintype J] in
omit [Fintype J₀] [Fintype St] in
/-- **Packing of a layout.** -/
theorem Lay.pack [Nonempty F.Lk] {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁} {T : Tlt X} {Z : Bulk R J₀ (EM J₀) St} {q L : ℕ} {hL : 0 < L} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → F.P} {bl : (j : Fin mJ) × Fin (n j) → E → F.Lk} {rp : ℕ → X × ℕ} {m' : ℕ} {hu : Ix → X} {cr : Ix → R} {γ₀ : Γ} {kB : ℕ}
    (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) (hj : Nam Y F jv) (hm : Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)))
    (hZ' : ∀ ρ, Z.D ρ = rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ) (bp : BunPk F.la F.lb B bv bl) {S₀ : Finset F.P} (memS : ∀ {v : F.P}, v ∈ S₀ ↔ Y.st v = .z) {q₀ : F.P → ℕ}
    (hfx : fx = conF F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) S₀ q₀) :
    RowPk (cutA F.la F.lb S₀ q₀) (cutB F.la F.lb S₀) (fS (shpS Z hL fx q B n mJ)) (fun ρ => pvS Z hL fx (Y.mrk ctr jv sn) B n mJ bv ρ.1 ρ.2) (fun ρ => lkS F.la F.lb Z hL fx S₀ (Y.mrk ctr jv sn) B n mJ bl ρ.1 ρ.2) := by
  haveI : Nonempty F.P := ⟨F.lb (Classical.arbitrary _)⟩
  have nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u := fun γ σ u h => (rl.nbs γ σ u h).1
  have sv : ∀ {r i σ}, (σ ≠ none → B.ce i) → ∃ i' σ', Y.st (bv r i σ) = .b r i' σ' := fun {r i σ} h => (rl.bst _ r).2 ⟨i, σ, rfl, h⟩
  have mb : ∀ {v : F.P} {r i σ}, Y.st v = .b r i σ → (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = none := fun h => by unfold Lay.mrk; rw [h]
  have mgz : ∀ {v : F.P}, (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) ≠ none → Y.st v ≠ .g ∧ Y.st v ≠ .z := fun h => ⟨fun h1 => h (by unfold Lay.mrk; rw [h1]), fun h1 => h (by unfold Lay.mrk; rw [h1])⟩
  have nbr : ∀ {l : F.Lk} {u v : F.P}, Jn F.la F.lb l u v → F.Nbr u v := fun h => (UF.jn_iff.1 h).imp And.left And.left
  exact shp_pk (Z := Z) (B := B) (n := n) (mJ := mJ) (S₀ := S₀) (q₀ := q₀) hZ' hm (Lay.bulk_dir ok tk hj nbs) bp (fun ρ i σ h => by obtain ⟨_, _, h1⟩ := sv (r := ρ) h; exact mb h1) (fun l u v h h1 ρ i σ h2 e => by
      obtain ⟨_, _, h3⟩ := sv (r := ρ) h2
      rw [← e] at h3
      have h4 : Y.base v.1 = none := sa_b h3
      have h5 := mgz h1
      have h6 : ∃ r i σ, Y.st u = .b r i σ := by
        rcases nbr h with h7 | h7
        · rcases rl.nb0 u v h7 (.inr h4) with h | h | ⟨-, h⟩ | ⟨r, i, σ, _, _, h, -⟩ | ⟨-, _, h⟩ | ⟨-, h⟩
          exacts [absurd h h5.1, absurd (h.symm.trans h3) (by simp), absurd (h.symm.trans h3) (by simp), ⟨_, _, _, h⟩, absurd (h.symm.trans h3) (by simp), absurd (h.symm.trans h3) (by simp)]
        · rcases rl.nb0 v u h7 (.inl h4) with h | h | ⟨h, -⟩ | ⟨r, _, _, i, σ, -, h⟩ | ⟨h, -⟩ | ⟨⟨_, h⟩, -⟩
          exacts [absurd (h.symm.trans h3) (by simp), absurd h h5.1, absurd (h.symm.trans h3) (by simp), ⟨_, _, _, h⟩, absurd (h.symm.trans h3) (by simp), absurd (h.symm.trans h3) (by simp)]
      obtain ⟨r, i, σ, h6⟩ := h6
      exact h1 (mb h6))
    (fun z hz => by unfold Lay.mrk; rw [memS.1 hz])
    (fun ρ i σ h => by
      obtain ⟨_, _, h3⟩ := sv (r := ρ) h
      refine ⟨fun h4 => absurd (h3.symm.trans (memS.1 h4)) (by simp), fun l z hz h4 => ?_⟩
      obtain ⟨c, h5⟩ := rl.z_m (nbr h4) (memS.1 hz) (by rw [h3]; simp)
      exact absurd (h3.symm.trans h5) (by simp))
    (fun u p p' hu h h' => by
      have in1 : ∀ {p : F.Lk × (ℤ ⊕ F.P)} {z : F.P}, F.la p.1 = p.2 → F.lb p.1 = u → p.2.isLeft → z ∈ S₀ → ¬ F.Nbr z u := fun {p z} h1 h2 h3 hz hn => by
        obtain ⟨c, h3⟩ := Sum.isLeft_iff.1 h3
        obtain ⟨y, h4, h5⟩ := UF.la_inl (h1.trans h3)
        obtain ⟨r, h6⟩ := rl.z_m hn (memS.1 hz) (mgz hu)
        have h7 := ok.base_m h6
        rw [← h2, h5] at h7
        obtain ⟨h8, h9⟩ := ok.con _ _ _ h4 h7
        rcases hn with hn | hn
        · rw [← h2] at hn
          exact absurd ((UF.la_inr.2 hn).symm.trans (h1.trans h3)) (by simp)
        · rw [← h2, h5, show F.pk y 0 = F.lst y by unfold UF.lst; rw [h8]] at hn
          obtain ⟨y', h10, rfl⟩ := UF.par_lst.1 hn
          exact h9 y' h10 (memS.1 hz)
      rcases h with ⟨h1, h2, h3⟩ | ⟨z, hz, h1, h2⟩ <;> rcases h' with ⟨h1', h2', h3'⟩ | ⟨z', hz', h1', h2'⟩
      · have e := UF.lb_inj (h2.trans h2'.symm)
        exact Prod.ext e (h1.symm.trans ((congrArg F.la e).trans h1'))
      · exact absurd (nbr h2') (in1 h1 h2 h3 hz')
      · exact absurd (nbr h2) (in1 h1' h2' h3' hz)
      · have h3 := rl.oz u z z' (rl.z_m (nbr h2) (memS.1 hz) (mgz hu)) (memS.1 hz) (memS.1 hz') (nbr h2) (nbr h2')
        subst h3; exact Prod.ext (UF.jn_uq h2 h2') (h1.trans h1'.symm))
    (fun l z u x hz h hx => by
      obtain ⟨c, h1⟩ := rl.z_m (nbr h) (memS.1 hz) (mgz (by rw [hx]; simp))
      rw [mk_m h1] at hx; cases hx; exact ⟨_, rfl⟩) hfx
end LargeTrees.LongChains
