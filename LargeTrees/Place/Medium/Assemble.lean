import LargeTrees.Place.AttachLeaves
import LargeTrees.Place.BulkGlue
import LargeTrees.Place.CoreTests
import LargeTrees.Place.Medium.Colouring

/-!
# From the core to the stage

`med_assemble`: start leaves, chosen bulk pieces and repairs over the placed core give a valid labelling that uses every long length, and every object where the
labelling disagrees with the draw `G₀` lies in the core, close to an end, at a repair, or was left uncovered by the pieces.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function LargeTrees.Place.Med
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {C Z : Finset (Fin (m+1))} {fc k₀ : Fin (m+1) → Fin (m+1)}

/-- Hypotheses of `start_place`. -/
structure Strt (G : SimpleGraph (Fin (m+1))) (C : Finset (Fin (m+1))) (fc : Fin (m+1) → Fin (m+1)) (E e : ℕ) (u w x v : Fin (m+1)) (B : ℕ → Finset (Fin (m+1)))
    (Lv : Fin (m+1) → Finset (Fin (m+1))) : Prop where
  e1 : 1 ≤ e
  e2 : e ≤ 2
  mu : u ∈ C
  mw : w ∈ C
  mx : x ∈ C
  mv : v ∈ C
  uw : G.Adj u w
  wx : G.Adj w x
  fu : (fc u).val = 0
  fw : (fc w).val = m
  fx : (fc x).val = e
  fv : (fc v).val = m - e
  huv : u ≠ v
  hL : ∀ y, ∀ l ∈ Lv y, l ∉ C ∧ G.Adj l y ∧ ∀ z, G.Adj l z → z = y
  Lu : 65536 ≤ (Lv u).card
  Lv' : 65536 ≤ (Lv v).card
  hB : ∀ h < 2*E, 256 * ro h ≤ ∑ s ∈ B h, (Lv s).card ∧ (∀ s ∈ B h, fc s ∈ Ow m h) ∧ u ∉ B h ∧ v ∉ B h
  hBd : ∀ h < 2*E, ∀ h' < 2*E, h ≠ h' → Disjoint (B h) (B h')
  hBC : ∀ h < 2*E, B h ⊆ C
  av : ∀ y ∈ C, y ≠ u → y ≠ w → y ≠ x → y ≠ v → ((fc y).val < 65536 * 2^E → ¬ Sl (fc y).val) ∧ (m - (fc y).val < 49152 * 2^E → ¬ Sr (m - (fc y).val))

variable {L w : ℕ} {Lf Bk Rv : Type} [Fintype Lf] [Fintype Bk] {S : Blk Lf} {lv pa : Lf → Fin (m+1)} {bv : Bk → ℕ → Fin (m+1)} {J J₀ H : ℕ} {T Ψ : ℕ → ℝ}

omit [Fintype Lf] [Fintype Bk] in
theorem Geo.grow (h : Geo G C fc S L lv pa bv) (hk : Set.EqOn k₀ fc ↑C) {Lv : Fin (m+1) → Finset (Fin (m+1))} (hL : ∀ y, ∀ l ∈ Lv y, l ∉ C ∧ G.Adj l y ∧ ∀ z, G.Adj l z → z = y)
    (hZ : ∀ l ∈ Z, ∃ y ∈ C, l ∈ Lv y) (hlv : ∀ l y, lv l ∉ Lv y) : Geo G (C ∪ Z) k₀ S L lv pa bv where
  lvi := h.lvi
  lv0 l hl := (mem_union.1 hl).elim (h.lv0 l) fun hl => by obtain ⟨y, _, h1⟩ := hZ _ hl; exact hlv l y h1
  pa0 l := mem_union_left _ (h.pa0 l)
  adj := h.adj
  only := h.only
  lab l := by rw [hk (mem_coe.2 (h.pa0 l))]; exact h.lab l
  bvi := h.bvi
  bv0 β i hi hb := (mem_union.1 hb).elim (h.bv0 β i hi) fun hb => by
    obtain ⟨y, hy, h1⟩ := hZ _ hb
    exact (h.bonly β i hi y (hL y _ h1).2.1).1 hy
  badj := h.badj
  bonly β i hi z hz := ⟨fun h1 => (mem_union.1 h1).elim (h.bonly β i hi z hz).1 fun h1 => by
    obtain ⟨y, hy, h2⟩ := hZ _ h1
    have h3 := (hL y _ h2).2.2 _ hz.symm
    exact h.bv0 β i hi (h3 ▸ hy), (h.bonly β i hi z hz).2⟩

/-- Long lengths left over by the pieces. -/
def Miss (J J₀ : ℕ) (U : Finset (Nm m)) {E : Type} (O : E → Finset (Nm m)) (M : Finset E) : Finset ℕ :=
  (range (m+1)).filter fun d => m < d + J ∧ d + J₀ ≤ m ∧ (ob 2 d : Nm m) ∉ U ∧ ∀ e ∈ M, (ob 2 d : Nm m) ∉ O e

theorem mem_Uo1 {f : Fin (m+1) → Fin (m+1)} {y : Fin (m+1)} : ((1 : Fin 3), y) ∈ Uo G C f ↔ y ∈ C.image f := by
  rw [Uo, mem_filter]
  exact ⟨fun h => h.2.elim (fun h => h.2) fun h => absurd h.1 (show ¬ (1 : Fin 3) = 2 by decide), fun h => ⟨mem_univ _, .inl ⟨rfl, h⟩⟩⟩
theorem mem_Uo2 {f : Fin (m+1) → Fin (m+1)} {d : Fin (m+1)} : ((2 : Fin 3), d) ∈ Uo G C f ↔ d.val ∈ lengths G C f := by
  rw [Uo, mem_filter]
  exact ⟨fun h => h.2.elim (fun h => absurd h.1 (show ¬ (2 : Fin 3) = 1 by decide)) fun h => h.2, fun h => ⟨mem_univ _, .inr ⟨rfl, h⟩⟩⟩

theorem mem_Uol {f : Fin (m+1) → Fin (m+1)} {d : ℕ} (h : d ≤ m) : (ob 2 d : Nm m) ∈ Uo G C f ↔ d ∈ lengths G C f := by
  have h1 : (ob 2 d : Nm m) = ((2 : Fin 3), (⟨d, Nat.lt_succ_of_le h⟩ : Fin (m+1))) := Prod.ext rfl (Fin.ext (ob_val h))
  rw [h1]; exact mem_Uo2

theorem mem_Miss {U : Finset (Nm m)} {E : Type} {O : E → Finset (Nm m)} {M : Finset E} {d : ℕ} : d ∈ Miss J J₀ U O M ↔
    d ≤ m ∧ m < d + J ∧ d + J₀ ≤ m ∧ (ob 2 d : Nm m) ∉ U ∧ ∀ e ∈ M, (ob 2 d : Nm m) ∉ O e := by
  unfold Miss; rw [mem_filter, mem_range, Nat.lt_succ_iff]

/-- **Assembly.** -/
theorem med_assemble {E e : ℕ} (hE : J₀ = 65536 * 2^E) (hJ : J₀ ≤ J) (hm : 2 * J₀ ≤ m) (hf : Valid G C fc) {u w' x v : Fin (m+1)} {B : ℕ → Finset (Fin (m+1))} {Lv : Fin (m+1) → Finset (Fin (m+1))}
    (hs : Strt G C fc E e u w' x v B Lv) (hg : Geo G C fc S L lv pa bv) (hS : S.Ok m L w J H Bk T Ψ) (hlv : ∀ l y, lv l ∉ Lv y)
    {M : Finset (Edg m L w Lf Bk)} (hM : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Idx e ≠ Idx e' ∧ Disjoint (gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E)) e) (gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E)) e'))
    {G₀ : Finset (Nm m)} (hMG : ∀ e ∈ M, ∀ z ∈ gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E)) e, z ∉ G₀) (hN : ∀ z ∈ G₀, ¬ Never m J z)
    {rl rp : Rv → Fin (m+1)} (ri : Injective rl) (rC : ∀ r, rl r ∉ C) (rp0 : ∀ r, rp r ∈ C) (radj : ∀ r, G.Adj (rl r) (rp r)) (ronly : ∀ r z, G.Adj (rl r) z → z = rp r)
    (rL : ∀ r y, rl r ∉ Lv y) (rlv : ∀ r l, rl r ≠ lv l)
    {φ : ℕ → Rv} (p1 : Set.InjOn φ ↑(Miss J J₀ (Uo G C fc) (gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E))) M))
    (p2 : ∀ d ∈ Miss J J₀ (Uo G C fc) (gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E))) M, (fc (rp (φ d))).val + d ≤ m ∧ (ob 1 ((fc (rp (φ d))).val + d) : Nm m) ∈ G₀ ∧
      (ob 1 ((fc (rp (φ d))).val + d) : Nm m) ∉ Uo G C fc ∪ Zo m J₀ (49152 * 2^E))
    (p3 : Set.InjOn (fun d => (fc (rp (φ d))).val + d) ↑(Miss J J₀ (Uo G C fc) (gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E))) M)) :
    ∃ Y f, Valid G Y f ∧ C ⊆ Y ∧ Set.EqOn f fc ↑C ∧ (∀ d, 1 ≤ d → d ≤ m → m < d + J → d ∈ lengths G Y f) ∧
      (∀ y ∈ Y, y ∈ C ∨ (∃ c ∈ C, y ∈ Lv c) ∨ (∃ l, y = lv l) ∨ (∃ β i, i < L ∧ y = bv β i) ∨ ∃ r, y = rl r) ∧
      ∀ z ∈ Vd (rest G Yᶜ f) G₀, z ∈ Uo G C fc ∨ (z.1 = 1 ∧ Nr J₀ z) ∨
        (z.1 = 1 ∧ ∃ d ∈ Miss J J₀ (Uo G C fc) (gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E))) M, z.2.val = (fc (rp (φ d))).val + d) ∨
        (z ∉ G₀ ∧ (∀ e ∈ M, z ∉ gO S (Uo G C fc ∪ Zo m J₀ (49152 * 2^E)) e) ∧ z.1 ≠ 0 ∧ (z.1 = 2 → 1 ≤ z.2.val ∧ z.2.val + J ≤ m)) := by
  have hJ1 : 49152 * 2^E ≤ J₀ := by rw [hE]; exact Nat.mul_le_mul_right _ (by norm_num)
  obtain ⟨Z, k₀, z1, z2, _, z4, z5, z6, z7⟩ := start_place (by rw [← hE]; exact hm) hs.e1 hs.e2 hf hs.mu hs.mw hs.mx hs.mv hs.uw hs.wx hs.fu hs.fw hs.fx hs.fv hs.huv hs.hL hs.Lu hs.Lv' hs.hB hs.hBd hs.hBC hs.av
  rw [← hE] at z5 z6 z7
  set X₀ := Uo G C fc ∪ Zo m J₀ (49152 * 2^E) with hX₀
  -- objects of the start
  have hU : Uo G (C ∪ Z) k₀ ⊆ X₀ := by
    rintro ⟨i, y⟩ hy
    rcases (mem_filter.1 hy).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> subst h1
    · obtain ⟨a, ha, h3⟩ := mem_image.1 h2
      rcases mem_union.1 ha with ha | ha
      · exact mem_union_left _ (mem_Uo1.2 (mem_image.2 ⟨a, ha, by rw [← z2 (mem_coe.2 ha)]; exact h3⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, .inl ⟨rfl, by rw [← h3]; exact z5 a ha⟩⟩)
    · rcases z7 _ h2 with h3 | h3
      · exact mem_union_left _ (mem_Uo2.2 h3)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, .inr ⟨rfl, h3⟩⟩)
  have hU' : Uo G C fc ⊆ Uo G (C ∪ Z) k₀ := by
    rintro ⟨i, y⟩ hy
    rcases (mem_filter.1 hy).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> subst h1
    · obtain ⟨a, ha, h3⟩ := mem_image.1 h2
      exact mem_Uo1.2 (mem_image.2 ⟨a, mem_union_left _ ha, by rw [z2 (mem_coe.2 ha)]; exact h3⟩)
    · obtain ⟨a, ha, h3⟩ := mem_image.1 h2
      exact mem_Uo2.2 (mem_image.2 ⟨a, internal_mono G subset_union_left ha, by rw [← h3]; exact same_length G z2 (mem_coe.2 ha)⟩)
  obtain ⟨Y₁, k₁, b1, b2, b3, b4, b5⟩ := bulk_glue z1 (hg.grow z2 hs.hL z4 hlv) hS hU hM
  have hO {e} (he : e ∈ M) : gO S X₀ e ⊆ Uo G Y₁ k₁ := fun z hz => by rw [b4]; exact mem_union_right _ (mem_biUnion.2 ⟨e, he, hz⟩)
  have hCY : C ⊆ Y₁ := subset_union_left.trans b2
  have hk1 : Set.EqOn k₁ fc ↑C := fun y hy => (b3 (mem_coe.2 (mem_union_left _ (mem_coe.1 hy)))).trans (z2 hy)
  set D := Miss J J₀ (Uo G C fc) (gO S X₀) M with hD
  have hDm {d} (hd : d ∈ D) : d ≤ m ∧ m < d + J ∧ d + J₀ ≤ m ∧ (ob 2 d : Nm m) ∉ Uo G C fc ∧ ∀ e ∈ M, (ob 2 d : Nm m) ∉ gO S X₀ e :=
    mem_Miss.1 hd
  -- a drawn object that the pieces met
  have split {z} (hz : z ∈ Uo G Y₁ k₁) : z ∈ X₀ ∨ ∃ e ∈ M, z ∈ gO S X₀ e := by
    rw [b4] at hz
    rcases mem_union.1 hz with hz | hz
    · exact .inl (hU hz)
    · exact .inr (mem_biUnion.1 hz)
  have hlab {d} (hd : d ∈ D) : ((ob 1 ((fc (rp (φ d))).val + d) : Nm m).2).val = (fc (rp (φ d))).val + d := ob_val (p2 d hd).1
  have hdist {d} (hd : d ∈ D) : distLabel ((ob 1 ((fc (rp (φ d))).val + d) : Nm m).2) (k₁ (rp (φ d))) = d := by
    rw [hk1 (mem_coe.2 (rp0 _))]
    unfold distLabel
    rw [hlab hd]; omega
  have rY (r) : rl r ∉ Y₁ := fun h => by
    rcases b5 _ h with h | ⟨l, h⟩ | ⟨β, i, hi, h⟩
    · rcases mem_union.1 h with h | h
      · exact rC r h
      · obtain ⟨y, _, h1⟩ := z4 _ h; exact rL r y h1
    · exact rlv r l h
    · exact (hg.bonly β i hi _ (h ▸ (radj r))).1 (rp0 r)
  obtain ⟨f, c1, c2, c3, c4⟩ := hang b1 D (n:=fun d => rl (φ d)) (p:=fun d => rp (φ d)) (lb:=fun d => (ob 1 ((fc (rp (φ d))).val + d) : Nm m).2)
    (fun d hd d' hd' h => p1 hd hd' (ri h))
    (fun d _ => ⟨rY _, Subset.antisymm (fun y hy => mem_singleton.2 (ronly _ y ((G.mem_neighborFinset _ _).1 (mem_inter.1 hy).2)))
      (singleton_subset_iff.2 (mem_inter.2 ⟨hCY (rp0 _), (G.mem_neighborFinset _ _).2 (radj _)⟩))⟩)
    (fun d _ d' _ h => rC (φ d') (by have h1 : rl (φ d') = rp (φ d) := ronly _ _ h; rw [h1]; exact rp0 _))
    (fun d hd d' hd' h => p3 hd hd' (by
      have h1 := congrArg Fin.val h
      dsimp only at h1 ⊢
      rwa [hlab (mem_coe.1 hd), hlab (mem_coe.1 hd')] at h1))
    (fun d hd h => by
      have h1 : (ob 1 ((fc (rp (φ d))).val + d) : Nm m) ∈ Uo G Y₁ k₁ := mem_Uo1.2 h
      rcases split h1 with h2 | ⟨e, he, h2⟩
      · exact (p2 d hd).2.2 h2
      · exact hMG e he _ h2 (p2 d hd).2.1)
    (fun d hd d' hd' h => by dsimp only at h; rwa [hdist (mem_coe.1 hd), hdist (mem_coe.1 hd')] at h)
    (fun d hd h => by
      rw [hdist hd] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hDm hd
      have h6 : (ob 2 d : Nm m) ∈ Uo G Y₁ k₁ := (mem_Uol h1).2 h
      rcases split h6 with h7 | ⟨e, he, h7⟩
      · rcases mem_union.1 h7 with h7 | h7
        · exact h4 h7
        · rcases (mem_filter.1 h7).2 with ⟨h8, _⟩ | ⟨_, h8⟩
          · exact absurd h8 (show ¬ (2 : Fin 3) = 1 by decide)
          · rw [ob_val h1] at h8; omega
      · exact h5 e he h7)
  have hlen : lengths G (Y₁ ∪ D.image fun d => rl (φ d)) f = lengths G Y₁ k₁ ∪ D := by
    rw [c4]; congr 1
    ext d
    constructor
    · intro h
      obtain ⟨d', hd', h1⟩ := mem_image.1 h
      rw [hdist hd'] at h1; exact h1 ▸ hd'
    · intro h; exact mem_image.2 ⟨d, h, hdist h⟩
  have long : ∀ d, 1 ≤ d → d ≤ m → m < d + J → d ∈ lengths G (Y₁ ∪ D.image fun d => rl (φ d)) f := by
    intro d _ h2 h3
    rw [hlen]
    have up {h : (ob 2 d : Nm m) ∈ Uo G Y₁ k₁} : d ∈ lengths G Y₁ k₁ ∪ D := mem_union_left _ ((mem_Uol h2).1 h)
    by_cases h4 : m < d + J₀
    · refine up (h:=?_)
      rw [b4]
      exact mem_union_left _ ((mem_Uol h2).2 (z6 d h2 h4))
    by_cases h5 : (ob 2 d : Nm m) ∈ Uo G C fc
    · refine up (h:=?_)
      rw [b4]
      exact mem_union_left _ (hU' h5)
    by_cases h6 : ∃ e ∈ M, (ob 2 d : Nm m) ∈ gO S X₀ e
    · obtain ⟨e, he, h6⟩ := h6
      exact up (h:=hO he h6)
    · push_neg at h6
      exact mem_union_right _ (mem_Miss.2 ⟨h2, h3, Nat.le_of_not_lt h4, h5, h6⟩)
  refine ⟨_, f, c1, hCY.trans subset_union_left, fun y hy => (c2 (mem_coe.2 (hCY (mem_coe.1 hy)))).trans (hk1 hy), long, fun y hy => ?_, ?_⟩
  · rcases mem_union.1 hy with hy | hy
    · rcases b5 y hy with h | h | h
      · rcases mem_union.1 h with h | h
        · exact .inl h
        · exact .inr (.inl (z4 y h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · obtain ⟨d, _, rfl⟩ := mem_image.1 hy
      exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))
  · rintro ⟨i, y⟩ hz
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact absurd rfl (mem_filter.1 hz).2.1
    · have h1 := mem_Vd1.1 hz
      rw [rest_lb, compl_compl] at h1
      by_cases h2 : ((1 : Fin 3), y) ∈ G₀
      · have h3 : y ∈ (Y₁ ∪ D.image fun d => rl (φ d)).image f := Classical.byContradiction fun h3 => h1 ⟨fun _ => h2, fun _ => h3⟩
        obtain ⟨a, ha, h4⟩ := mem_image.1 h3
        rcases mem_union.1 ha with ha | ha
        · have h5 : ((1 : Fin 3), y) ∈ Uo G Y₁ k₁ := mem_Uo1.2 (mem_image.2 ⟨a, ha, by rw [← c2 (mem_coe.2 ha)]; exact h4⟩)
          rcases split h5 with h6 | ⟨e, he, h6⟩
          · rcases mem_union.1 h6 with h6 | h6
            · exact .inl h6
            · refine .inr (.inl ⟨rfl, ?_⟩)
              rcases (mem_filter.1 h6).2 with ⟨_, h7⟩ | ⟨h7, _⟩
              · show min y.val (m - y.val) < J₀
                dsimp only at h7
                omega
              · exact absurd h7 (show ¬ (1 : Fin 3) = 2 by decide)
          · exact absurd h2 (hMG e he _ h6)
        · obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
          refine .inr (.inr (.inl ⟨rfl, d, hd, ?_⟩))
          show y.val = _
          rw [← h4, c3 d hd]; exact hlab hd
      · have h3 : y ∉ (Y₁ ∪ D.image fun d => rl (φ d)).image f := fun h3 => h1 ⟨fun h4 => absurd h3 h4, fun h4 => absurd h4 h2⟩
        refine .inr (.inr (.inr ⟨h2, fun e he h4 => h3 ?_, show (1 : Fin 3) ≠ 0 by decide, fun h4 => absurd h4 (show ¬ (1 : Fin 3) = 2 by decide)⟩))
        obtain ⟨a, ha, h5⟩ := mem_image.1 (mem_Uo1.1 (hO he h4))
        exact mem_image.2 ⟨a, mem_union_left _ ha, by rw [c2 (mem_coe.2 ha)]; exact h5⟩
    · have h1 := mem_Vd2.1 hz
      rw [rest_ln, compl_compl, hlen] at h1
      by_cases h2 : ((2 : Fin 3), y) ∈ G₀
      · have h3 := hN _ h2
        have h4 : 1 ≤ y.val ∧ y.val + J ≤ m := by
          constructor
          · exact Nat.pos_of_ne_zero fun h4 => h3 (.inl h4)
          · exact Nat.le_of_not_lt fun h4 => h3 (.inr ⟨rfl, h4⟩)
        have h5 : y.val ∈ lengths G Y₁ k₁ ∪ D := Classical.byContradiction fun h5 => h1 ⟨fun _ => h2, fun _ => ⟨h4.1, h5⟩⟩
        rcases mem_union.1 h5 with h5 | h5
        · rcases split (mem_Uo2.2 h5) with h6 | ⟨e, he, h6⟩
          · rcases mem_union.1 h6 with h6 | h6
            · exact .inl h6
            · rcases (mem_filter.1 h6).2 with ⟨h7, _⟩ | ⟨_, h7⟩
              · exact absurd h7 (show ¬ (2 : Fin 3) = 1 by decide)
              · dsimp only at h7; omega
          · exact absurd h2 (hMG e he _ h6)
        · have := (hDm h5).2.1; omega
      · have h3 : 1 ≤ y.val ∧ y.val ∉ lengths G Y₁ k₁ ∪ D := Classical.byContradiction fun h3 => h1 ⟨fun h4 => absurd h4 h3, fun h4 => absurd h4 h2⟩
        refine .inr (.inr (.inr ⟨h2, fun e he h4 => h3.2 (mem_union_left _ (mem_Uo2.1 (hO he h4))), show (2 : Fin 3) ≠ 0 by decide, fun _ => ⟨h3.1, Nat.le_of_not_lt fun h4 => ?_⟩⟩))
        exact h3.2 (hlen ▸ long y.val h3.1 (Nat.lt_succ_iff.1 y.2) h4)

end LargeTrees.Place
