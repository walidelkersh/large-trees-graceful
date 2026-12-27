import LargeTrees.Start.Items
import LargeTrees.Start.Placed

/-!
# Exact periodic start on a tree

`z`: a path with `2N` vertices, `ℓ x`: a leaf at `z (2x)`, `e k`: induced copies of a bounded shape, all without neighbours
in `S`. `tile_start` labels the path, some leaves and parts of the copies so that all deficits below `2N + k₁ W` are used.
-/

noncomputable section

namespace LargeTrees.Start
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding Function LargeTrees.Place
open scoped Classical

variable {m : ℕ} {V Cx : Type} [Fintype V] [DecidableEq V] [Fintype Cx] [DecidableEq Cx]

/-- A path with leaves and separated copies of `P`. -/
structure Board (G : SimpleGraph (Fin (m+1))) (S : Finset (Fin (m+1))) (P : Shape V) (N : ℕ) (B : Finset ℕ)
    (z ℓ : ℕ → Fin (m+1)) (e : Cx → V → Fin (m+1)) : Prop where
  zS : ∀ i < 2*N, z i ∉ S ∧ ∀ y ∈ S, ¬ G.Adj (z i) y
  lS : ∀ x ∈ B, ℓ x ∉ S ∧ ∀ y ∈ S, ¬ G.Adj (ℓ x) y
  eS : ∀ k v, e k v ∉ S ∧ ∀ y ∈ S, ¬ G.Adj (e k v) y
  zz : ∀ i < 2*N, ∀ j < 2*N, z i = z j → i = j
  ll : ∀ x ∈ B, ∀ y ∈ B, ℓ x = ℓ y → x = y
  zl : ∀ i < 2*N, ∀ x ∈ B, z i ≠ ℓ x
  zza : ∀ i < 2*N, ∀ j < 2*N, G.Adj (z i) (z j) ↔ j = i + 1 ∨ i = j + 1
  zla : ∀ i < 2*N, ∀ x ∈ B, G.Adj (z i) (ℓ x) ↔ i = 2*x
  lla : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj (ℓ x) (ℓ y)
  ze : ∀ i < 2*N, ∀ k v, z i ≠ e k v ∧ ¬ G.Adj (z i) (e k v)
  le : ∀ x ∈ B, ∀ k v, ℓ x ≠ e k v ∧ ¬ G.Adj (ℓ x) (e k v)
  inj : ∀ k, Injective (e k)
  sep : ∀ k k', k ≠ k' → ∀ v v', e k v ≠ e k' v' ∧ ¬ G.Adj (e k v) (e k' v')
  adj : ∀ k v v', G.Adj (e k v) (e k v') ↔ (v, v') ∈ P.Ed ∨ (v', v) ∈ P.Ed

/-- Result of the periodic start: `Is` the pieces, `c i` the copy used by `i`. -/
structure TileStart (G : SimpleGraph (Fin (m+1))) (S : Finset (Fin (m+1))) (fS : Fin (m+1) → Fin (m+1)) (P : Shape V)
    (t : ℕ) (T : Finset (Shape.Tile V)) (e₀ : V × V) (M N k₁ I₀ : ℕ) (z ℓ : ℕ → Fin (m+1)) (e : Cx → V → Fin (m+1))
    (F : Finset ℕ) (x X : ℕ → ℕ) (Is : Finset (Itm V)) (c : Itm V → Cx) (Y : Finset (Fin (m+1)))
    (f : Fin (m+1) → Fin (m+1)) : Prop where
  valid : Valid G Y f
  mem : ∀ y, y ∈ Y ↔ y ∈ S ∨ (∃ i < 2*N, z i = y) ∨ (∃ h ∈ F, ℓ (x h) = y) ∨ ∃ i ∈ Is, ∃ v ∈ i.sub e₀, e (c i) v = y
  eqS : ∀ y ∈ S, f y = fS y
  eqz : ∀ i < 2*N, (f (z i)).val = atd m (decide (i%2 = 0)) (i/2)
  eql : ∀ h ∈ F, (f (ℓ (x h))).val = m - (h - x h) ∧ h - x h < 2*N + 2*M
  eqi : ∀ i ∈ Is, ∀ v ∈ i.sub e₀, (f (e (c i) v)).val = atd m (i.sd P v) (i.ps P t N X v)
  len : ∀ d ∈ lengths G Y f, d ∈ lengths G S fS ∨ m < d + (2*N + 2*M + k₁*P.W t)
  cov : ∀ d ≤ m, m < d + (2*N + k₁*P.W t) → d ∈ lengths G Y f
  cinj : ∀ i ∈ Is, ∀ i' ∈ Is, c i = c i' → i = i'

omit [DecidableEq Cx] in
theorem tile_start {G : SimpleGraph (Fin (m+1))} {S : Finset (Fin (m+1))} {fS : Fin (m+1) → Fin (m+1)} {P : Shape V}
    {t : ℕ} {T : Finset (Shape.Tile V)} {e₀ : V × V} {M N k₁ I₀ A J : ℕ} {z ℓ : ℕ → Fin (m+1)} {e : Cx → V → Fin (m+1)}
    {B F : Finset ℕ} {x X : ℕ → ℕ} {Is : Finset (Itm V)} (hB : Board G S P N B z ℓ e) (hBN : ∀ y ∈ B, 2*y ≤ N)
    (hI : Items P t T e₀ M N k₁ I₀ B F x X Is) (hN : 0 < N) (hf : Valid G S fS) (hA : ∀ y ∈ S, (fS y).val ≤ A)
    (hSN : ∀ y ∈ S, N ≤ (fS y).val ∧ (fS y).val % P.K = P.K - 4) (hm : A + 2*J ≤ m)
    (hJ : N + max (2*N + 2*M + k₁*P.W t) (P.K*(P.K*(N + 2*M + 2 + I₀))) < J) (hC : Is.card ≤ Fintype.card Cx)
    (hC0 : 0 < Fintype.card Cx) : ∃ c Y f, TileStart G S fS P t T e₀ M N k₁ I₀ z ℓ e F x X Is c Y f := by
  -- one copy for every piece
  obtain ⟨c, hc⟩ : ∃ c : Itm V → Cx, ∀ i ∈ Is, ∀ i' ∈ Is, c i = c i' → i = i' := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=Is) (β:=Cx) (by rwa [Fintype.card_coe])
    obtain ⟨k⟩ := Fintype.card_pos_iff.1 hC0
    refine ⟨fun i => if h : i ∈ Is then g ⟨i, h⟩ else k, fun i hi i' hi' h => ?_⟩
    simp only [dif_pos hi, dif_pos hi'] at h
    exact congrArg Subtype.val (g.injective h)
  let I : Finset (ℕ ⊕ ℕ ⊕ (Itm V × V)) := (range (2*N)).disjSum (F.disjSum
    ((Is ×ˢ univ).filter fun p => p.2 ∈ p.1.sub e₀))
  let vt : ℕ ⊕ ℕ ⊕ (Itm V × V) → Fin (m+1) := Sum.elim z (Sum.elim (fun h => ℓ (x h)) fun p => e (c p.1) p.2)
  let sd : ℕ ⊕ ℕ ⊕ (Itm V × V) → Bool := Sum.elim (fun i => decide (i%2 = 0)) (Sum.elim (fun _ => false) fun p => p.1.sd P p.2)
  let ps : ℕ ⊕ ℕ ⊕ (Itm V × V) → ℕ := Sum.elim (fun i => i/2) (Sum.elim (fun h => h - x h) fun p => p.1.ps P t N X p.2)
  let Ec : Finset (ℕ ⊕ ℕ ⊕ (Itm V × (V × V))) := (range (2*N-1)).disjSum (F.disjSum
    ((Is ×ˢ P.Ed).filter fun p => p.2.1 ∈ p.1.sub e₀ ∧ p.2.2 ∈ p.1.sub e₀))
  let a : ℕ ⊕ ℕ ⊕ (Itm V × (V × V)) → ℕ ⊕ ℕ ⊕ (Itm V × V) := Sum.elim (fun j => .inl (if j%2 = 0 then j else j+1))
    (Sum.elim (fun h => .inl (2*x h)) fun p => .inr (.inr (p.1, if p.1.sd P p.2.1 then p.2.1 else p.2.2)))
  let b : ℕ ⊕ ℕ ⊕ (Itm V × (V × V)) → ℕ ⊕ ℕ ⊕ (Itm V × V) := Sum.elim (fun j => .inl (if j%2 = 0 then j+1 else j))
    (Sum.elim (fun h => .inr (.inl h)) fun p => .inr (.inr (p.1, if p.1.sd P p.2.1 then p.2.2 else p.2.1)))
  have I1 {i} : (.inl i : ℕ ⊕ ℕ ⊕ (Itm V × V)) ∈ I ↔ i < 2*N := by rw [inl_mem_disjSum, mem_range]
  have I2 {h} : (.inr (.inl h) : ℕ ⊕ ℕ ⊕ (Itm V × V)) ∈ I ↔ h ∈ F := by rw [inr_mem_disjSum, inl_mem_disjSum]
  have I3 {p} : (.inr (.inr p) : ℕ ⊕ ℕ ⊕ (Itm V × V)) ∈ I ↔ p.1 ∈ Is ∧ p.2 ∈ p.1.sub e₀ := by
    rw [inr_mem_disjSum, inr_mem_disjSum, mem_filter, mem_product]; simp only [mem_univ, and_true]
  have E1 {i} : (.inl i : ℕ ⊕ ℕ ⊕ (Itm V × (V × V))) ∈ Ec ↔ i < 2*N-1 := by rw [inl_mem_disjSum, mem_range]
  have E2 {h} : (.inr (.inl h) : ℕ ⊕ ℕ ⊕ (Itm V × (V × V))) ∈ Ec ↔ h ∈ F := by rw [inr_mem_disjSum, inl_mem_disjSum]
  have E3 {p} : (.inr (.inr p) : ℕ ⊕ ℕ ⊕ (Itm V × (V × V))) ∈ Ec ↔
      (p.1 ∈ Is ∧ p.2 ∈ P.Ed) ∧ p.2.1 ∈ p.1.sub e₀ ∧ p.2.2 ∈ p.1.sub e₀ := by
    rw [inr_mem_disjSum, inr_mem_disjSum, mem_filter, mem_product]
  have xB {h} (hh : h ∈ F) : x h ∈ B := hI.xB h hh
  have xN {h} (hh : h ∈ F) : 2*x h ≤ N := hBN _ (xB hh)
  have xi {h h'} (hh : h ∈ F) (hh' : h' ∈ F) (he : x h = x h') : h = h' := by
    rcases lt_trichotomy h h' with h1 | h1 | h1
    · exact absurd he (hI.xx h hh h' hh' h1).ne'
    · exact h1
    · exact absurd he (hI.xx h' hh' h hh h1).ne
  have lf {h} (hh : h ∈ F) : N ≤ h - x h ∧ h - x h < 2*N + 2*M ∧ x h + (h - x h) = h := by
    have := hI.F1 h hh; have := xN hh; omega
  have s1 (j : ℕ) : ps (a (.inl j)) + ps (b (.inl j)) = j := by
    show (if j%2 = 0 then j else j+1)/2 + (if j%2 = 0 then j+1 else j)/2 = j
    split <;> omega
  have s2 {h} (hh : h ∈ F) : ps (a (.inr (.inl h))) + ps (b (.inr (.inl h))) = h := by
    show 2*x h/2 + (h - x h) = h
    have := lf hh; omega
  have s3 (p : Itm V × (V × V)) : ps (a (.inr (.inr p))) + ps (b (.inr (.inr p))) =
      p.1.ps P t N X p.2.1 + p.1.ps P t N X p.2.2 := by
    show p.1.ps P t N X (if p.1.sd P p.2.1 then p.2.1 else p.2.2) + p.1.ps P t N X (if p.1.sd P p.2.1 then p.2.2 else p.2.1) = _
    split
    · rfl
    · exact add_comm _ _
  have bd {i v} (hi : i ∈ Is) (hv : v ∈ i.sub e₀) := hI.bd i hi v hv
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_placed (I:=I) (vt:=vt) (sd:=sd) (ps:=ps) (Ec:=Ec) (a:=a) (b:=b) (J:=J) hf hA hm
    (by
      rintro (i | h | ⟨i, v⟩) hi (j | h' | ⟨j, v'⟩) hj he
      · rw [hB.zz i (I1.1 hi) j (I1.1 hj) he]
      · exact (hB.zl i (I1.1 hi) _ (xB (I2.1 hj)) he).elim
      · exact ((hB.ze i (I1.1 hi) _ _).1 he).elim
      · exact (hB.zl j (I1.1 hj) _ (xB (I2.1 hi)) he.symm).elim
      · rw [xi (I2.1 hi) (I2.1 hj) (hB.ll _ (xB (I2.1 hi)) _ (xB (I2.1 hj)) he)]
      · exact ((hB.le _ (xB (I2.1 hi)) _ _).1 he).elim
      · exact ((hB.ze j (I1.1 hj) _ _).1 he.symm).elim
      · exact ((hB.le _ (xB (I2.1 hj)) _ _).1 he.symm).elim
      · have he : e (c i) v = e (c j) v' := he
        have h1 : c i = c j := Classical.byContradiction fun h1 => (hB.sep _ _ h1 v v').1 he
        rw [h1] at he
        rw [hc i (I3.1 hi).1 j (I3.1 hj).1 h1, hB.inj _ he])
    (by
      rintro (i | h | ⟨i, v⟩) hi
      exacts [(hB.zS i (I1.1 hi)).1, (hB.lS _ (xB (I2.1 hi))).1, (hB.eS _ _).1])
    (by
      rintro (i | h | ⟨i, v⟩) hi
      · have := I1.1 hi
        show i/2 < J
        omega
      · have := lf (I2.1 hi)
        show h - x h < J
        omega
      · have h9 : i.ps P t N X v ≤ _ := (bd (I3.1 hi).1 (I3.1 hi).2).2
        show i.ps P t N X v < J
        omega)
    (by
      rintro (i | h | ⟨i, v⟩) hi (j | h' | ⟨j, v'⟩) hj hs hp
      · have hs : decide (i%2 = 0) = decide (j%2 = 0) := hs
        have hp : i/2 = j/2 := hp
        have hs := decide_eq_decide.1 hs
        rw [show i = j by omega]
      · have := I1.1 hi
        have := lf (I2.1 hj)
        have hp : i/2 = h' - x h' := hp
        omega
      · have := I1.1 hi
        have := (bd (I3.1 hj).1 (I3.1 hj).2).1
        have hp : i/2 = j.ps P t N X v' := hp
        simp only at this; omega
      · have := I1.1 hj
        have := lf (I2.1 hi)
        have hp : h - x h = j/2 := hp
        omega
      · have hp : h - x h = h' - x h' := hp
        have a1 := I2.1 hi; have a2 := I2.1 hj
        have := lf a1; have := lf a2
        rcases lt_trichotomy h h' with h1 | h1 | h1
        · have := hI.xx h a1 h' a2 h1; omega
        · rw [h1]
        · have := hI.xx h' a2 h a1 h1; omega
      · exact (hI.leaf j (I3.1 hj).1 v' (I3.1 hj).2 (Eq.symm hs) h (I2.1 hi) (Eq.symm hp)).elim
      · have := I1.1 hj
        have := (bd (I3.1 hi).1 (I3.1 hi).2).1
        have hp : i.ps P t N X v = j/2 := hp
        simp only at this; omega
      · exact (hI.leaf i (I3.1 hi).1 v (I3.1 hi).2 hs h' (I2.1 hj) hp).elim
      · obtain ⟨h1, h2⟩ := hI.lab i (I3.1 hi).1 j (I3.1 hj).1 v (I3.1 hi).2 v' (I3.1 hj).2 hs hp
        rw [h1, h2])
    (by
      rintro (j | h | ⟨i, g⟩) hk
      · have h1 := E1.1 hk
        by_cases h2 : j%2 = 0
        · have e1 : a (.inl j) = .inl j := congrArg Sum.inl (if_pos h2)
          have e2 : b (.inl j) = .inl (j+1) := congrArg Sum.inl (if_pos h2)
          rw [e1, e2]
          exact ⟨I1.2 (by omega), I1.2 (by omega), decide_eq_true h2, decide_eq_false (by omega),
            (hB.zza j (by omega) (j+1) (by omega)).2 (.inl rfl)⟩
        · have e1 : a (.inl j) = .inl (j+1) := congrArg Sum.inl (if_neg h2)
          have e2 : b (.inl j) = .inl j := congrArg Sum.inl (if_neg h2)
          rw [e1, e2]
          exact ⟨I1.2 (by omega), I1.2 (by omega), decide_eq_true (by omega), decide_eq_false h2,
            (hB.zza (j+1) (by omega) j (by omega)).2 (.inr rfl)⟩
      · have h1 := E2.1 hk
        have h2 := xN h1
        exact ⟨I1.2 (by omega), I2.2 h1, decide_eq_true (by omega), rfl, (hB.zla _ (by omega) _ (xB h1)).2 rfl⟩
      · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E3.1 hk
        have h5 := hI.opp i h1 g h2 h3 h4
        by_cases h6 : i.sd P g.1 = true
        · have e1 : a (.inr (.inr (i, g))) = .inr (.inr (i, g.1)) := congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_pos h6)
          have e2 : b (.inr (.inr (i, g))) = .inr (.inr (i, g.2)) := congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_pos h6)
          rw [e1, e2]
          refine ⟨I3.2 ⟨h1, h3⟩, I3.2 ⟨h1, h4⟩, h6, ?_, (hB.adj _ _ _).2 (.inl h2)⟩
          rw [h6] at h5
          exact Bool.eq_false_iff.2 fun h7 => h5 h7.symm
        · have e1 : a (.inr (.inr (i, g))) = .inr (.inr (i, g.2)) := congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_neg h6)
          have e2 : b (.inr (.inr (i, g))) = .inr (.inr (i, g.1)) := congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_neg h6)
          rw [e1, e2]
          have h7 := Bool.eq_false_iff.2 h6
          refine ⟨I3.2 ⟨h1, h4⟩, I3.2 ⟨h1, h3⟩, ?_, h7, (hB.adj _ _ _).2 (.inr h2)⟩
          rw [h7] at h5
          exact Bool.eq_true_of_not_eq_false fun h8 => h5 h8.symm)
    (by
      have pp {i j} (hi : i < 2*N) (hj : j < 2*N) (h : j = i + 1) : ∃ k ∈ Ec,
          ((.inl i : ℕ ⊕ ℕ ⊕ (Itm V × V)) = a k ∧ .inl j = b k) ∨ (.inl i = b k ∧ .inl j = a k) := by
        subst h
        refine ⟨.inl i, E1.2 (by omega), ?_⟩
        by_cases h2 : i%2 = 0
        · exact .inl ⟨congrArg Sum.inl (if_pos h2).symm, congrArg Sum.inl (if_pos h2).symm⟩
        · exact .inr ⟨congrArg Sum.inl (if_neg h2).symm, congrArg Sum.inl (if_neg h2).symm⟩
      have cc {i} (hi : i ∈ Is) {v v'} (hv : v ∈ i.sub e₀) (hv' : v' ∈ i.sub e₀) (h : (v, v') ∈ P.Ed) : ∃ k ∈ Ec,
          ((.inr (.inr (i, v)) : ℕ ⊕ ℕ ⊕ (Itm V × V)) = a k ∧ .inr (.inr (i, v')) = b k) ∨
            (.inr (.inr (i, v)) = b k ∧ .inr (.inr (i, v')) = a k) := by
        refine ⟨.inr (.inr (i, (v, v'))), E3.2 ⟨⟨hi, h⟩, hv, hv'⟩, ?_⟩
        by_cases h6 : i.sd P v = true
        · exact .inl ⟨congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_pos h6).symm,
            congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_pos h6).symm⟩
        · exact .inr ⟨congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_neg h6).symm,
            congrArg (fun v => Sum.inr (Sum.inr (i, v))) (if_neg h6).symm⟩
      rintro (i | h | ⟨i, v⟩) hi (j | h' | ⟨j, v'⟩) hj had
      · rcases (hB.zza i (I1.1 hi) j (I1.1 hj)).1 had with h1 | h1
        · exact pp (I1.1 hi) (I1.1 hj) h1
        · obtain ⟨k, hk, h2⟩ := pp (I1.1 hj) (I1.1 hi) h1
          exact ⟨k, hk, h2.symm.imp And.symm And.symm⟩
      · have h1 := (hB.zla i (I1.1 hi) _ (xB (I2.1 hj))).1 had
        exact ⟨.inr (.inl h'), E2.2 (I2.1 hj), .inl ⟨congrArg Sum.inl h1, rfl⟩⟩
      · exact ((hB.ze i (I1.1 hi) _ _).2 had).elim
      · have h1 := (hB.zla j (I1.1 hj) _ (xB (I2.1 hi))).1 had.symm
        exact ⟨.inr (.inl h), E2.2 (I2.1 hi), .inr ⟨rfl, congrArg Sum.inl h1⟩⟩
      · exact (hB.lla _ (xB (I2.1 hi)) _ (xB (I2.1 hj)) had).elim
      · exact ((hB.le _ (xB (I2.1 hi)) _ _).2 had).elim
      · exact ((hB.ze j (I1.1 hj) _ _).2 had.symm).elim
      · exact ((hB.le _ (xB (I2.1 hj)) _ _).2 had.symm).elim
      · have had : G.Adj (e (c i) v) (e (c j) v') := had
        have h1 : c i = c j := Classical.byContradiction fun h1 => (hB.sep _ _ h1 v v').2 had
        obtain rfl := hc i (I3.1 hi).1 j (I3.1 hj).1 h1
        rcases (hB.adj _ _ _).1 had with h2 | h2
        · exact cc (I3.1 hi).1 (I3.1 hi).2 (I3.1 hj).2 h2
        · obtain ⟨k, hk, h3⟩ := cc (I3.1 hi).1 (I3.1 hj).2 (I3.1 hi).2 h2
          exact ⟨k, hk, h3.symm.imp And.symm And.symm⟩)
    (by
      rintro (i | h | ⟨i, v⟩) hi
      exacts [(hB.zS i (I1.1 hi)).2, (hB.lS _ (xB (I2.1 hi))).2, (hB.eS _ _).2])
    (by
      rintro (j | h | p) hk (j' | h' | p') hk' he
      · rw [s1, s1] at he; rw [he]
      · rw [s1, s2 (E2.1 hk')] at he
        have := E1.1 hk; have := hI.F1 h' (E2.1 hk'); omega
      · rw [s1, s3] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E3.1 hk'
        have := E1.1 hk; have := (hI.lenF _ h1 _ h2 h3 h4).2.1; omega
      · rw [s1, s2 (E2.1 hk)] at he
        have := E1.1 hk'; have := hI.F1 h (E2.1 hk); omega
      · rw [s2 (E2.1 hk), s2 (E2.1 hk')] at he; rw [he]
      · rw [s2 (E2.1 hk), s3] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E3.1 hk'
        exact ((hI.lenF _ h1 _ h2 h3 h4).1 (he ▸ E2.1 hk)).elim
      · rw [s1, s3] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E3.1 hk
        have := E1.1 hk'; have := (hI.lenF _ h1 _ h2 h3 h4).2.1; omega
      · rw [s2 (E2.1 hk'), s3] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E3.1 hk
        exact ((hI.lenF _ h1 _ h2 h3 h4).1 (he.symm ▸ E2.1 hk')).elim
      · rw [s3, s3] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E3.1 hk
        obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := E3.1 hk'
        obtain ⟨h5, h6⟩ := hI.len _ h1 _ h1' _ h2 _ h2' h3 h4 h3' h4' he
        rw [Prod.ext h5 h6])
    (by
      rintro y hy (i | h | ⟨i, v⟩) hi hs hp
      · have := (hSN y hy).1
        have := I1.1 hi
        have hp : i/2 = (fS y).val := hp
        omega
      · exact Bool.false_ne_true hs
      · have hp : i.ps P t N X v = (fS y).val := hp
        exact (hI.dg i (I3.1 hi).1 v (I3.1 hi).2).2 hs (by rw [hp]; exact (hSN y hy).2))
  refine ⟨c, _, f, ⟨h1, fun y => ?_, h2, fun i hi => h3 _ (I1.2 hi), fun h hh => ⟨h3 _ (I2.2 hh), (lf hh).2.1⟩,
    fun i hi v hv => h3 (.inr (.inr (i, v))) (I3.2 ⟨hi, hv⟩), fun d hd => ?_, fun d hd hdJ => (h4 d).2 (.inr ?_), hc⟩⟩
  · rw [mem_union, mem_image]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨i | h | ⟨i, v⟩, hi, rfl⟩
      · exact .inl ⟨i, I1.1 hi, rfl⟩
      · exact .inr (.inl ⟨h, I2.1 hi, rfl⟩)
      · exact .inr (.inr ⟨i, (I3.1 hi).1, v, (I3.1 hi).2, rfl⟩)
    · rintro (⟨i, hi, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨i, hi, v, hv, rfl⟩)
      · exact ⟨.inl i, I1.2 hi, rfl⟩
      · exact ⟨.inr (.inl h), I2.2 hh, rfl⟩
      · exact ⟨.inr (.inr (i, v)), I3.2 ⟨hi, hv⟩, rfl⟩
  · rcases (h4 d).1 hd with h5 | ⟨k, hk, rfl⟩
    · exact .inl h5
    · right
      rcases k with j | h | p
      · rw [s1]; have := E1.1 hk; omega
      · rw [s2 (E2.1 hk)]; have := hI.F1 h (E2.1 hk); omega
      · rw [s3]
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E3.1 hk
        have := (hI.lenF _ h1 _ h2 h3 h4).2.2; omega
  · obtain ⟨h, hh⟩ : ∃ h, h = m - d := ⟨_, rfl⟩
    by_cases h5 : h < 2*N - 1
    · exact ⟨.inl h, E1.2 h5, by rw [s1]; omega⟩
    · rcases hI.cov h (by omega) (by omega) with h6 | ⟨i, hi, g, hg, h7, h8, h9⟩
      · exact ⟨.inr (.inl h), E2.2 h6, by rw [s2 h6]; omega⟩
      · exact ⟨.inr (.inr (i, g)), E3.2 ⟨⟨hi, hg⟩, h7, h8⟩, by rw [s3, h9]; omega⟩

end LargeTrees.Start
