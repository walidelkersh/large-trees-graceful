import LargeTrees.LeafParents.PathCells
import LargeTrees.LeafParents.RaysAndRooms
import LargeTrees.Place.PeriodicEndsFit
import LargeTrees.Start.TileUse

/-!
# The periodic start on one tree
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct LargeTrees.Start
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {V : Type} [Fintype V] [DecidableEq V]
  {X X₁ X₂ K Kb Kc V₀ : Finset (Fin (m+1))} {rep₁ rep₂ f : Fin (m+1) → Fin (m+1)} {L₁ L₂ N M t k₁ I₀ A w L r : ℕ} {κ : Fin (m+1)} {P : Shape V}
  {e : Fin (m+1) → V → Fin (m+1)} {B : Finset ℕ} {y l : ℕ → Fin (m+1)} {T : Finset (Shape.Tile V)} {e₀ : V × V}
  {good : Fin (m+1) → Prop} {β ρ ρS γ η K₀ : ℝ}

set_option maxHeartbeats 1600000 in
theorem start_two (ht : G.IsTree) (htr : P.Ed.card + 1 = Fintype.card V) (ht0 : 0 < t) (hT : P.Tiling t T) (he₀ : e₀ ∈ P.Ed)
    (hM : ∀ τ ∈ T, ∀ v ∈ τ.2.1, τ.2.2 v ≤ M) (hMW : 2*P.W t ≤ M) (hR : TileRooms G X X₁ X₂ rep₁ rep₂ L₁ L₂ κ K P e N B y l)
    (hf : Valid G X f) (hA : ∀ y ∈ X, N ≤ (f y).val ∧ (f y).val ≤ A ∧ (f y).val % P.K = P.K - 4)
    (hb : Kb ⊆ K) (hc : Kc ⊆ K) (hbc : Disjoint Kb Kc) (hV : ∀ x ∈ V₀, (x ∉ X₂ → rep₂ x ≠ κ) ∧ x ∉ Rms X₁ rep₁ K)
    (hN0 : 0 < N) (hNK : P.K*P.K*(P.c true*P.c false*t) ∣ N) (hN : 2*(P.K*(P.K*(2*((2*M+1)*P.Ed.card) + 2*M + 4))) + 2*M + 2 ≤ N)
    (hBc : 2*M + 1 ≤ B.card) (hL : Fintype.card V ≤ L) (hLr : (L+1)^2 ≤ r) (hZr : stZ P t ≤ r) (hw : 0 < w)
    (n1 : N + P.K*(P.K*(N + 2*M + 2 + I₀)) ≤ k₁*P.W t) (n2 : T.card*k₁ + (2*M+1)*P.Ed.card + I₀*P.K ≤ Kb.card) (n2' : 0 < Kb.card)
    (n3 : A + 2*(3*N + 2*M + k₁*P.W t + 1) ≤ m) (n3' : A ≤ k₁*P.W t) (n4 : β*m ≤ Kc.card) (n4' : ((T.card + P.W t : ℕ) : ℝ)*(β*m) ≤ Kc.card)
    (n4'' : 0 < Kc.card) (n5 : ((L₂ + (Kb.card + Kc.card)*L₁ : ℕ) : ℝ) ≤ ρ*m)
    (n6 : ((X.card + 2*N + (2*M+1) + Kb.card*Fintype.card V : ℕ) : ℝ) ≤ ρS*m) (n7 : ((2*N + k₁*P.W t : ℕ) : ℝ) ≤ ρS*m)
    (n8 : (((3*N + 2*M + A + stZ P t + 2)*P.W t + (2*M + 2*(w*stZ P t)) + (N + 2*M + 1) : ℕ) : ℝ) ≤ η*m) (n9 : γ*m ≤ I₀)
    (n10 : (m : ℝ) ≤ K₀*Kc.card) (n11 : Kc.card ≤ m) (n12 : 2*(β*m) + ((2*A : ℕ) : ℝ) < m) (n13 : β*m + w ≤ m) :
    ∃ (Cx ρt : Type) (_ : Fintype Cx) (_ : DecidableEq Cx) (Rz Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1))
      (rm : Fin (m+1) → ρt) (Rr : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1)) (e : Cx → V → Fin (m+1)) (cr : Cx → ρt)
      (J₀ Jc C lam : ℕ), Starting G X f V₀ good Rz Y₀ f₀ rm Rr nb e cr ({τ // τ ∈ T} ⊕ Fin (P.W t)) w L r A J₀ Jc C lam
        (min (1/10) (1/(12*P.W t))) β ρ ρS γ η K₀ := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have W0 := P.W0 ht0
  obtain ⟨F, xf, X', Is, hI⟩ := items hT ht0 he₀ hM hNK hN (B:=B) hR.rail.half hBc k₁ I₀
  obtain ⟨J, hJe⟩ : ∃ J, J = 3*N + 2*M + k₁*P.W t + 1 := ⟨_, rfl⟩
  have hJ : N + max (2*N + 2*M + k₁*P.W t) (P.K*(P.K*(N + 2*M + 2 + I₀))) < J := by omega
  have cardb : Fintype.card {k // k ∈ Kb} = Kb.card := Fintype.card_coe _
  have cardc : Fintype.card {k // k ∈ Kc} = Kc.card := Fintype.card_coe _
  have hAA : ∀ y ∈ X, (f y).val ≤ A := fun y hy => (hA y hy).2.1
  have hIsb : Is.card ≤ Kb.card := hI.card.trans n2
  obtain ⟨c, Y, f₁, hS⟩ := tile_start (hR.board hb) hR.rail.half hI hN0 hf hAA (fun y hy => ⟨(hA y hy).1, (hA y hy).2.2⟩) (J:=J) (by omega) hJ
    (by rw [cardb]; exact hIsb) (by rw [cardb]; exact n2')
  have cK (i) : (c i).1 ∈ K := hb (c i).2
  -- rooms
  obtain ⟨Pz, hPz⟩ : ∃ Pz, Pz = Rms X₂ rep₂ {κ} := ⟨_, rfl⟩
  have mP {x} : x ∈ Pz ↔ x ∉ X₂ ∧ rep₂ x = κ := by rw [hPz, mem_rms, mem_singleton]
  obtain ⟨Cz, hCz⟩ : ∃ Cz, Cz = Rms X₁ rep₁ (Kb ∪ Kc) := ⟨_, rfl⟩
  have kK : Kb ∪ Kc ⊆ K := union_subset hb hc
  have mC {x} : x ∈ Cz ↔ x ∉ X₁ ∧ rep₁ x ∈ Kb ∪ Kc := by rw [hCz, mem_rms]
  have CP {x} (hx : x ∈ Cz) : x ∉ Pz := fun h => (hR.off _ (kK (mC.1 hx).2) x (mC.1 hx).1 rfl).2.1 (mP.1 h).1 (mP.1 h).2
  have CX {x} (hx : x ∈ Cz) : x ∉ X := (hR.off _ (kK (mC.1 hx).2) x (mC.1 hx).1 rfl).1
  have PX {x} (hx : x ∈ Pz) : x ∉ X := hR.offP x (mP.1 hx).1 (mP.1 hx).2
  have cap {x z} (hx : x ∈ Cz) (hz : z ∈ Pz) : ¬ G.Adj x z := fun h =>
    (hR.off _ (kK (mC.1 hx).2) x (mC.1 hx).1 rfl).2.2 z h (mP.1 hz).1 (mP.1 hz).2
  have FP {x} (hx : x ∈ (Far G X₂).filter fun v => rep₂ v = κ) : x ∈ Pz :=
    mP.2 ⟨(mem_filter.1 (mem_filter.1 hx).1).2.1, (mem_filter.1 hx).2⟩
  have eC {k} (hk : k ∈ Kb ∪ Kc) (v) : e k v ∈ Cz := mC.2 ⟨hR.e1 (kK hk) v, by rw [(hR.eF k (kK hk) v).2]; exact hk⟩
  have er {k} (hk : k ∈ K) (v) : rep₁ (e k v) = k := (hR.eF k hk v).2
  have cB (i) : (c i).1 ∈ Kb ∪ Kc := mem_union_left _ (c i).2
  have en {k v z} (hk : k ∈ Kb ∪ Kc) (hz : G.Adj (e k v) z) : z ∈ Cz ∧ rep₁ z = k := by
    have h1 := hR.nb (kK hk) hz
    exact ⟨mC.2 ⟨h1.1, by rw [h1.2]; exact hk⟩, h1.2⟩
  have hY {z} (hz : z ∈ Y) : z ∈ X ∨ (z ∈ (range (2*N)).image y ∪ F.image fun h => l (xf h)) ∨ ∃ i ∈ Is, ∃ v ∈ i.sub e₀, e (c i).1 v = z := by
    rcases (hS.mem z).1 hz with h | ⟨i, hi, h⟩ | ⟨g, hg, h⟩ | h
    · exact .inl h
    · exact .inr (.inl (mem_union_left _ (mem_image.2 ⟨i, mem_range.2 hi, h⟩)))
    · exact .inr (.inl (mem_union_right _ (mem_image.2 ⟨g, hg, h⟩)))
    · exact .inr (.inr h)
  have pathY {z} (hz : z ∈ (range (2*N)).image y ∪ F.image fun h => l (xf h)) : z ∈ Y ∧ z ∈ (Far G X₂).filter fun v => rep₂ v = κ := by
    rcases mem_union.1 hz with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      exact ⟨(hS.mem _).2 (.inr (.inl ⟨i, mem_range.1 hi, rfl⟩)), hR.rail.zQ i (mem_range.1 hi)⟩
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 h
      exact ⟨(hS.mem _).2 (.inr (.inr (.inl ⟨g, hg, rfl⟩))), hR.rail.lQ _ (hI.xB g hg)⟩
  have cellY {z} (hz : z ∈ Y) (hzC : z ∈ Cz) : ∃ i ∈ Is, rep₁ z = (c i).1 ∧ ∃ v ∈ i.sub e₀, z = e (c i).1 v := by
    rcases hY hz with h | h | ⟨i, hi, v, hv, rfl⟩
    · exact (CX hzC h).elim
    · exact (CP hzC (FP (pathY h).2)).elim
    · exact ⟨i, hi, er (cK i) v, v, hv, rfl⟩
  have cc {i i'} (hi : i ∈ Is) (hi' : i' ∈ Is) (h : (c i).1 = (c i').1) : i = i' := hS.cinj i hi i' hi' (Subtype.ext h)
  have hsub : ∀ i ∈ Is, i.sub e₀ = univ ∨ (∃ g ∈ P.Ed, i.sub e₀ = {g.1, g.2}) ∨ ∃ v, i.sub e₀ = {v} := by
    rintro (z | h | s) hi
    · exact (hT.act z.1 (hI.mem z hi)).imp_right .inl
    · exact .inr (.inl ⟨e₀, he₀, rfl⟩)
    · exact .inr (.inr ⟨e₀.1, rfl⟩)
  have edge {k} (hk : k ∈ K) : G.Adj (e k e₀.1) (e k e₀.2) := (hR.adj k hk _ _).2 (.inl he₀)
  let Rr : Finset (Fin (m+1)) := (range I₀ ×ˢ range P.K).image fun z => e (c (spr V P.K N M z.1 z.2)).1 e₀.1
  have hRr {x} (hx : x ∈ Rr) : ∃ i ∈ Is, i.sub e₀ = {e₀.1} ∧ x = e (c i).1 e₀.1 ∧ rep₁ x = (c i).1 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2⟩ := mem_product.1 hz
    exact ⟨_, hI.spare _ (mem_range.1 h1) _ (mem_range.1 h2), rfl, rfl, er (cK _) _⟩
  have rY {i} (hi : i ∈ Is) (h1 : i.sub e₀ = {e₀.1}) : e (c i).1 e₀.1 ∈ Y ∧ e (c i).1 e₀.2 ∉ Y := by
    refine ⟨(hS.mem _).2 (.inr (.inr (.inr ⟨i, hi, e₀.1, by rw [h1]; exact mem_singleton_self _, rfl⟩))), fun h2 => ?_⟩
    obtain ⟨i', hi', h3, v, hv, h4⟩ := cellY h2 (eC (cB i) _)
    rw [er (cK i)] at h3
    obtain rfl := cc hi hi' h3
    rw [h1, mem_singleton] at hv
    exact P.ends he₀ (hv.symm.trans (hR.inj _ (cK i) h4).symm)
  let rm : Fin (m+1) → Option (Fin (m+1)) := fun x => if x ∈ Pz then none else some (rep₁ x)
  have rmP {x} (hx : x ∈ Pz) : rm x = none := if_pos hx
  have rmC {x} (hx : x ∈ Cz) : rm x = some (rep₁ x) := if_neg (CP hx)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = stZ P t := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = 3*N + 2*M + k₁ + A + Z + 2 := ⟨_, rfl⟩
  have k0W : J ≤ k₀*P.W t := by
    have h1 : k₀*P.W t = (3*N + 2*M + A + Z + 2)*P.W t + k₁*P.W t := by rw [hk₀]; ring
    have h2 := Nat.le_mul_of_pos_right (3*N + 2*M + A + Z + 2) W0
    omega
  have subs {k} (hk : k ∈ K) {Q : Finset V} (hQ : Q = univ ∨ (∃ g ∈ P.Ed, Q = {g.1, g.2}) ∨ ∃ v, Q = {v}) : Struct.Sub G (Q.image (e k)) :=
    sub_tile htr (hR.inj k hk) (hR.adj k hk) hQ
  refine ⟨{k // k ∈ Kc}, Option (Fin (m+1)), inferInstance, inferInstance, Pz ∪ Cz, Y, f₁, rm, Rr, fun x => e (rep₁ x) e₀.2, fun k v => e k.1 v,
    fun k => some k.1, J, 2*N + k₁*P.W t, k₀*P.W t + (2*M + 2*(w*stZ P t)), 2*M + 2*(w*stZ P t), ?_⟩
  exact
  { xy := fun z hz => (hS.mem z).2 (.inl hz)
    eq := hS.eqS
    base := hS.valid
    zero := ⟨y 0, (hS.mem _).2 (.inr (.inl ⟨0, by omega, rfl⟩)), by rw [hS.eqz 0 (by omega)]; rfl⟩
    lab := hS.lab hI hAA (by omega) hJ
    len := fun d hd => by
      rcases hS.len d hd with h | h
      · exact .inl (len_small hAA d h)
      · omega
    cov := fun d _ hd h => hS.cov d hd h
    yz := fun z hz hzX => by
      rcases hY hz with h | h | ⟨i, hi, v, hv, rfl⟩
      · exact (hzX h).elim
      · have h1 := (pathY h).2
        exact ⟨mem_union_left _ (FP h1), fun u hu => .inl (mem_union_left _ (mP.2 (hR.fy h1 hu)))⟩
      · exact ⟨mem_union_right _ (eC (cB i) v), fun u hu => .inl (mem_union_right _ (en (cB i) hu).1)⟩
    zx := fun x hx => (mem_union.1 hx).elim PX CX
    zs := fun x hx => by
      rcases mem_union.1 hx with h | h
      · refine prev_mono (B:=X₂) (fun z hz h1 => ?_) (hR.x2 x (mP.1 h).1)
        rw [hPz] at h
        exact (rms_out hR.cut2 h h1).resolve_right fun h2 => mem_compl.1 hz (mem_union_left _ (by rw [hPz]; exact h2.1))
      · refine prev_mono (B:=X₁) (fun z hz h1 => ?_) (hR.x1 x (mC.1 h).1)
        rw [hCz] at h
        exact (rms_out hR.cut1 h h1).resolve_right fun h2 => mem_compl.1 hz (mem_union_right _ (by rw [hCz]; exact h2.1))
    v0 := fun x hx h => by
      rcases mem_union.1 h with h | h
      · exact (hV x hx).1 (mP.1 h).1 (mP.1 h).2
      · exact (hV x hx).2 (mem_rms.2 ⟨(mC.1 h).1, kK (mC.1 h).2⟩)
    hl :=
    { cl := fun x hx z hz h => by
        rcases mem_union.1 hx with h1 | h1 <;> rcases mem_union.1 hz with h2 | h2
        · rw [rmP h1, rmP h2]
        · exact (cap h2 h1 h.symm).elim
        · exact (cap h1 h2 h).elim
        · rw [rmC h1, rmC h2, hR.cut1.same x (mC.1 h1).1 z (mC.1 h2).1 h]
      cz := fun k v => by
        have hk : k.1 ∈ Kb ∪ Kc := mem_union_right _ k.2
        exact ⟨mem_union_right _ (eC hk v), by rw [rmC (eC hk v), er (kK hk)], fun z hz => .inl (mem_union_right _ (en hk hz).1)⟩
      ci := fun k k' h => Subtype.ext (Option.some.inj h)
      yc := fun z hz hzR k h => by
        rcases mem_union.1 hzR with h1 | h1
        · rw [rmP h1] at h; exact absurd h (by simp)
        · obtain ⟨i, _, h2, _⟩ := cellY hz h1
          rw [rmC h1, h2] at h
          exact disjoint_left.1 hbc (c i).2 (Option.some.inj h ▸ k.2)
      nc := fun x hx k h => by
        obtain ⟨i, _, _, _, h2⟩ := hRr hx
        have h : rm (e (rep₁ x) e₀.2) = some k.1 := h
        rw [h2, rmC (eC (cB i) _), er (cK i)] at h
        exact disjoint_left.1 hbc (c i).2 (Option.some.inj h ▸ k.2)
      nz := fun x hx => by
        obtain ⟨i, _, _, _, h2⟩ := hRr hx
        show e (rep₁ x) e₀.2 ∈ _ ∧ ∀ u, G.Adj (e (rep₁ x) e₀.2) u → _
        rw [h2]
        exact ⟨mem_union_right _ (eC (cB i) _), fun u hu => mem_union_right _ (en (cB i) hu).1⟩
      ninj := fun x hx x' hx' h => by
        obtain ⟨i, hi, _, h1, h2⟩ := hRr (mem_coe.1 hx)
        obtain ⟨i', hi', _, h1', h2'⟩ := hRr (mem_coe.1 hx')
        have h : e (rep₁ x) e₀.2 = e (rep₁ x') e₀.2 := h
        rw [h2, h2'] at h
        rw [h1, h1', hR.same (cK i) (cK i') (.inl h)]
      nadj := fun x hx => by
        obtain ⟨i, hi, h0, h1, h2⟩ := hRr hx
        show x ∈ Y ∧ G.Adj (e (rep₁ x) e₀.2) x ∧ e (rep₁ x) e₀.2 ∉ Y
        rw [h2, h1]
        exact ⟨(rY hi h0).1, (edge (cK i)).symm, (rY hi h0).2⟩
      nonly := fun x hx u hu hne huY => by
        obtain ⟨i, hi, h0, h1, h2⟩ := hRr hx
        have hu : G.Adj (e (rep₁ x) e₀.2) u := hu
        rw [h2] at hu
        obtain ⟨h3, h4⟩ := en (cB i) hu
        obtain ⟨i', hi', h5, v, hv, h6⟩ := cellY huY h3
        obtain rfl := cc hi hi' (h4.symm.trans h5)
        rw [h0, mem_singleton] at hv
        exact hne (by rw [h6, hv, h1])
      nsep := fun x hx x' hx' h => by
        obtain ⟨i, _, _, _, h2⟩ := hRr hx
        obtain ⟨i', _, _, _, h2'⟩ := hRr hx'
        have h : G.Adj (e (rep₁ x) e₀.2) (e (rep₁ x') e₀.2) := h
        rw [h2, h2'] at h
        have h3 := hR.same (cK i) (cK i') (.inr h)
        rw [h3] at h
        exact G.loopless _ h
      st := fun Q hQ x hx hxW => by
        suffices h0 : ∀ W : Finset (Fin (m+1)), (∀ z ∈ W, z ∈ Y ∪ (Q.image fun x => e (rep₁ x) e₀.2) ∧ z ∈ Pz ∪ Cz ∧ rm z = rm x) →
            (previous G W x).card ≤ 1 from h0 _ fun z hz => (@mem_filter _ _ (_) _ _).1 hz
        intro W hW0
        have hW {z} (hz : z ∈ W) := hW0 z hz
        by_cases hp : x ∈ Pz
        · refine prev_mono (B:=(range (2*N)).image y ∪ F.image fun h => l (xf h)) (fun z hz _ => ?_) (Sub.prev ht ?_ fun h =>
            hxW (mem_union_left _ (pathY h).1))
          · obtain ⟨h1, h2, h3⟩ := hW hz
            rw [rmP hp] at h3
            have h4 : z ∈ Pz := by
              rcases mem_union.1 h2 with h2 | h2
              · exact h2
              · rw [rmC h2] at h3; exact absurd h3 (by simp)
            rcases mem_union.1 h1 with h1 | h1
            · rcases hY h1 with h5 | h5 | ⟨i, hi, v, hv, rfl⟩
              · exact (PX h4 h5).elim
              · exact h5
              · exact (CP (eC (cB i) v) h4).elim
            · obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
              obtain ⟨i, _, _, _, h5⟩ := hRr (hQ hr)
              have h4 : e (rep₁ r) e₀.2 ∈ Pz := h4
              rw [h5] at h4
              exact (CP (eC (cB i) _) h4).elim
          · refine sub_hang (sub_path (fun i hi => (hR.rail.zza _ hi _ (by omega)).2 (.inr rfl)) _ le_rfl) _ F fun g hg => ?_
            have h1 := hR.rail.half _ (hI.xB g hg)
            exact ⟨y (2*xf g), mem_image_of_mem _ (mem_range.2 (by omega)), ((hR.rail.zla _ (by omega) _ (hI.xB g hg)).2 rfl).symm⟩
        · have hxC := (mem_union.1 hx).resolve_left hp
          obtain ⟨k, hk⟩ : ∃ k, k = rep₁ x := ⟨_, rfl⟩
          have hkB : k ∈ Kb ∪ Kc := by rw [hk]; exact (mC.1 hxC).2
          have key {z} (hz : z ∈ W) :
              (∃ i ∈ Is, (c i).1 = k ∧ ∃ v ∈ i.sub e₀, z = e k v) ∨ ∃ r ∈ Q, rep₁ r = k ∧ z = e k e₀.2 := by
            obtain ⟨h1, h2, h3⟩ := hW hz
            rw [rmC hxC, ← hk] at h3
            have h4 : z ∈ Cz := by
              rcases mem_union.1 h2 with h2 | h2
              · rw [rmP h2] at h3; exact absurd h3 (by simp)
              · exact h2
            rw [rmC h4] at h3
            have h3 := Option.some.inj h3
            rcases mem_union.1 h1 with h1 | h1
            · obtain ⟨i, hi, h5, v, hv, h6⟩ := cellY h1 h4
              have h7 : (c i).1 = k := h5.symm.trans h3
              exact .inl ⟨i, hi, h7, v, hv, h7 ▸ h6⟩
            · obtain ⟨r, hr, rfl⟩ := mem_image.1 h1
              obtain ⟨i, _, _, _, h5⟩ := hRr (hQ hr)
              have h3 : rep₁ (e (rep₁ r) e₀.2) = k := h3
              rw [h5, er (cK i)] at h3
              refine .inr ⟨r, hr, h5.trans h3, ?_⟩
              show e (rep₁ r) e₀.2 = _
              rw [h5, h3]
          by_cases h1 : ∃ r ∈ Q, rep₁ r = k
          · obtain ⟨r, hr, h2⟩ := h1
            obtain ⟨i, hi, h3, _, h4⟩ := hRr (hQ hr)
            refine prev_pair ht (edge (kK hkB)) (fun z hz => ?_) fun h => hxW (hW h).1
            rw [mem_insert, mem_singleton]
            rcases key hz with ⟨i', hi', h5, v, hv, h6⟩ | ⟨_, _, _, h6⟩
            · obtain rfl := cc hi hi' (h4.symm.trans (h2.trans h5.symm))
              rw [h3, mem_singleton] at hv
              exact .inl (by rw [h6, hv])
            · exact .inr h6
          by_cases h2 : ∃ i ∈ Is, (c i).1 = k
          · obtain ⟨i, hi, h3⟩ := h2
            refine prev_mono (B:=(i.sub e₀).image (e k)) (fun z hz _ => ?_) (Sub.prev ht (subs (kK hkB) (hsub i hi)) fun h => ?_)
            · rcases key hz with ⟨i', hi', h5, v, hv, h6⟩ | ⟨r, hr, h5, _⟩
              · obtain rfl := cc hi hi' (h3.trans h5.symm)
                exact h6 ▸ mem_image_of_mem _ hv
              · exact (h1 ⟨r, hr, h5⟩).elim
            · obtain ⟨v, hv, h5⟩ := mem_image.1 h
              exact hxW (mem_union_left _ ((hS.mem x).2 (.inr (.inr (.inr ⟨i, hi, v, hv, by rw [h3]; exact h5⟩)))))
          · refine prev_mono (B:=∅) (fun z hz _ => ?_) (by unfold previous; rw [empty_inter]; exact Nat.zero_le _)
            rcases key hz with ⟨i, hi, h5, _⟩ | ⟨r, hr, h5, _⟩
            · exact (h2 ⟨i, hi, h5⟩).elim
            · exact (h1 ⟨r, hr, h5⟩).elim }
    z1 := by
      have h1 : Kc.card ≤ (Pz ∪ Cz).card := card_le_card_of_injOn (fun k => e k e₀.1) (fun k hk => mem_coe.2 (mem_union_right _ (eC (mem_union_right _ hk) _)))
        fun k hk k' hk' h => hR.same (hc hk) (hc hk') (.inl h)
      exact n4.trans (Nat.cast_le.2 h1)
    z2 := by
      refine le_trans (Nat.cast_le.2 ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))) n5
      · have := rms_card hR.cut2 {κ}
        rw [card_singleton, one_mul] at this
        rw [hPz]; exact this
      · rw [hCz]; exact (rms_card hR.cut1 _).trans (Nat.mul_le_mul_right _ (card_union_le _ _))
    y0 := by
      refine le_trans (Nat.cast_le.2 ?_) n6
      have h1 : Y ⊆ X ∪ ((range (2*N)).image y ∪ F.image fun h => l (xf h)) ∪ Is.biUnion fun i => (i.sub e₀).image (e (c i).1) := fun z hz => by
        rcases hY hz with h | h | ⟨i, hi, v, hv, h⟩
        · exact mem_union_left _ (mem_union_left _ h)
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨v, hv, h⟩⟩)
      have h2 : F.card ≤ 2*M+1 := by
        have h3 : F ⊆ Ico (2*N-1) (2*N+2*M) := fun g hg => by have := hI.F1 g hg; exact mem_Ico.2 (by omega)
        have h4 := card_le_card h3
        rw [Nat.card_Ico] at h4; omega
      have h3 : (Is.biUnion fun i => (i.sub e₀).image (e (c i).1)).card ≤ Kb.card*Fintype.card V :=
        (card_biUnion_le_card_mul _ _ _ fun i _ => card_image_le.trans (card_le_univ _)).trans (Nat.mul_le_mul_right _ hIsb)
      have h4 := (card_image_le (s:=range (2*N)) (f:=y)).trans (card_range _).le
      have h5 := (card_image_le (s:=F) (f:=fun h => l (xf h))).trans h2
      have h6 := card_union_le ((range (2*N)).image y) (F.image fun h => l (xf h))
      have h7 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      omega
    jc := n7
    j0 := by
      have h1 : ((J : ℕ) : ℝ) = ((2*N + k₁*P.W t : ℕ) : ℝ) + ((N + 2*M + 1 : ℕ) : ℝ) := by rw [hJe]; push_cast; ring
      have h2 : ((N + 2*M + 1 : ℕ) : ℝ) ≤ (((3*N + 2*M + A + stZ P t + 2)*P.W t + (2*M + 2*(w*stZ P t)) + (N + 2*M + 1) : ℕ) : ℝ) :=
        Nat.cast_le.2 (Nat.le_add_left _ _)
      rw [h1]; linarith only [h2, n8]
    eC := by
      have h1 : k₀*P.W t + (2*M + 2*(w*stZ P t)) ≤ (2*N + k₁*P.W t) +
          ((3*N + 2*M + A + stZ P t + 2)*P.W t + (2*M + 2*(w*stZ P t)) + (N + 2*M + 1)) := by
        have h1 : k₀*P.W t = (3*N + 2*M + A + stZ P t + 2)*P.W t + k₁*P.W t := by rw [hk₀, hZ]; ring
        omega
      have h2 : ((k₀*P.W t + (2*M + 2*(w*stZ P t)) : ℕ) : ℝ) ≤ ((2*N + k₁*P.W t : ℕ) : ℝ) +
          (((3*N + 2*M + A + stZ P t + 2)*P.W t + (2*M + 2*(w*stZ P t)) + (N + 2*M + 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_add]; exact Nat.cast_le.2 h1
      linarith only [h2, n8]
    el := le_trans (Nat.cast_le.2 (by omega)) n8
    rep' := fun d hd hd2 hdl => by
      have h1 : d + (2*N + k₁*P.W t) ≤ m := not_lt.1 fun h1 => hdl (hS.cov d hd h1)
      have hKN : P.K ∣ N := (Dvd.intro _ (by ring : P.K*(P.K*(P.c true*P.c false*t)) = P.K*P.K*(P.c true*P.c false*t))).trans hNK
      have h2 (i) : ∃ j, i < I₀ → j < P.K ∧ ∃ y : Fin (m+1), 1 ≤ y.val ∧ y ∉ Y.image f₁ ∧
          distLabel y (f₁ (e (c (spr V P.K N M i j)).1 e₀.1)) = d := by
        by_cases hi : i < I₀
        · obtain ⟨j, hj, h3⟩ := hS.spare hI hKN (fun y hy => (hA y hy).2.2) hJ n1 h1 (by omega) hi
          exact ⟨j, fun _ => ⟨hj, h3⟩⟩
        · exact ⟨0, fun h => (hi h).elim⟩
      choose jj hjj using h2
      refine n9.trans (Nat.cast_le.2 ?_)
      rw [← card_range I₀]
      refine card_le_card_of_injOn (fun i => e (c (spr V P.K N M i (jj i))).1 e₀.1) (fun i hi => ?_) fun i hi i' hi' h => ?_
      · have hi := mem_range.1 (mem_coe.1 hi)
        exact mem_coe.2 (mem_filter.2 ⟨mem_image.2 ⟨(i, jj i), mem_product.2 ⟨mem_range.2 hi, mem_range.2 (hjj i hi).1⟩, rfl⟩, (hjj i hi).2⟩)
      · have hi := mem_range.1 (mem_coe.1 hi)
        have hi' := mem_range.1 (mem_coe.1 hi')
        have h3 := cc (hI.spare i hi _ (hjj i hi).1) (hI.spare i' hi' _ (hjj i' hi').1) (hR.same (cK _) (cK _) (.inl h))
        exact (spr_inj (V:=V) (hjj i hi).1 (hjj i' hi').1 h3).1
    cx0 := by rw [cardc]; exact n4''
    cx1 := by rw [cardc]; exact n11
    cx2 := by rw [cardc]; exact n10
    cg := fun k v z hz h => (CX (en (mem_union_right _ k.2) h).1 hz).elim
    ends := fun H E eG eY ef hq hE h1 h2 h3 n b l' J₂ Eh hn hb' hl hP hβ hC => by
      subst eG; subst eY; subst ef
      have hK8 := K_ge P
      have W0' : (0:ℝ) < P.W t := by exact_mod_cast W0
      have q1 : 10*E.C.q ≤ 1 := by linarith only [hq.trans (min_le_left _ _)]
      have q2 : 12*(P.W t*E.C.q) ≤ 1 := by
        have h4 := hq.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h4
        linarith only [h4]
      have q3 : 6*E.C.q ≤ 1 := by linarith only [q1, E.C.q0]
      have cell : CellsII E P t T e₀ (fun (k : {k // k ∈ Kc}) v => e k.1 v) k₀ M :=
      { ht := ht0
        hT := hT
        e0 := he₀
        k3 := by omega
        bd := hM
        bW := hMW
        inj := fun k => hR.inj _ (hc k.2)
        sub := fun k v => ⟨mem_compl.2 (h1 k v).1, fun h => by
          obtain ⟨i, _, h4, _⟩ := cellY h (eC (mem_union_right _ k.2) v)
          rw [er (hc k.2)] at h4
          exact disjoint_left.1 hbc (c i).2 (h4 ▸ k.2), (h1 k v).2⟩
        sep := fun k k' hne v v' => ⟨fun h => hne (Subtype.ext (hR.same (hc k.2) (hc k'.2) (.inl h))), fun h =>
          hne (Subtype.ext (hR.same (hc k.2) (hc k'.2) (.inr h)))⟩
        adj := fun k => hR.adj _ (hc k.2)
        nb := fun k v => filter_eq_empty_iff.2 fun z hz h => by
          obtain ⟨h4, h5⟩ := en (mem_union_right _ k.2) h
          obtain ⟨i, _, h6, _⟩ := cellY hz h4
          exact disjoint_left.1 hbc (c i).2 (h6 ▸ h5 ▸ k.2)
        free := hS.free hI hAA (by omega) (k₀:=k₀) (by omega) hJ (by omega)
        kZ := by omega }
      have p1 : (T.card + P.W t)*(2^l'*b) ≤ Kc.card := by
        have h4 := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (α:=ℝ) (T.card + P.W t))
        have : (((T.card + P.W t)*(2^l'*b) : ℕ) : ℝ) ≤ Kc.card := by rw [Nat.cast_mul]; exact h4.trans n4'
        exact_mod_cast this
      have p2 : 2*(2^l'*b) + 2*A < m := by
        have : ((2*(2^l'*b) + 2*A : ℕ) : ℝ) < m := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith only [hβ, n12]
        exact_mod_cast this
      have p3 : 2^l'*b + w ≤ m := by
        have : ((2^l'*b + w : ℕ) : ℝ) ≤ m := by rw [Nat.cast_add]; linarith only [hβ, n13]
        exact_mod_cast this
      have hG := cell.good (r:=r) (Eh:=Eh) (q:=E.C.q) (A₀:=A) (J₀:=J) (s₀:=A) hw hP E.C.q0.le q3 rfl k0W hL hLr hZr (by omega)
      refine ⟨tII E.C.q Eh P t T e₀ k₀ (k₀*P.W t + (2*M + 2*(w*stZ P t))) fun k v => e k.1 v, rfl, fun k τ => subs (hc k.2) ?_,
        fun τ k => (tII_g hP E.C.q0.le q3 τ k).2.1, hG, ?_⟩
      · rcases τ with τ | τ
        · exact (hT.act τ.1 τ.2).imp_right .inl
        · exact .inr (.inl ⟨e₀, he₀, rfl⟩)
      · exact cell.ends (n:=n) (J₂:=J₂) hG hP q2 q1 rfl (by rw [cardc]; exact n4'') (by rw [cardc]; exact p1) (by omega) (by omega)
          (fun k v j h => by obtain ⟨z, hz, h4⟩ := h3 _ _ h; exact CX (en (mem_union_right _ k.2) h4).1 hz) hC }

end LargeTrees.Place
