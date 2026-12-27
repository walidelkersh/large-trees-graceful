import LargeTrees.LeafParents.RaysAndRooms
import LargeTrees.Start.HubTree

/-!
# The start next to hubs

`start_one`: rays sorted by the labels of their suppliers give a start; the other rooms serve as cells.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct LargeTrees.Start
open scoped Classical

/-- Rooms with a contact `v k` of the supplier `s k` and a private neighbour `u k`. -/
structure RayRooms {m : ℕ} (G : SimpleGraph (Fin (m+1))) (X X₁ : Finset (Fin (m+1))) (rep₁ : Fin (m+1) → Fin (m+1)) (L₁ : ℕ)
    (K : Finset (Fin (m+1))) (v u s : Fin (m+1) → Fin (m+1)) : Prop where
  x1 : Sealed G X₁
  cut : Cut G X₁ L₁ rep₁
  v1 : ∀ k ∈ K, v k ∉ X₁ ∧ rep₁ (v k) = k
  s1 : ∀ k ∈ K, s k ∈ X₁ ∧ s k ∈ X
  vs : ∀ k ∈ K, G.Adj (v k) (s k)
  vu : ∀ k ∈ K, G.Adj (v k) (u k)
  u1 : ∀ k ∈ K, u k ∈ Far G X₁ ∧ rep₁ (u k) = k
  off : ∀ k ∈ K, ∀ x, x ∉ X₁ → rep₁ x = k → x ∉ X

section
variable {m L₁ A Js w L r : ℕ} {G : SimpleGraph (Fin (m+1))} {X X₁ K Kc V₀ : Finset (Fin (m+1))} {rep₁ f v u s : Fin (m+1) → Fin (m+1)}
  {g : ℕ → Fin (m+1)} {good : Fin (m+1) → Prop} {β ρ ρS γ η K₀ : ℝ}

theorem RayRooms.nu (h : RayRooms G X X₁ rep₁ L₁ K v u s) {k z : Fin (m+1)} (hk : k ∈ K) (hz : G.Adj (u k) z) : z ∉ X₁ ∧ rep₁ z = k := by
  obtain ⟨h1, h2⟩ := h.u1 k hk
  obtain ⟨_, h3, h4⟩ := mem_filter.1 h1
  have h5 : z ∉ X₁ := fun h5 => h4 z h5 hz
  exact ⟨h5, (h.cut.same _ h3 _ h5 hz).symm.trans h2⟩

theorem RayRooms.nv (h : RayRooms G X X₁ rep₁ L₁ K v u s) {k z : Fin (m+1)} (hk : k ∈ K) (hz : G.Adj (v k) z) :
    z = s k ∨ (z ∉ X₁ ∧ rep₁ z = k) := by
  obtain ⟨h1, h2⟩ := h.v1 k hk
  by_cases h3 : z ∈ X₁
  · exact .inl (h.x1.uniq h1 h3 (h.s1 k hk).1 hz (h.vs k hk))
  · exact .inr ⟨h3, (h.cut.same _ h1 _ h3 hz).symm.trans h2⟩

set_option maxHeartbeats 1000000 in
theorem start_one (ht : G.IsTree) (hK : RayRooms G X X₁ rep₁ L₁ K v u s) (xs : Sealed G X) (hf : Valid G X f)
    (hA : ∀ y ∈ X, (f y).val ≤ A ∧ 24 ∣ (f y).val) {s₀ : Fin (m+1)} (hs₀ : s₀ ∈ X) (h0 : (f s₀).val = 0)
    (g1 : ∀ i < Js, g i ∈ K) (g2 : ∀ i < Js, ∀ j < Js, g i = g j → i = j) (g3 : ∀ i j, i ≤ j → j < Js → (f (s (g i))).val ≤ (f (s (g j))).val)
    (g4 : ∀ i < Js, 1000*(f (s (g i))).val ≤ i) (c1 : Kc ⊆ K) (c2 : ∀ k ∈ Kc, ∀ i < Js, g i ≠ k) (c3 : ∀ k ∈ Kc, good (s k))
    (hV : ∀ x ∈ V₀, x ∉ Rms X₁ rep₁ K) (hL : 2 ≤ L) (hr : 48 ≤ r) (hLr : (L+1)^2 ≤ r) (hw : 0 < w)
    (n1 : 10000 ≤ Js) (n2 : 2*A + 2*Js + 48 < m) (n3 : β*m + 24 ≤ Kc.card) (n4 : (((Kc.card + Js)*L₁ : ℕ) : ℝ) ≤ ρ*m)
    (n5 : ((X.card + 2*Js : ℕ) : ℝ) ≤ ρS*m) (n6 : ((2*A + 108 + 96*w : ℕ) : ℝ) ≤ η*m) (n7 : γ*m ≤ Js/200)
    (n8 : (m : ℝ) ≤ K₀*Kc.card) (n9 : Kc.card ≤ m) (n10 : 2*(β*m) + ((3*A + Js + 48 : ℕ) : ℝ) < m) (n11 : 2*w ≤ m) (n12 : 8*A < 7*Js) (hβ : 0 ≤ β) :
    ∃ (Cx ρt : Type) (_ : Fintype Cx) (_ : DecidableEq Cx) (Rz Y₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1))
      (rm : Fin (m+1) → ρt) (Rr : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1)) (e : Cx → Bool → Fin (m+1)) (cr : Cx → ρt)
      (J₀ Jc C lam : ℕ), Starting G X f V₀ good Rz Y₀ f₀ rm Rr nb e cr (Fin 24 × Fin 3) w L r A J₀ Jc C lam (1/300) β ρ ρS γ η K₀ := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have vX {k} (hk : k ∈ K) : v k ∉ X := hK.off k hk _ (hK.v1 k hk).1 (hK.v1 k hk).2
  have uF {k} (hk : k ∈ K) : u k ∉ X₁ := (mem_filter.1 (hK.u1 k hk).1).2.1
  have uX {k} (hk : k ∈ K) : u k ∉ X := hK.off k hk _ (uF hk) (hK.u1 k hk).2
  have sX {k z} (hk : k ∈ K) (h : z = s k) : z ∈ X := by rw [h]; exact (hK.s1 k hk).2
  have uN {k z} (hk : k ∈ K) (hz : z ∈ X) : ¬ G.Adj (u k) z := fun h => hK.off k hk z (hK.nu hk h).1 (hK.nu hk h).2 hz
  have vv {k k'} (hk : k ∈ K) (hk' : k' ∈ K) (h : v k = v k') : k = k' := by rw [← (hK.v1 k hk).2, h, (hK.v1 k' hk').2]
  have uu {k k'} (hk : k ∈ K) (hk' : k' ∈ K) (h : u k = u k') : k = k' := by rw [← (hK.u1 k hk).2, h, (hK.u1 k' hk').2]
  have vu {k k'} (hk : k ∈ K) (hk' : k' ∈ K) (h : v k = u k') : k = k' := by rw [← (hK.v1 k hk).2, h, (hK.u1 k' hk').2]
  have avv {k k'} (hk : k ∈ K) (hk' : k' ∈ K) (h : G.Adj (v k) (v k')) : k = k' := by
    rcases hK.nv hk h with h1 | h1
    · exact ((hK.v1 k' hk').1 (h1 ▸ (hK.s1 k hk).1)).elim
    · exact h1.2.symm.trans (hK.v1 k' hk').2
  have auu {k k'} (hk : k ∈ K) (hk' : k' ∈ K) (h : G.Adj (u k) (u k')) : k = k' := (hK.nu hk h).2.symm.trans (hK.u1 k' hk').2
  have auv {k k'} (hk : k ∈ K) (hk' : k' ∈ K) (h : G.Adj (u k) (v k')) : k = k' := (hK.nu hk h).2.symm.trans (hK.v1 k' hk').2
  -- the start
  have rays : Rays G X Js (fun i => v (g i)) (fun i => u (g i)) (fun i => s (g i)) :=
  { sS := fun y hy => (hK.s1 _ (g1 y hy)).2
    vS := fun y hy => vX (g1 y hy)
    uS := fun y hy => uX (g1 y hy)
    vs := fun y hy z hz => ⟨fun h => xs.uniq (vX (g1 y hy)) hz (hK.s1 _ (g1 y hy)).2 h (hK.vs _ (g1 y hy)), fun h => by rw [h]; exact hK.vs _ (g1 y hy)⟩
    us := fun y hy z hz => uN (g1 y hy) hz
    vu := fun y hy => hK.vu _ (g1 y hy)
    ne := fun y hy y' hy' hne => ⟨fun h => hne (g2 y hy y' hy' (vv (g1 y hy) (g1 y' hy') h)), fun h => hne (g2 y hy y' hy' (uu (g1 y hy) (g1 y' hy') h)),
      fun h => hne (g2 y hy y' hy' (vu (g1 y hy) (g1 y' hy') h))⟩
    sep := fun y hy y' hy' hne => ⟨fun h => hne (g2 y hy y' hy' (avv (g1 y hy) (g1 y' hy') h)), fun h => hne (g2 y hy y' hy' (auu (g1 y hy) (g1 y' hy') h)),
      fun h => hne (g2 y hy y' hy' (auv (g1 y' hy') (g1 y hy) h.symm).symm)⟩ }
  have hmin (y : ℕ) : min y (Js-1) < Js := by omega
  obtain ⟨Y, f₁, R, hS⟩ := rays_start (A:=A) (b:=fun y => (f (s (g (min y (Js-1))))).val) hf (fun z hz => (hA z hz).1) rays
    (fun y hy => by simp only []; rw [show min y (Js-1) = y by omega]) (fun z hz => dvd_trans (by norm_num) (hA z hz).2)
    (fun y y' h => g3 _ _ (by omega) (hmin y')) (fun y => dvd_trans (by norm_num) (hA _ (hK.s1 _ (g1 _ (hmin y))).2).2)
    (fun y => (g4 _ (hmin y)).trans (min_le_left _ _)) n1 (by omega)
  -- rooms
  obtain ⟨Kr, hKr⟩ : ∃ Kr, Kr = Kc ∪ (range Js).image g := ⟨_, rfl⟩
  have kK : Kr ⊆ K := by
    rw [hKr]; refine union_subset c1 fun k hk => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    exact g1 i (mem_range.1 hi)
  have kc : Kc ⊆ Kr := by rw [hKr]; exact subset_union_left
  have kg {i} (hi : i < Js) : g i ∈ Kr := by rw [hKr]; exact mem_union_right _ (mem_image_of_mem _ (mem_range.2 hi))
  have vR {k} (hk : k ∈ Kr) : v k ∈ Rms X₁ rep₁ Kr := mem_rms.2 ⟨(hK.v1 k (kK hk)).1, by rw [(hK.v1 k (kK hk)).2]; exact hk⟩
  have uR {k} (hk : k ∈ Kr) : u k ∈ Rms X₁ rep₁ Kr := mem_rms.2 ⟨uF (kK hk), by rw [(hK.u1 k (kK hk)).2]; exact hk⟩
  have RX {x} (hx : x ∈ Rms X₁ rep₁ Kr) : x ∉ X := hK.off _ (kK (mem_rms.1 hx).2) x (mem_rms.1 hx).1 rfl
  have hY {z} (hz : z ∈ Y) (hzX : z ∉ X) : ∃ i < Js, z = v (g i) ∨ z = u (g i) := by
    rcases hS.mem z hz with h | ⟨i, hi, h | h⟩
    · exact (hzX h).elim
    · exact ⟨i, hi, .inl h⟩
    · exact ⟨i, hi, .inr h.1⟩
  have hYr {z} (hz : z ∈ Y) (hzX : z ∉ X) : ∃ i < Js, rep₁ z = g i := by
    obtain ⟨i, hi, rfl | rfl⟩ := hY hz hzX
    · exact ⟨i, hi, (hK.v1 _ (g1 i hi)).2⟩
    · exact ⟨i, hi, (hK.u1 _ (g1 i hi)).2⟩
  have hout {k z} (hk : k ∈ Kr) (hz : G.Adj (v k) z ∨ G.Adj (u k) z) : z ∈ Rms X₁ rep₁ Kr ∨ z = s k := by
    rcases hz with hz | hz
    · rcases hK.nv (kK hk) hz with h | h
      · exact .inr h
      · exact .inl (mem_rms.2 ⟨h.1, by rw [h.2]; exact hk⟩)
    · have h := hK.nu (kK hk) hz
      exact .inl (mem_rms.2 ⟨h.1, by rw [h.2]; exact hk⟩)
  let e : {k // k ∈ Kc} → Bool → Fin (m+1) := fun c a => if a then u c.1 else v c.1
  have ev (c) : e c false = v c.1 := rfl
  have eu (c) : e c true = u c.1 := rfl
  have eR (c a) : e c a ∈ Rms X₁ rep₁ Kr ∧ rep₁ (e c a) = c.1 := by
    cases a
    · exact ⟨vR (kc c.2), (hK.v1 _ (c1 c.2)).2⟩
    · exact ⟨uR (kc c.2), (hK.u1 _ (c1 c.2)).2⟩
  have eo (c a z) (h : G.Adj (e c a) z) : z ∈ Rms X₁ rep₁ Kr ∨ z = s c.1 := by
    cases a
    · exact hout (kc c.2) (.inl h)
    · exact hout (kc c.2) (.inr h)
  have eY (c a) : e c a ∉ Y := fun h => by
    obtain ⟨i, hi, h1⟩ := hYr h (RX (eR c a).1)
    exact c2 c.1 c.2 i hi (h1.symm.trans (eR c a).2)
  have ee (c c' a a') (h : e c a = e c' a' ∨ G.Adj (e c a) (e c' a')) : c = c' := by
    refine Subtype.ext ?_
    rw [← (eR c a).2, ← (eR c' a').2]
    rcases h with h | h
    · rw [h]
    · exact hK.cut.same _ (mem_rms.1 (eR c a).1).1 _ (mem_rms.1 (eR c' a').1).1 h
  have hRr {x} (hx : x ∈ R.image fun i => v (g i)) : ∃ i < Js, x = v (g i) ∧ u (rep₁ x) = u (g i) ∧ x ∈ Y ∧ u (g i) ∉ Y := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2, h3, _⟩ := hS.spare i hi
    exact ⟨i, h1, rfl, by rw [(hK.v1 _ (g1 i h1)).2], h2, h3⟩
  have cardC : Fintype.card {k // k ∈ Kc} = Kc.card := Fintype.card_coe _
  refine ⟨{k // k ∈ Kc}, Fin (m+1), inferInstance, inferInstance, Rms X₁ rep₁ Kr, Y, f₁, rep₁, R.image fun i => v (g i), fun x => u (rep₁ x), e,
    Subtype.val, Js + A + 48, Js, Js + A + 48 + 60 + 96*w + A, 60 + 96*w + A, ?_⟩
  exact
  { xy := hS.sub
    eq := hS.eqS
    base := hS.valid
    zero := ⟨s₀, hS.sub hs₀, by rw [hS.eqS s₀ hs₀]; exact h0⟩
    lab := fun y hy => by
      rcases hS.lab y hy with h | h | h
      · rw [hS.eqS y h]; have := (hA y h).1; omega
      · omega
      · omega
    len := fun d hd => by
      rcases hS.len d hd with h | h
      · exact .inl (len_small (fun y hy => (hA y hy).1) d h)
      · omega
    cov := fun d _ hd h => hS.cov d hd h
    yz := fun y hy hyX => by
      obtain ⟨i, hi, h⟩ := hY hy hyX
      have h1 : y ∈ Rms X₁ rep₁ Kr := by
        rcases h with rfl | rfl
        · exact vR (kg hi)
        · exact uR (kg hi)
      refine ⟨h1, fun z hz => ?_⟩
      have h2 : z ∈ Rms X₁ rep₁ Kr ∨ z = s (g i) := by
        rcases h with rfl | rfl
        exacts [hout (kg hi) (.inl hz), hout (kg hi) (.inr hz)]
      exact h2.imp_right (sX (g1 i hi))
    zx := fun x hx => RX hx
    zs := fun x hx => prev_mono (B:=X₁) (fun z hz h => (rms_out hK.cut hx h).resolve_right fun h1 => mem_compl.1 hz h1.1) (hK.x1 x (mem_rms.1 hx).1)
    v0 := fun x hx h => hV x hx (mem_rms.2 ⟨(mem_rms.1 h).1, kK (mem_rms.1 h).2⟩)
    hl :=
    { cl := fun x hx z hz h => (hK.cut.same x (mem_rms.1 hx).1 z (mem_rms.1 hz).1 h).symm
      cz := fun c a => ⟨(eR c a).1, (eR c a).2, fun z hz => (eo c a z hz).imp_right (sX (c1 c.2))⟩
      ci := Subtype.val_injective
      yc := fun y hy hyR c h => by
        obtain ⟨i, hi, h1⟩ := hYr hy (RX hyR)
        exact c2 c.1 c.2 i hi (h1.symm.trans h)
      nc := fun x hx c h => by
        obtain ⟨i, hi, _, h1, _⟩ := hRr hx
        have h : rep₁ (u (rep₁ x)) = c.1 := h
        rw [h1, (hK.u1 _ (g1 i hi)).2] at h
        exact c2 c.1 c.2 i hi h
      nz := fun x hx => by
        obtain ⟨i, hi, _, h1, _⟩ := hRr hx
        show u (rep₁ x) ∈ _ ∧ ∀ z, G.Adj (u (rep₁ x)) z → _
        rw [h1]
        refine ⟨uR (kg hi), fun z hz => ?_⟩
        have h := hK.nu (g1 i hi) hz
        exact mem_rms.2 ⟨h.1, by rw [h.2]; exact kg hi⟩
      ninj := fun x hx x' hx' h => by
        obtain ⟨i, hi, rfl, h1, _⟩ := hRr (mem_coe.1 hx)
        obtain ⟨i', hi', rfl, h1', _⟩ := hRr (mem_coe.1 hx')
        have h : u (rep₁ (v (g i))) = u (rep₁ (v (g i'))) := h
        rw [h1, h1'] at h
        rw [uu (g1 i hi) (g1 i' hi') h]
      nadj := fun x hx => by
        obtain ⟨i, hi, h0, h1, h2, h3⟩ := hRr hx
        show x ∈ Y ∧ G.Adj (u (rep₁ x)) x ∧ u (rep₁ x) ∉ Y
        rw [h1]
        exact ⟨h2, by rw [h0]; exact (hK.vu _ (g1 i hi)).symm, h3⟩
      nonly := fun x hx z hz hne hzY => by
        obtain ⟨i, hi, h0, h1, h2, h3⟩ := hRr hx
        have hz : G.Adj (u (rep₁ x)) z := hz
        rw [h1] at hz
        have h4 : z ∉ X := fun h4 => uN (g1 i hi) h4 hz
        obtain ⟨i', hi', rfl | rfl⟩ := hY hzY h4
        · exact hne (by rw [h0, auv (g1 i hi) (g1 i' hi') hz])
        · rw [auu (g1 i hi) (g1 i' hi') hz] at hz; exact G.loopless _ hz
      nsep := fun x hx x' hx' h => by
        obtain ⟨i, hi, _, h1, _⟩ := hRr hx
        obtain ⟨i', hi', _, h1', _⟩ := hRr hx'
        have h : G.Adj (u (rep₁ x)) (u (rep₁ x')) := h
        rw [h1, h1'] at h
        rw [auu (g1 i hi) (g1 i' hi') h] at h; exact G.loopless _ h
      st := fun Q hQ x hx hxW => by
        have hk := kK (mem_rms.1 hx).2
        refine prev_pair ht (hK.vu _ hk) (fun z hz => ?_) fun h => hxW ((@mem_filter _ _ (_) _ _).1 h).1
        obtain ⟨h1, h2, h3⟩ := (@mem_filter _ _ (_) _ _).1 hz
        rw [mem_insert, mem_singleton, ← h3]
        rcases mem_union.1 h1 with h1 | h1
        · obtain ⟨i, hi, rfl | rfl⟩ := hY h1 (RX h2)
          · rw [(hK.v1 _ (g1 i hi)).2]; exact .inl rfl
          · rw [(hK.u1 _ (g1 i hi)).2]; exact .inr rfl
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
          obtain ⟨i, hi, _, h4, _⟩ := hRr (hQ hy)
          rw [h4, (hK.u1 _ (g1 i hi)).2]; exact .inr rfl }
    z1 := by
      have h1 : Kc.card ≤ (Rms X₁ rep₁ Kr).card := card_le_card_of_injOn v (fun k hk => vR (kc hk)) fun k hk k' hk' h => vv (c1 hk) (c1 hk') h
      have h1 : (Kc.card : ℝ) ≤ (Rms X₁ rep₁ Kr).card := by exact_mod_cast h1
      linarith only [h1, n3]
    z2 := by
      refine le_trans (Nat.cast_le.2 ((rms_card hK.cut Kr).trans (Nat.mul_le_mul_right _ ?_))) n4
      rw [hKr]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (card_range _).le) _)
    y0 := le_trans (Nat.cast_le.2 hS.card) n5
    jc := le_trans (Nat.cast_le.2 (by omega)) n5
    j0 := by
      push_cast at n6 ⊢
      linarith only [n6, (Nat.cast_nonneg A : (0:ℝ) ≤ A), (Nat.cast_nonneg w : (0:ℝ) ≤ w)]
    eC := by push_cast at n6 ⊢; linarith only [n6]
    el := by push_cast at n6 ⊢; linarith only [n6, (Nat.cast_nonneg A : (0:ℝ) ≤ A)]
    rep' := fun d hd hd2 hdl => by
      have h1 : d + Js ≤ m := not_lt.1 fun h1 => hdl (hS.cov d hd h1)
      have h2 : ((R.image fun i => v (g i)).filter fun r => ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ Y.image f₁ ∧ distLabel x (f₁ r) = d) =
          R.image fun i => v (g i) := filter_true_of_mem fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        exact hS.repair (fun z hz => (hA z hz).1) (by omega) hd h1 (by omega) hi
      rw [h2, card_image_of_injOn fun i hi i' hi' h => g2 i (hS.spare i hi).1 i' (hS.spare i' hi').1
        (vv (g1 i (hS.spare i hi).1) (g1 i' (hS.spare i' hi').1) h)]
      have h3 : (Js : ℝ) ≤ 200*R.card := by exact_mod_cast hS.many
      linarith only [h3, n7]
    cx0 := by
      rw [cardC]
      have : (0:ℝ) < Kc.card := by linarith only [n3, mul_nonneg hβ m0.le]
      exact_mod_cast this
    cx1 := by rw [cardC]; exact n9
    cx2 := by rw [cardC]; exact n8
    cg := fun c a y hy h => by
      rcases eo c a y h with h1 | h1
      · exact (RX h1 hy).elim
      · rw [h1]; exact c3 c.1 c.2
    ends := fun H E eG eY' ef hq hE h1 h2 h3 n b l J₂ Eh hn hb hl hP hβ' hC => by
      subst eG; subst eY'; subst ef
      have cell : CellsI E e (fun c => s c.1) A (Js + A + 48) :=
      { ne := fun c h => (hK.vu _ (c1 c.2)).ne h
        sub := fun c a => ⟨mem_compl.2 (h1 c a).1, eY c a, (h1 c a).2⟩
        sep := fun c c' hne a a' => ⟨fun h => hne (ee c c' a a' (.inl h)), fun h => hne (ee c c' a a' (.inr h))⟩
        adj := fun c => hK.vu _ (c1 c.2)
        nb := fun c => by
          have key (a z) (hz : z ∈ E.Y₀) (h : E.G.Adj (e c a) z) : z ∈ X := by
            refine Classical.byContradiction fun h4 => ?_
            obtain ⟨i, hi, h5⟩ := hYr hz h4
            rcases eo c a z h with h6 | h6
            · exact c2 c.1 c.2 i hi (h5.symm.trans ((hK.cut.same _ (mem_rms.1 (eR c a).1).1 _ (mem_rms.1 h6).1 h).symm.trans (eR c a).2))
            · exact h4 (sX (c1 c.2) h6)
          constructor
          · ext z
            unfold Env.nbs
            rw [mem_filter, mem_singleton]
            refine ⟨fun h => xs.uniq (vX (c1 c.2)) (key false z h.1 h.2) (hK.s1 _ (c1 c.2)).2 h.2 (hK.vs _ (c1 c.2)), fun h => ?_⟩
            rw [h]; exact ⟨hS.sub (hK.s1 _ (c1 c.2)).2, hK.vs _ (c1 c.2)⟩
          · exact filter_eq_empty_iff.2 fun z hz h => uN (c1 c.2) (key true z hz h) h
        lab := fun c => by rw [hS.eqS _ (hK.s1 _ (c1 c.2)).2]; exact (hA _ (hK.s1 _ (c1 c.2)).2).1
        gap := fun c h => h2 c false _ (hK.s1 _ (c1 c.2)).2 (hK.vs _ (c1 c.2)) h
        free := fun z hz h => by
          rcases hS.lab z hz with h4 | h4 | h4
          · rw [hS.eqS z h4]; have := (hA z h4).2; omega
          · omega
          · omega }
      have p1 : 2^l*b + 24 ≤ Kc.card := by
        have : ((2^l*b + 24 : ℕ) : ℝ) ≤ Kc.card := by rw [Nat.cast_add]; push_cast at hβ' ⊢; linarith only [hβ', n3]
        exact_mod_cast this
      have p2 : 2*(2^l*b) + (3*A + Js + 48) < m := by
        have : ((2*(2^l*b) + (3*A + Js + 48) : ℕ) : ℝ) < m := by
          rw [Nat.cast_add, Nat.cast_mul]; push_cast at hβ' n10 ⊢; linarith only [hβ', n10]
        exact_mod_cast this
      have hR := (cell.good (r:=r) (Eh:=Eh) (q:=E.C.q) (c:=Js + A + 48 + 60 + 96*w + A) hE hw hP E.C.q0.le hq rfl (by omega) hr (by omega)).up hL hLr
      refine ⟨tI E.C.q Eh (Js + A + 48) (Js + A + 48 + 60 + 96*w + A) e, rfl, fun c τ => ?_, fun τ k => (tI_g hP E.C.q0.le hq τ k).2.1, hR, ?_⟩
      · have h4 : (tI (m:=m) E.C.q Eh (Js + A + 48) (Js + A + 48 + 60 + 96*w + A) e).A τ = {false} ∨
            (tI (m:=m) E.C.q Eh (Js + A + 48) (Js + A + 48 + 60 + 96*w + A) e).A τ = univ := by
          by_cases h5 : τ.2 = 0
          · exact .inl (if_pos h5)
          · exact .inr (if_neg h5)
        unfold Struct.Sub
        rcases h4 with h4 | h4 <;> rw [h4]
        · rw [image_singleton, card_singleton]; exact Nat.le_add_left _ _
        · have h5 : (univ : Finset Bool).image (e c) = {v c.1, u c.1} := by
            ext z
            simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Bool.exists_bool, ev, eu]
            exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
          rw [h5, card_pair (hK.vu _ (c1 c.2)).ne]
          have : 0 < (internal E.G {v c.1, u c.1}).card := card_pos.2 ⟨s(v c.1, u c.1), Fam.mem_internal.2 ⟨hK.vu _ (c1 c.2), by simp, by simp⟩⟩
          omega
      · obtain ⟨r1, r2, r3, r4, r5⟩ := cell.ends (n:=n) (J₂:=J₂) hR hP hq rfl (by rw [cardC]; exact p1) (by omega) (by omega)
          (fun c j h => by obtain ⟨y, hy, h4⟩ := h3 _ _ h; exact uN (c1 c.2) hy h4) hC
        exact ⟨r1, r2, r3, r4, r5.trans (by push_cast; exact le_rfl)⟩ }
end

end LargeTrees.Place
