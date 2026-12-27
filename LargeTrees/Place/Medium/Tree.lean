import LargeTrees.Place.Medium.Draw
import LargeTrees.Place.Medium.Finish
import LargeTrees.Place.Medium.PlaceCore

/-!
# Trees whose parts are chosen

`med_tree`: a core with its start, kinds of parents, blocks on bare paths and a parity rule, with the stated numbers, gives a graceful labelling.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function Real RandomTree RandomTree.Prune RandomTree.Colour LargeTrees.Rows LargeTrees.Place.Med
open scoped Classical

theorem prob_cond {A B : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B) (U : A × B → Prop) : prob (both p q) U = mean p fun a => prob q fun b => U (a, b) := by
  simp only [prob_eq]
  unfold mean
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => mul_assoc _ _ _

variable {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {kd : Fin (m+1) → ℕ} {f₀ : Fin (m+1) → Fin (m+1)} {vt : Fin T → Fin (m+1)} {Bs : ℕ → Finset (Fin (m+1))}

/-- The start, before the core is placed. -/
structure Strt₀ (G : SimpleGraph (Fin (m+1))) (X₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (E e : ℕ) (u w x v : Fin (m+1)) (B : ℕ → Finset (Fin (m+1))) : Prop where
  e1 : 1 ≤ e
  e2 : e ≤ 2
  mu : u ∈ X₀
  mw : w ∈ X₀
  mx : x ∈ X₀
  mv : v ∈ X₀
  uw : G.Adj u w
  wx : G.Adj w x
  fu : (f₀ u).val = 0
  fw : (f₀ w).val = m
  fx : (f₀ x).val = e
  fv : (f₀ v).val = m - e
  huv : u ≠ v
  Lu : 65536 ≤ (lat G u).card
  Lv : 65536 ≤ (lat G v).card
  hB : ∀ h < 2*E, 256 * ro h ≤ ∑ s ∈ B h, (lat G s).card ∧ (∀ s ∈ B h, f₀ s ∈ Ow m h) ∧ u ∉ B h ∧ v ∉ B h
  hBd : ∀ h < 2*E, ∀ h' < 2*E, h ≠ h' → Disjoint (B h) (B h')
  hBC : ∀ h < 2*E, B h ⊆ X₀
  av : ∀ y ∈ X₀, y ≠ u → y ≠ w → y ≠ x → y ≠ v → Fine E (f₀ y)

theorem Strt₀.up {E e : ℕ} {u w x v : Fin (m+1)} {B : ℕ → Finset (Fin (m+1))} (h : Strt₀ G X₀ f₀ E e u w x v B) (hk : Skel G X₀ C) {fc : Fin (m+1) → Fin (m+1)} (hf : Set.EqOn fc f₀ ↑X₀)
    (hv : ∀ y ∈ C, y ∉ X₀ → Fine E (fc y)) (ku : kd u = 5) (kv : kd v = 5) (kB : ∀ i < 2*E, ∀ s ∈ B i, kd s = 5) : Strt G C fc E e u w x v B (slv G kd) := by
  have hl {y} (hy : kd y = 5) : slv G kd y = lat G y := if_pos hy
  exact {
    e1 := h.e1, e2 := h.e2, mu := hk.sub h.mu, mw := hk.sub h.mw, mx := hk.sub h.mx, mv := hk.sub h.mv, uw := h.uw, wx := h.wx
    fu := by rw [hf (mem_coe.2 h.mu)]; exact h.fu
    fw := by rw [hf (mem_coe.2 h.mw)]; exact h.fw
    fx := by rw [hf (mem_coe.2 h.mx)]; exact h.fx
    fv := by rw [hf (mem_coe.2 h.mv)]; exact h.fv
    huv := h.huv
    hL := fun y l hl => by
      obtain ⟨_, h1, h2⟩ := mem_slv.1 hl
      have h3 := lp_spec h1
      rw [h2] at h3
      exact ⟨(hk.leaf l h1).1, h3⟩
    Lu := by rw [hl ku]; exact h.Lu
    Lv' := by rw [hl kv]; exact h.Lv
    hB := fun i hi => by
      obtain ⟨h1, h2, h3⟩ := h.hB i hi
      refine ⟨h1.trans (le_of_eq (sum_congr rfl fun s hs => by rw [hl (kB i hi s hs)])), fun s hs => ?_, h3⟩
      rw [hf (mem_coe.2 (h.hBC i hi hs))]; exact h2 s hs
    hBd := h.hBd
    hBC := fun i hi => (h.hBC i hi).trans hk.sub
    av := fun y hy h1 h2 h3 h4 => by
      by_cases h5 : y ∈ X₀
      · rw [hf (mem_coe.2 h5)]; exact h.av y h5 h1 h2 h3 h4
      · exact hv y hy h5 }

/-- Number of leaves of kind `k`. -/
theorem wk_sum (hk : Skel G X₀ C) (vti : Injective vt) (vts : ∀ y, (y ∈ C ∧ y ∉ X₀) ↔ ∃ j, vt j = y) {k : ℕ} (hX : ∀ y ∈ X₀, kd y ≠ k) : ∑ j, wk G kd vt k j = (lvs G kd k).card := by
  have ex (l : {l // l ∈ lvs G kd k}) : ∃ j, vt j = lp G l.1 := (vts _).1 ⟨(hk.leaf _ (mem_lvs.1 l.2).1).2, fun h => hX _ h (mem_lvs.1 l.2).2⟩
  choose σ hσ using ex
  have h1 := cnt_sites (σ:=σ) (w:=wk G kd vt k) (fun j => site_w vti hσ j) fun _ => True
  simp only [ind_pos trivial, mul_one, filter_True, card_univ, Fintype.card_coe] at h1
  exact h1.symm

theorem LfT_card (o : Bool) : (univ.filter fun l => loF G kd l = o).card = (lvs G kd (if o = true then 3 else 4)).card := by
  refine card_bij (fun l _ => l.1) (fun l hl => ?_) (fun l _ l' _ h => Subtype.ext h) fun l hl => ?_
  · have h1 := (mem_filter.1 hl).2
    obtain ⟨h2, h4⟩ := l.leaf
    unfold loF at h1
    refine mem_lvs.2 ⟨h2, ?_⟩
    cases o
    · have h5 := of_decide_eq_false h1
      exact h4.resolve_left h5
    · exact of_decide_eq_true h1
  · cases o
    · refine ⟨⟨l, mem_union_right _ hl⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      refine decide_eq_false fun h => ?_
      have h1 : kd (lp G l) = 4 := (mem_lvs.1 hl).2
      dsimp only at h; omega
    · exact ⟨⟨l, mem_union_left _ hl⟩, mem_filter.2 ⟨mem_univ _, decide_eq_true (mem_lvs.1 hl).2⟩, rfl⟩

theorem Uo_card (ht : G.IsTree) (hC : C.Nonempty) (f : Fin (m+1) → Fin (m+1)) : (Uo G C f).card ≤ 2 * C.card := by
  have h1 : Uo G C f ⊆ (C.image fun y => ((1 : Fin 3), f y)) ∪ (internal G C).image fun e => (ob 2 (partialLength f e) : Nm m) := by
    rintro ⟨i, y⟩ hy
    rcases (mem_filter.1 hy).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> subst h1
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
      exact mem_union_left _ (mem_image.2 ⟨p, hp, rfl⟩)
    · obtain ⟨e, he, h3⟩ := mem_image.1 h2
      exact mem_union_right _ (mem_image.2 ⟨e, he, by rw [h3]; exact ob_fin _ _⟩)
  have h2 := internal_le ht hC
  exact (card_le_card h1).trans ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega)))

set_option maxHeartbeats 1600000 in
theorem med_tree (L : ℕ) {ε₂ : ℝ} (hε₂ : 0 < ε₂) : ∃ q₀ γ c₃ : ℝ, 0 < q₀ ∧ 0 < γ ∧ 0 < c₃ ∧
    ∀ {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {kd : Fin (m+1) → ℕ} {f₀ : Fin (m+1) → Fin (m+1)} {vt : Fin T → Fin (m+1)} {Bs : ℕ → Finset (Fin (m+1))}
      {E e₀ : ℕ} {u w' x v : Fin (m+1)} {B₀ : ℕ → Finset (Fin (m+1))} {Bk : Type} [Fintype Bk] {bv : Bk → ℕ → Fin (m+1)} {θ : Fin T → (Fin T → Fin (m+1)) → ℕ}
      (_ : Skel G X₀ C) (_ : COrd G X₀ C vt Bs) (_ : Valid G X₀ f₀) (_ : Strt₀ G X₀ f₀ E e₀ u w' x v B₀) (_ : Blks G C L bv) (_ : ∀ j g, θ j g < 2)
      (_ : ∀ j g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → θ j g = θ j g')
      (_ : ∀ g : Fin T → Fin (m+1), (∀ j, kd (vt j) = 0 → (g j).val % 2 = θ j g) → (∃ y, y ∉ C ∧ Even (G.degree y) ∧ ∀ β i, i < L → y ≠ bv β i) ∨
        ((∀ y, Even (G.degree y) → y ∈ C) ∧ (∑ y ∈ univ.filter (fun y => Even (G.degree y)), (clab vt f₀ g y).val) % 2 = 0))
      (_ : ∀ y ∈ X₀, kd y ≠ 1 ∧ kd y ≠ 2) (_ : kd u = 5) (_ : kd v = 5) (_ : ∀ i < 2*E, ∀ s ∈ B₀ i, kd s = 5)
      -- scales
      {i J₀ J n w Y : ℕ} {q τ c D ε δ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/5) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m) (_ : i ≤ E) (_ : J₀ = 65536 * 2^E) (_ : 4 * J₀ ≤ m) (_ : 5 * C.card ≤ 64 * 2^i)
      (_ : Rt m J J₀ n q τ c D) (_ : 0 < w) (_ : L % 2 = 0) (_ : 0 < L) (_ : 0 ≤ ε) (_ : ε ≤ 1) (_ : 0 ≤ δ) (_ : 2*w + 4 ≤ Y) (_ : 1664 * 2^i < Y) (_ : 2*Y + 2 ≤ J) (_ : 2*J + 4*Y ≤ m) (_ : J₀ ≤ J)
      -- bulk
      (_ : ∀ y ∈ X₀, kd y = 3 ∨ kd y = 4 → f₀ y ∈ Wk m i E (kd y) 0)
      {Pb : ℝ} (_ : ∀ k, k = 3 ∨ k = 4 → (1-ε) * (((m+1) * (1-q) - ct m J J₀ w c D) / 2) ≤ ((lvs G kd k).card : ℝ)) (_ : (1-ε) * ct m J J₀ w c D ≤ L * Fintype.card Bk)
      (_ : 0 < Fintype.card Bk ∨ c = 0) (_ : Nonempty Bk → 1 ≤ δ * Fintype.card Bk) (_ : ∀ k, k = 3 ∨ k = 4 → 1 ≤ δ * ((lvs G kd k).card : ℝ) ∧ Pb ≤ δ * ((lvs G kd k).card : ℝ))
      (_ : ∀ y ∈ C, ((lat G y).card : ℝ) ≤ Pb)
      -- spread of the tests
      {W a b Rl b' Rl' νm R R' Rf B b₁ b₂ ε₃ Θ cr ρ₁ ρ' ν : ℝ} (_ : 0 < W) (_ : ∀ j, kd (vt j) = 1 ∨ kd (vt j) = 2 → ((lat G (vt j)).card : ℝ) ≤ W) (_ : a = W * Lc m Bool)
      (_ : b = 2 * ((lvs G kd 1).card : ℝ) / ((m+1 : ℕ) : ℝ)) (_ : Rl = Rel W (lvs G kd 1).card (64*2^i) C.card (Lc m Bool))
      (_ : b' = 2 * ((lvs G kd 2).card : ℝ) / (64*2^E)) (_ : Rl' = Rel W (lvs G kd 2).card (64*2^i) C.card (Lc m Bool))
      (_ : νm = W * Lc m Bool + 2 * ((lvs G kd 1).card * ((2*(65536*2^E) + 5*C.card) / ((m+1 : ℕ) : ℝ))))
      -- the draw
      (_ : 2*δ + 8*L/w ≤ q₀) (_ : 2*(a + b*(3*Y : ℕ)) ≤ R) (_ : 2*(Rl + 2*a) ≤ R) (_ : 2*(a + b'*(3*Y : ℕ)) ≤ R') (_ : 2*(Rl' + 2*a) ≤ R') (_ : ((3*Y : ℕ) : ℝ) ≤ Rf) (_ : 2 * (C.card : ℝ) ≤ Rf)
      (_ : 2*(a+b) ≤ B) (_ : 2*(a+b') ≤ B) (_ : 1 ≤ B) (_ : B * (log (2 * ((8*(m+1)+2 : ℕ) : ℝ) + 1) + 1) ≤ γ * m) (_ : 6 * ((8*(m+1)+2 : ℕ) : ℝ) * exp (-(c₃ * m / B)) ≤ 1/8)
      (_ : prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => ¬ Lsts m (cs q) (drawn (Colours.sel 0) y)) ≤ 1/8)
      (_ : 0 ≤ b₁) (_ : 0 ≤ b₂) (_ : ((m+1 : ℕ) : ℝ) * (2 * exp (-(b₁^2 / (2*(B*((lvs G kd 2).card : ℝ)))))) ≤ 1/8) (_ : 2 * exp (-(b₂^2 / (2*(1*((m+1 : ℕ) : ℝ))))) ≤ 1/8)
      -- the rows statement
      (_ : ∀ σ : {l // l ∈ lvs G kd 1} → Fin T, (∀ c, vt (σ c) = lp G c.1) → prob (both (product fun _ : Fin T => LargeTrees.Rows.unif m) (product (mcol m J q τ hq hq1 hτ hτ1 hm).P))
        (fun z => ¬ ∀ (C' : Type) [Fintype C'] (ι : C' → {l // l ∈ lvs G kd 1}) (Uc : {l // l ∈ lvs G kd 1} → Prop) (X : Finset (Nm m)),
          MEd (fun c => z.1 (σ c)) ι J ρ' ν (drawn (Colours.sel 0) z.2) X Uc → (ME X : Finset (LargeTrees.Rows.Md C' m)).val ∈ (med fun c' => z.1 (σ (ι c'))).T) ≤ 1/16)
      -- the end step
      (_ : bnd m (1664*2^i) L n w ε D δ (3*(m+1 : ℕ)) Rf 1 + ε₂ * m ≤ ε₃ * J) (_ : bnd m (1664*2^i) L n w ε D δ J Rf 1 + ε₂ * m ≤ cr)
      (_ : bnd m (1664*2^i) L n w ε D δ ((lvs G kd 1).card : ℝ) R B + ε₂ * m ≤ ε₃ * J) (_ : bnd m (1664*2^i) L n w ε D δ ((lvs G kd 2).card : ℝ) R' B + ε₂ * m ≤ Θ)
      (_ : 0 ≤ ε₃) (_ : 0 < cr) (_ : 0 ≤ Θ) (_ : 0 ≤ ρ₁) (_ : cs q ≤ 1)
      (_ : 2 * (C.card : ℝ) ≤ ε₃ * J) (_ : 2 * (J₀ : ℝ) ≤ ε₃ * J) (_ : 2 * (Rl + 2*a) ≤ ε₃ * J) (_ : 4 * (a + b*(3*J₀ : ℕ)) ≤ ε₃ * J)
      (_ : B * log (2 * ((5*(m+1) : ℕ) : ℝ)) + 2 * ((lvs G kd 1).card * Θ / cr) ≤ ε₃ * J) (_ : 4 * (J : ℝ) ≤ ε₃ * m) (_ : 4 * (a + b*(3*J : ℕ)) ≤ ε₃ * m)
      (_ : 3 * cr ≤ q * (lvs G kd 2).card - b₁ - Rl') (_ : B * log (2 * ((5*(m+1) : ℕ) : ℝ)) + 2 * ((lvs G kd 2).card * Θ / cr) ≤ cr) (_ : 0 < (lvs G kd 2).card)
      (_ : 56*ε₃ + 19*ρ₁ + 3/m ≤ cs q/2) (_ : 40*ε₃ + 128*ρ₁/cs q ≤ ρ') (_ : 8 * B * log ((4*(m+1) : ℕ) : ℝ) ≤ 8*ε₃ * m) (_ : ((lvs G kd 1).card : ℝ) ≤ m)
      (_ : νm ≤ ν * m) (_ : q * ((m+1 : ℕ) : ℝ) + b₂ + 8*ε₃ * m + νm ≤ (lvs G kd 1).card + ρ₁ * m), ∃ f', Valid G univ f' ∧ Set.EqOn f' f₀ ↑X₀ := by
  obtain ⟨q₀, γ, c₃, hq₀, hγ, hc₃, main⟩ := med_draw L hε₂
  refine ⟨q₀, γ, c₃, hq₀, hγ, hc₃, ?_⟩
  intro m T G X₀ C kd f₀ vt Bs E e₀ u w' x v B₀ Bk _ bv θ hk hO hf hst hb hθ hθl hpar hkX ku kv kB i J₀ J n w Y q τ c D ε δ hq hq1 hτ hτ1 hm hi hE hJm4 hC5 hRt hw L2 L0 ε0 ε1 δ0 hYw hYH hYJ hJm hJ0 hX34
    Pb bW bB bB0 bB1 bW1 bP W a b Rl b' Rl' νm R R' Rf B b₁ b₂ ε₃ Θ cr ρ₁ ρ' ν hW0 hW ea eb eR eb' eR' eν dq dR1 dR2 dR1' dR2' dF1 dF2 dB1 dB2 dB3 dl1 dl2 hLs hb₁ hb₂ dd1 dd2 hR
    t1 t0 t2 t3 hε₃ hcr hΘ hρ₁ hcs k1 k2 k3 k4 k5 k6 k7 r1 r5 r0 n1 n2 n3 n4 n5 n6
  subst hE
  have hvi := hO.inj
  have hX : X₀.Nonempty := ⟨u, hst.mu⟩
  have hvt : ∀ y, (y ∈ C ∧ y ∉ X₀) ↔ ∃ j, vt j = y := fun y => by
    rw [← hO.bT, hO.mem _ le_rfl]
    constructor
    · rintro ⟨h1 | ⟨j, _, h1⟩, h2⟩
      · exact absurd h1 h2
      · exact ⟨j, h1⟩
    · rintro ⟨j, rfl⟩
      exact ⟨.inr ⟨j, j.2, rfl⟩, hO.out j⟩
  have ex (l : {l // l ∈ lvs G kd 1}) : ∃ j, vt j = lp G l.1 := (hvt _).1 ⟨(hk.leaf _ (mem_lvs.1 l.2).1).2, fun h => (hkX _ h).1 (mem_lvs.1 l.2).2⟩
  choose σ hσ using ex
  let Rw (z : Fin T → Fin (m+1)) (y : Fin (m+1) → Col 0) : Prop := ∀ (C' : Type) [Fintype C'] (ι : C' → {l // l ∈ lvs G kd 1}) (Uc : {l // l ∈ lvs G kd 1} → Prop) (X : Finset (Nm m)),
    MEd (fun c => z (σ c)) ι J ρ' ν (drawn (Colours.sel 0) y) X Uc → (ME X : Finset (LargeTrees.Rows.Md C' m)).val ∈ (med fun c' => z (σ (ι c'))).T
  have hR1 := hR σ hσ
  rw [prob_cond] at hR1
  have hH1 : mean (product fun _ : Fin T => LargeTrees.Rows.unif m) (fun z => 4 * prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) fun y => ¬ Rw z y) < 1/2 := by
    rw [RandomTree.Colour.mul]
    refine (mul_le_mul_of_nonneg_left hR1 (by norm_num)).trans_lt (by norm_num)
  obtain ⟨g, z, P, hz, hPz, hfe, hP, hFi, hWi⟩ := med_place (kd:=kd) hk hO hX hf hkX hi hJm4 hC5 hθ hθl hW0 hW (wk_sum hk hvi hvt fun y hy => (hkX y hy).1).le (wk_sum hk hvi hvt fun y hy => (hkX y hy).2).le (fun z => mul_nonneg (by norm_num) (prob_nn _ _)) hH1
  rw [← eν, ← ea, ← eb, ← eR, ← eb', ← eR'] at hP
  set fc := clab vt f₀ g with hfc
  have hUo : ((Uo G C fc).card : ℝ) ≤ 2 * C.card := by exact_mod_cast Uo_card hk.tree (hX.mono hk.sub) fc
  have hWl (l : LfT G kd) : ∃ θ', fc (lp G l.1) ∈ Wk m i E (kd (lp G l.1)) θ' := by
    by_cases h : lp G l.1 ∈ X₀
    · exact ⟨0, by rw [hfe (mem_coe.2 h)]; exact hX34 _ h l.leaf.2⟩
    · obtain ⟨j, hj⟩ := (hvt (lp G l.1)).1 ⟨(hk.leaf _ l.leaf.1).2, h⟩
      have h2 := hWi j (by rw [hj]; rcases l.leaf.2 with h | h <;> omega)
      rw [hj] at h2
      exact ⟨_, h2⟩
  have h2i := Nat.one_le_two_pow (n:=i)
  have hiE : 2^i ≤ 2^E := Nat.pow_le_pow_right (by norm_num) hi
  have eb01 (l : LfT G kd) : 1 ≤ eF G kd fc l ∧ eF G kd fc l ≤ 1664 * 2^i := by
    unfold eF loF
    obtain ⟨θ', hWl'⟩ := hWl l
    rcases (mem_filter.1 hWl').2 with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, _⟩ | ⟨_, h3, h4, _⟩
    · rw [if_pos (decide_eq_true h)]; omega
    · rw [if_neg (by rw [decide_eq_true_iff]; omega)]; omega
    · rcases l.leaf.2 with h' | h' <;> omega
    · rcases l.leaf.2 with h' | h' <;> omega
  have hcd (o : Bool) := LfT_card (G:=G) (kd:=kd) o
  have hk34 (o : Bool) : (if o = true then 3 else 4) = 3 ∨ (if o = true then 3 else 4) = 4 := by cases o <;> simp
  have hB : Bd (loF G kd) (eF G kd fc) m J (65536*2^E) n L w (1664*2^i) q τ c D ε δ Bk := {
    rt := hRt, hw := hw, L2 := L2, L0 := L0, e0 := fun l => (eb01 l).2, e1 := fun l => (eb01 l).1, HJ := by omega, ε0 := ε0, ε1 := ε1
    W := fun o => by rw [hcd]; exact bW _ (hk34 o)
    B := bB, B0 := bB0, δ0 := δ0
    W1 := fun o => by rw [hcd]; exact (bW1 _ (hk34 o)).1
    B1 := bB1
    site := fun o x => by
      rw [hcd]
      refine le_trans ?_ (bW1 _ (hk34 o)).2
      rcases (univ.filter fun l : LfT G kd => loF G kd l = o ∧ eF G kd fc l = x).eq_empty_or_nonempty with h | ⟨l₀, h⟩
      · rw [h, card_empty, Nat.cast_zero]
        have h1 : u ∈ C := hk.sub hst.mu
        obtain ⟨l, hl⟩ := card_pos.1 r0
        exact (Nat.cast_nonneg _).trans (bP (lp G l) (hk.leaf _ (mem_lvs.1 hl).1).2)
      · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (t:=lat G (lp G l₀.1)) (fun l => l.1) (fun l hl => ?_) fun l _ l' _ h => Subtype.ext h)) (bP (lp G l₀.1) (hk.leaf _ l₀.leaf.1).2)
        obtain ⟨_, h1, h2⟩ := mem_filter.1 h
        obtain ⟨_, h3, h4⟩ := mem_filter.1 hl
        refine mem_lat.2 ⟨l.leaf.1, hP.val.inj (mem_coe.2 (hk.leaf _ l.leaf.1).2) (mem_coe.2 (hk.leaf _ l₀.leaf.1).2) (Fin.ext ?_)⟩
        have h5 := h4.trans h2.symm
        unfold eF at h5
        rw [h3, h1] at h5
        have h6 := (fc (lp G l.1)).2
        have h7 := (fc (lp G l₀.1)).2
        split at h5 <;> omega }
  have hM1 : ((lvs G kd 1).card : ℝ) ≤ 2*m := n4.trans (by have : (0:ℝ) ≤ m := Nat.cast_nonneg _; linarith only [this])
  have hM2 : ((lvs G kd 2).card : ℝ) ≤ 2*m := by
    have h1 : (lvs G kd 2).card ≤ 2*m := (card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
    exact_mod_cast h1
  have hQ : prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => ¬ Rw z y) ≤ 1/4 := by linarith only [hz]
  obtain ⟨y, Mp, y1, y2, y3, y4, y5, z1, z2, g1, g0, g2, g3⟩ := main hq hq1 hτ hτ1 hm hB hYw hYH (by omega) (J₁:=49152*2^E) (by omega) dq hP.s1 hP.s2 hP.r1 hP.r2 hP.hx dR1 dR2 dR1' dR2' dF1 (hUo.trans dF2)
    dB1 dB2 dB3 hM1 hM2 (Nat.cast_pos.2 r0) dl1 dl2 hQ hLs hb₁ hb₂ dd1 dd2
  refine Exists.imp (fun f' h => ⟨h.1, fun y hy => (h.2 (mem_coe.2 (hk.sub (mem_coe.1 hy)))).trans (hfe hy)⟩) <| med_finish hk hP hb (hst.up hk hfe (fun y hy hy' => ?_) ku kv kB) hst.mu rfl hB hYJ hJm hJ0 y2 y3 y4 y5 z1 z2 (g1.trans t1) (g0.trans t0) (fun x h1 h2 => (g2 x h1 h2).trans t2) (fun x h1 h2 => (g3 x h1 h2).trans t3)
    hσ (ρ':=ρ') (ν:=ν) ?_ (hpar g fun j hj => ?_) hε₃ ?_ hcs hcr hΘ (by linarith only [dB3]) hρ₁ (hUo.trans k1) k2 k3 k4 k5 k6 k7 r1 le_rfl dB1 dB2 r5 r0 n1 n2 n3 n4 n5 n6 hm
  · obtain ⟨j, rfl⟩ := (hvt y).1 ⟨hy, hy'⟩
    exact hFi j
  · have h1 : (fun c => P (σ c)) = fun c => z (σ c) := funext fun c => hPz _ (by rw [hσ]; exact (mem_lvs.1 c.2).2)
    intro C' _ ι Uc X h2
    have h3 : (fun c' => P (σ (ι c'))) = fun c' => z (σ (ι c')) := funext fun c' => congrFun h1 (ι c')
    rw [h1] at h2
    rw [h3]
    exact y1 C' ι Uc X h2
  · have h1 := hWi j (by omega)
    rw [hj, hfc, clab_at hvi] at h1
    rcases (mem_filter.1 h1).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩
    · omega
    · omega
    · omega
    · exact h
  · unfold cs; positivity

end LargeTrees.Place
