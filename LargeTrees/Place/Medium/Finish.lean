import LargeTrees.Place.Medium.Assemble
import LargeTrees.Place.Medium.LeafKinds
import LargeTrees.Place.Medium.Repairs
import LargeTrees.Place.Medium.Tests

/-!
# From a placed core and a good draw to a graceful labelling

`med_finish`: assembly, repairs and the greedy end step, for a placed core and one draw with the properties given by `med_draw` and `med_rows`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function Real RandomTree RandomTree.Prune LargeTrees.Rows LargeTrees.Place.Med
open scoped Classical

variable {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {kd : Fin (m+1) → ℕ}

set_option maxHeartbeats 1600000 in
theorem med_finish {J₀ J n L w H Y E e₀ : ℕ} {q τ c D ε δ : ℝ} {fc : Fin (m+1) → Fin (m+1)} {vt P : Fin T → Fin (m+1)} {wc wr : Fin T → ℝ} {cn : Fin T → Finset (Fin 4 × ℤ × ℤ)}
    {a b Rl M a' b' Rl' M' νm : ℝ} {Bk : Type} [Fintype Bk] {bv : Bk → ℕ → Fin (m+1)} {u w' x v : Fin (m+1)} {B₀ : ℕ → Finset (Fin (m+1))}
    (hk : Skel G X₀ C) (hp : Placed G X₀ C kd J₀ fc vt P wc wr cn a b Rl M a' b' Rl' M' νm) (hb : Blks G C L bv) (hst : Strt G C fc E e₀ u w' x v B₀ (slv G kd)) (hu : u ∈ X₀)
    (hE : J₀ = 65536 * 2^E) (hB : Bd (loF G kd) (eF G kd fc) m J J₀ n L w H q τ c D ε δ Bk) (hYJ : 2*Y + 2 ≤ J) (hJm : 2*J + 4*Y ≤ m) (hJ0 : J₀ ≤ J)
    -- the draw
    {G₀ : Finset (Nm m)} {Mp : Finset (Edg m L w (LfT G kd) Bk)} {c₀ b₁ N₁ N₂ ε₃ Θ : ℝ} (hL : Lsts m c₀ G₀) (hN : ∀ z ∈ G₀, ¬ Never m J z)
    (dr : ∀ d, 1 ≤ d → d ≤ m → q * ∑ j, wr j * ind ((P j).val + d ≤ m) - b₁ ≤ ∑ j, wr j * ind ((P j).val + d ≤ m ∧ (ob 1 ((P j).val + d) : Nm m) ∈ G₀))
    (hN₁ : ((univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ G₀).card : ℝ) ≤ N₁)
    (hM : ∀ e₁ ∈ Mp, ∀ e₂ ∈ Mp, e₁ ≠ e₂ → Idx e₁ ≠ Idx e₂ ∧ Disjoint (gO (bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε) (Uo G C fc ∪ Zo m J₀ (49152*2^E)) e₁)
      (gO (bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε) (Uo G C fc ∪ Zo m J₀ (49152*2^E)) e₂))
    (hMG : ∀ e₁ ∈ Mp, ∀ z ∈ gO (bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε) (Uo G C fc ∪ Zo m J₀ (49152*2^E)) e₁, z ∉ G₀)
    (g1 : ∑ z : Nm m, ind (Reg J J₀ Y z) * ind (z ∉ G₀ ∧ ∀ e₁ ∈ Mp, z ∉ gO (bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε) (Uo G C fc ∪ Zo m J₀ (49152*2^E)) e₁) ≤ ε₃ * J)
    (g0 : ∑ z : Nm m, ind (Dl J J₀ Y z) * ind (z ∉ G₀ ∧ ∀ e₁ ∈ Mp, z ∉ gO (bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε) (Uo G C fc ∪ Zo m J₀ (49152*2^E)) e₁) ≤ N₂)
    (g2 : ∀ x, cen x ∉ Uo G C fc → cen x ≠ ((2 : Fin 3), (0 : Fin (m+1))) →
      ∑ z, tw P wc x z * ind (Reg J J₀ Y z) * ind (z ∉ G₀ ∧ ∀ e₁ ∈ Mp, z ∉ gO (bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε) (Uo G C fc ∪ Zo m J₀ (49152*2^E)) e₁) ≤ ε₃ * J)
    (g3 : ∀ x, cen x ∉ Uo G C fc → cen x ≠ ((2 : Fin 3), (0 : Fin (m+1))) →
      ∑ z, tw P wr x z * ind (Reg J J₀ Y z) * ind (z ∉ G₀ ∧ ∀ e₁ ∈ Mp, z ∉ gO (bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε) (Uo G C fc ∪ Zo m J₀ (49152*2^E)) e₁) ≤ Θ)
    -- the rows statement
    {σ : {l // l ∈ lvs G kd 1} → Fin T} (hσ : ∀ c, vt (σ c) = lp G c.1) {ρ' ν : ℝ}
    (hrow : ∀ (C' : Type) [Fintype C'] (ι : C' → {l // l ∈ lvs G kd 1}) (Uc : {l // l ∈ lvs G kd 1} → Prop) (X : Finset (Nm m)), MEd (fun c => P (σ c)) ι J ρ' ν G₀ X Uc →
      (ME X : Finset (LargeTrees.Rows.Md C' m)).val ∈ (med fun c' => P (σ (ι c'))).T)
    -- parity
    (hpar : (∃ y, y ∉ C ∧ Even (G.degree y) ∧ ∀ β i, i < L → y ≠ bv β i) ∨ ((∀ y, Even (G.degree y) → y ∈ C) ∧ (∑ y ∈ univ.filter (fun y => Even (G.degree y)), (fc y).val) % 2 = 0))
    -- numbers
    {cr Bw ρ₁ : ℝ} (hε₃ : 0 ≤ ε₃) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hcr : 0 < cr) (hΘ : 0 ≤ Θ) (hBw : 0 < Bw) (hρ₁ : 0 ≤ ρ₁)
    (k1 : ((Uo G C fc).card : ℝ) ≤ ε₃ * J) (k2 : 2 * (J₀ : ℝ) ≤ ε₃ * J) (k3 : 2 * (Rl + 2*a) ≤ ε₃ * J) (k4 : 4 * (a + b*(3*J₀ : ℕ)) ≤ ε₃ * J)
    (k5 : Bw * log (2 * ((5*(m+1) : ℕ) : ℝ)) + 2 * (M * Θ / cr) ≤ ε₃ * J) (k6 : 4 * (J : ℝ) ≤ ε₃ * m) (k7 : 4 * (a + b*(3*J : ℕ)) ≤ ε₃ * m)
    (r1 : 3 * cr ≤ q * (lvs G kd 2).card - b₁ - Rl') (r2 : N₂ ≤ cr) (r3 : 2*(a+b) ≤ Bw) (r4 : 2*(a'+b') ≤ Bw) (r5 : Bw * log (2 * ((5*(m+1) : ℕ) : ℝ)) + 2 * (M' * Θ / cr) ≤ cr)
    (r0 : 0 < (lvs G kd 2).card)
    (n1 : 56*ε₃ + 19*ρ₁ + 3/m ≤ c₀/2) (n2 : 40*ε₃ + 128*ρ₁/c₀ ≤ ρ') (n3 : 8 * Bw * log ((4*(m+1) : ℕ) : ℝ) ≤ 8*ε₃ * m) (n4 : ((lvs G kd 1).card : ℝ) ≤ m)
    (n5 : νm ≤ ν * m) (n6 : N₁ + 8*ε₃ * m + νm ≤ (lvs G kd 1).card + ρ₁ * m) (hm : 1 ≤ m) : ∃ f', Valid G univ f' ∧ Set.EqOn f' fc ↑C := by
  set S := bulk (loF G kd) (eF G kd fc) m J J₀ L w H q τ c D ε with hSd
  set Us := Uo G C fc with hUs
  set Xs := Us ∪ Zo m J₀ (49152*2^E) with hXs
  set Dm := Miss J J₀ Us (gO S Xs) Mp with hDm
  have hεJ : 0 ≤ ε₃ * J := by positivity
  -- reserve leaves
  have ex2 (l : {l // l ∈ lvs G kd 2}) : ∃ j, vt j = lp G l.1 := (hp.vts _).1 ⟨(hk.leaf _ (mem_lvs.1 l.2).1).2, fun h => (hp.kX _ h).2 (mem_lvs.1 l.2).2⟩
  choose sr hsr using ex2
  have hwr (j) : wr j = ((univ.filter fun l => sr l = j).card : ℝ) := by rw [hp.w2]; exact site_w hp.vti hsr j
  have hwc (j) : wc j = ((univ.filter fun l => σ l = j).card : ℝ) := by rw [hp.w1]; exact site_w hp.vti hσ j
  haveI : Nonempty {l // l ∈ lvs G kd 2} := by obtain ⟨l, hl⟩ := card_pos.1 r0; exact ⟨⟨l, hl⟩⟩
  have hP2 (l) : P (sr l) = fc (lp G l.1) ∧ 4 * (P (sr l)).val ≤ J₀ := by
    have h1 := hp.res (sr l) (by rw [hsr]; exact (mem_lvs.1 l.2).2)
    rw [hsr] at h1
    exact ⟨h1.1, by rw [h1.1]; exact h1.2⟩
  -- missing lengths
  have hDmem {d} (hd : d ∈ Dm) := mem_Miss.1 hd
  have hDr {d} (hd : d ∈ Dm) : Reg J J₀ Y (ob 2 d : Nm m) ∧ ((ob 2 d : Nm m) ∉ G₀ ∧ ∀ e₁ ∈ Mp, (ob 2 d : Nm m) ∉ gO S Xs e₁) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hDmem hd
    refine ⟨⟨show (2 : Fin 3) ≠ 0 by decide, ?_, ?_⟩, fun h => hN _ h (.inr ⟨rfl, by rw [ob_val h1]; exact h2⟩), h5⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h (show ¬ (2 : Fin 3) = 1 by decide)
      · rw [ob_val h1] at h; omega
    · unfold Nr; rw [ob_val h1]; omega
  have hDi' (z : Nm m) : ind (z ∈ Dm.image fun d => (ob 2 d : Nm m)) ≤ ind (Dl J J₀ Y z) * ind (z ∉ G₀ ∧ ∀ e₁ ∈ Mp, z ∉ gO S Xs e₁) := by
    by_cases hz : z ∈ Dm.image fun d => (ob 2 d : Nm m)
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hz
      rw [ind_pos (show Dl J J₀ Y (ob 2 d : Nm m) from ⟨(hDr hd).1, rfl, by rw [ob_val (hDmem hd).1]; exact (hDmem hd).2.1⟩), ind_pos (hDr hd).2, mul_one]; exact ind_le_one _
    · rw [ind_neg hz]; exact mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have hDi (z : Nm m) : ind (z ∈ Dm.image fun d => (ob 2 d : Nm m)) ≤ ind (Reg J J₀ Y z) * ind (z ∉ G₀ ∧ ∀ e₁ ∈ Mp, z ∉ gO S Xs e₁) :=
    (hDi' z).trans (mul_le_mul_of_nonneg_right (ind_mono fun h => h.1) (ind_nonneg _))
  have hDc2 : (Dm.card : ℝ) ≤ ε₃ * J ∧ (Dm.card : ℝ) ≤ N₂ := by
    have h1 : (Dm.image fun d => (ob 2 d : Nm m)).card = Dm.card := card_image_of_injOn fun d hd d' hd' h =>
      ((ob_eq (hDmem (mem_coe.1 hd)).1 (hDmem (mem_coe.1 hd')).1).1 h).2
    rw [← h1, card_ind]
    exact ⟨(sum_le_sum fun z _ => hDi z).trans g1, (sum_le_sum fun z _ => hDi' z).trans g0⟩
  have hDc := hDc2.1
  obtain ⟨φ, f1, f2, f3, f4⟩ := med_repair (Rv:={l // l ∈ lvs G kd 2}) (sr:=sr) (Us:=Us) (G₀:=G₀) (J₁:=49152*2^E) (J:=J) (J₀:=J₀) (D:=Dm) (B:=Bw) (c:=cr) (Θ:=Θ) hwr hp.s1 hp.s2 hp.own
    (fun l => (hP2 l).2) (fun d hd => ⟨by have := (hDmem hd).2.1; omega, (hDmem hd).2.1, (hDmem hd).2.2.1⟩) (by omega) (by rw [hE]; omega) dr
    (fun y hy => (sum_le_sum fun z _ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hDi z) (tw_nonneg hp.s2.w0 z)).trans
      (g3 (0, y) (by rw [cen0]; exact hy) (by rw [cen0]; exact fun h => absurd (congrArg Prod.fst h) (show ¬ (1 : Fin 3) = 2 by decide))))
    hcr hΘ (by rw [Fintype.card_coe]; exact r1) (hDc2.2.trans r2) r3 r4 hBw r5
  -- assembly
  obtain ⟨Yf, f, a1, a2, a3, a4, a5, a6⟩ := med_assemble hE hJ0 (by omega) hp.val hst (geo_of hk hb fc (S:=S) rfl rfl) hB.ok
    (fun l y h => by obtain ⟨h1, _, h2⟩ := mem_slv.1 h; rw [← h2] at h1; rcases l.leaf.2 with h3 | h3 <;> omega) hM hMG hN (Rv:={l // l ∈ lvs G kd 2}) (rl:=fun r => r.1) (rp:=fun r => lp G r.1)
    Subtype.val_injective (fun r => (hk.leaf _ (mem_lvs.1 r.2).1).1) (fun r => (hk.leaf _ (mem_lvs.1 r.2).1).2) (fun r => (lp_spec (mem_lvs.1 r.2).1).1) (fun r => (lp_spec (mem_lvs.1 r.2).1).2)
    (fun r y h => by obtain ⟨h1, _, h2⟩ := mem_slv.1 h; have h3 := (mem_lvs.1 r.2).2; rw [h2] at h3; omega)
    (fun r l h => by
      have h1 := (mem_lvs.1 r.2).2
      dsimp only at h
      rw [h] at h1
      rcases l.leaf.2 with h2 | h2 <;> omega)
    (φ:=φ) f1 (fun d hd => by rw [← (hP2 _).1]; exact f2 d hd) (by
      intro d hd d' hd' h
      dsimp only at h
      rw [← (hP2 _).1, ← (hP2 _).1] at h
      exact f3 hd hd' h)
  -- completion leaves
  obtain ⟨Uc, hUc⟩ : ∃ Uc : {l // l ∈ lvs G kd 1} → Prop, ∀ l, Uc l ↔ P (σ l) ≠ fc (lp G l.1) := ⟨_, fun _ => Iff.rfl⟩
  let Λ := univ.filter fun l => ∃ h : l ∈ lvs G kd 1, ¬ Uc ⟨l, h⟩
  have hΛ {l} (h : l ∈ Λ) : G.degree l = 1 ∧ kd (lp G l) = 1 := by obtain ⟨h1, _⟩ := (mem_filter.1 h).2; exact mem_lvs.1 h1
  let ι : {l // l ∈ Λ} → {l // l ∈ lvs G kd 1} := fun l => ⟨l.1, (mem_filter.1 l.2).2.choose⟩
  have hι (l) : P (σ (ι l)) = fc (lp G l.1) := Classical.byContradiction fun h => (mem_filter.1 l.2).2.choose_spec ((hUc _).2 h)
  have hYfΛ {y} (hy : y ∈ Yf) : y ∉ Λ := fun h => by
    obtain ⟨h1, h3⟩ := hΛ h
    rcases a5 y hy with h4 | ⟨z, _, h4⟩ | ⟨l, rfl⟩ | ⟨β, i, hi, rfl⟩ | ⟨r, rfl⟩
    · exact (hk.leaf _ h1).1 h4
    · obtain ⟨h5, _, h6⟩ := mem_slv.1 h4
      rw [h6] at h3; omega
    · rcases l.leaf.2 with h5 | h5 <;> omega
    · rw [hb.deg β i hi] at h1; omega
    · have := (mem_lvs.1 r.2).2; omega
  have hung : Hung G Λ (lp G) := ⟨fun l hl => (lp_spec (hΛ hl).1).1, fun l hl => (lp_spec (hΛ hl).1).2, fun l hl h => (hk.leaf _ (hΛ h).1).1 (hk.leaf _ (hΛ hl).1).2⟩
  have ev {y} (hy : Even (G.degree y)) : y ∉ Λ := fun h => by rw [(hΛ h).1] at hy; exact absurd hy (by decide)
  have cU {z} (hz : z ∈ rest G Yfᶜ f) : z ∉ Us ∧ z ≠ ((2 : Fin 3), (0 : Fin (m+1))) := by
    obtain ⟨i, y⟩ := z
    constructor
    · intro h
      rcases (mem_filter.1 h).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2 <;> subst h1
      · obtain ⟨p, hp1, hp2⟩ := mem_image.1 h2
        have h3 := rest_lb.1 hz
        rw [compl_compl] at h3
        exact h3 (mem_image.2 ⟨p, a2 hp1, by rw [a3 (mem_coe.2 hp1)]; exact hp2⟩)
      · obtain ⟨p, hp1, hp2⟩ := mem_image.1 h2
        have h3 := (rest_ln.1 hz).2
        rw [compl_compl] at h3
        exact h3 (mem_image.2 ⟨p, internal_mono G a2 hp1, by rw [← hp2]; exact same_length G a3 (mem_coe.2 hp1)⟩)
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have := (rest_ln.1 hz).1
      exact absurd this (by show ¬ 1 ≤ (0 : Fin (m+1)).val; simp)
  -- the disagreement set
  let Rp := Dm.image fun d => (ob 1 ((fc (lp G (φ d).1)).val + d) : Nm m)
  have hRpv {d} (hd : d ∈ Dm) : (fc (lp G (φ d).1)).val + d ≤ m := by rw [← (hP2 _).1]; exact (f2 d hd).1
  have disc : Disc (fun c => P (σ c)) J (8*ε₃) (rest G Yfᶜ f) (Vd (rest G Yfᶜ f) G₀) := by
    have hs1 := hp.s1
    refine (disc_all (Us₀:=Us) (Rp:=Rp) (ε:=ε₃) (ε':=ε₃) (O:=gO S Xs) (M:=Mp) (J₀:=J₀) (Y:=Y) hwc hJm hJ0 hε₃ hε₃ (fun z hz => ?_) k1 (ends_card.trans k2) ?_ g1 ((deep_card hYJ).trans k6)
      (fun x hx => ?_) (fun x _ => (hs1.ends x).trans k4) (fun x hx => ?_) (fun x hx => g2 x (cU hx).1 (cU hx).2) fun x _ => (hs1.deeps x hYJ).trans k7).mono subset_rfl subset_rfl (by linarith only [])
    · rcases a6 z hz with h | h | ⟨h1, d, hd, h2⟩ | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (mem_image.2 ⟨d, hd, Prod.ext h1.symm (Fin.ext (by rw [ob_val (hRpv hd)]; exact h2.symm))⟩)))
      · exact .inr (.inr (.inr h))
    · exact (Nat.cast_le.2 card_image_le).trans hDc
    · have h1 := (hs1.clr (J₁:=0) (J₀:=0) (x:=x) le_rfl hp.r1 (hp.hx x (cU hx).1 (cU hx).2)).self
      rw [Zo_zero, union_empty] at h1
      refine h1.trans (le_trans (le_of_eq ?_) k3)
      push_cast; ring
    · have h1 : ∑ z, tw P wc x z * ind (z ∈ Rp) = ∑ z ∈ Rp, tw P wc x z := by
        rw [← sum_subset (subset_univ Rp) fun z _ hz => by rw [ind_neg hz, mul_zero]]
        exact sum_congr rfl fun z hz => by rw [ind_pos hz, mul_one]
      rw [h1, sum_image fun d hd d' hd' h => f3 (mem_coe.2 hd) (mem_coe.2 hd') (by
        dsimp only
        rw [(hP2 _).1, (hP2 _).1]
        exact ((ob_eq (hRpv hd) (hRpv hd')).1 h).2)]
      refine le_trans (le_of_eq (sum_congr rfl fun d _ => by rw [(hP2 _).1])) ((f4 x).trans k5)
  have hUcr : ((univ.filter Uc).card : ℝ) ≤ νm := by
    refine le_trans (le_of_eq ?_) hp.rej
    rw [← cnt_sites hwc fun j => P j ≠ fc (vt j)]
    exact congrArg (fun S : Finset {l // l ∈ lvs G kd 1} => (S.card : ℝ)) (filter_congr fun c _ => by rw [hUc, hσ])
  have kept : Kept ι Uc := ⟨fun l l' h => Subtype.ext (congrArg (fun z : {l // l ∈ lvs G kd 1} => z.1) h), fun l =>
    ⟨fun ⟨l', h⟩ => h ▸ (mem_filter.1 l'.2).2.choose_spec, fun h => ⟨⟨l.1, mem_filter.2 ⟨mem_univ _, l.2, h⟩⟩, rfl⟩⟩⟩
  -- few free vertices
  have free : ((Λᶜ \ Yf).card : ℝ) ≤ ρ₁ * m := by
    have h1 : (Λᶜ \ Yf).card + Yf.card + Λ.card = m + 1 := by
      have h2 := card_sdiff_add_card_eq_card (fun y hy => mem_compl.2 (hYfΛ hy) : Yf ⊆ Λᶜ)
      have h3 := card_add_card_compl Λ
      rw [Fintype.card_fin] at h3; omega
    have h2 : (univ \ Yf.image f).card + Yf.card = m + 1 := by
      have h3 := card_sdiff_add_card_eq_card (subset_univ (Yf.image f))
      rwa [card_image_of_injOn a1.inj, card_univ, Fintype.card_fin] at h3
    have h3 : (univ \ Yf.image f).card ≤ (univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ G₀).card + (Vd (rest G Yfᶜ f) G₀).card := by
      have h4 : (univ \ Yf.image f) ⊆ (univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ G₀) ∪ univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ Vd (rest G Yfᶜ f) G₀ := fun x hx => by
        by_cases h5 : ((1 : Fin 3), x) ∈ G₀
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h5⟩)
        · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, mem_Vd1.2 fun h6 => h5 (h6.1 (rest_lb.2 ?_))⟩)
          rw [compl_compl]; exact (mem_sdiff.1 hx).2
      refine (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      exact card_le_card_of_injOn (fun x => ((1 : Fin 3), x)) (fun x hx => (mem_filter.1 hx).2) fun x _ x' _ h => (Prod.mk.inj h).2
    have h4 : ((Vd (rest G Yfᶜ f) G₀).card : ℝ) ≤ 8*ε₃ * m := by
      have h5 := disc.few m (by omega) le_rfl
      rwa [filter_true_of_mem fun z _ => ?_] at h5
      unfold dp
      have := z.2.isLt
      split <;> omega
    have h5 : Λ.card + (univ.filter Uc).card = (lvs G kd 1).card := by
      have h6 := kept.sum fun _ => (1:ℝ)
      have h7 : Fintype.card {l // l ∈ Λ} + (univ.filter Uc).card = Fintype.card {l // l ∈ lvs G kd 1} := by
        have h8 : (Fintype.card {l // l ∈ Λ} : ℝ) = ((univ.filter fun c => ¬ Uc c).card : ℝ) := by
          rw [card_filter]; push_cast
          refine Eq.trans ?_ h6
          rw [sum_const, nsmul_eq_mul, mul_one, card_univ]
        have h9 : Fintype.card {l // l ∈ Λ} = (univ.filter fun c => ¬ Uc c).card := by exact_mod_cast h8
        have h10 := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset {l // l ∈ lvs G kd 1})) Uc
        rw [card_univ] at h10; omega
      rwa [Fintype.card_coe, Fintype.card_coe] at h7
    have r1' : (((Λᶜ \ Yf).card : ℝ) + Yf.card + Λ.card) = m + 1 := by exact_mod_cast h1
    have r2' : ((univ \ Yf.image f).card : ℝ) + Yf.card = m + 1 := by exact_mod_cast h2
    have r3' : ((univ \ Yf.image f).card : ℝ) ≤ (univ.filter fun x : Fin (m+1) => ((1 : Fin 3), x) ∈ G₀).card + (Vd (rest G Yfᶜ f) G₀).card := by exact_mod_cast h3
    have r5' : (Λ.card : ℝ) + (univ.filter Uc).card = (lvs G kd 1).card := by exact_mod_cast h5
    linarith only [r1', r2', r3', h4, r5', hUcr, hN₁, n6]
  have stage : MStage G Λ (lp G) J G₀ Yf f (fun c => P (σ c)) ι Uc (8*ε₃) ν ρ₁ := {
    hung := hung
    valid := a1
    sub := fun y hy => mem_compl.2 (hYfΛ hy)
    parY := fun l hl => a2 (hk.leaf _ (hΛ hl).1).2
    zero := ⟨u, a2 hst.mu, by rw [a3 (mem_coe.2 hst.mu)]; exact hst.fu⟩
    nz := fun l hl h => by
      have h1 := (hk.leaf _ (hΛ hl).1).2
      rw [a3 (mem_coe.2 h1)] at h
      have h2 : lp G l = u := hp.val.inj (mem_coe.2 h1) (mem_coe.2 hst.mu) (Fin.ext (h.trans hst.fu.symm))
      exact (hp.kX u hu).1 (h2 ▸ (hΛ hl).2)
    kept := kept
    pos := fun l => by rw [hι, a3 (mem_coe.2 (hk.leaf _ (hΛ l.2).1).2)]
    rej := hUcr.trans n5
    ord := orderable_of hk.tree (K:=2) fun y hy => (card_le_card inter_subset_right).trans (by
      rw [card_neighborFinset_eq_degree]; exact hk.low y fun h => (mem_sdiff.1 hy).2 (a2 h))
    free := free
    long := a4
    disc := disc
    parity := by
      rcases hpar with ⟨y, h1, h2, h3⟩ | ⟨h1, h2⟩
      · refine .inl ⟨y, mem_sdiff.2 ⟨mem_compl.2 (ev h2), fun hy => ?_⟩, h2⟩
        rcases a5 y hy with h4 | ⟨z, _, h4⟩ | ⟨l, rfl⟩ | ⟨β, i, hi, rfl⟩ | ⟨r, rfl⟩
        · exact h1 h4
        · rw [(mem_slv.1 h4).2.1] at h2; exact absurd h2 (by decide)
        · rw [l.leaf.1] at h2; exact absurd h2 (by decide)
        · exact h3 β i hi rfl
        · rw [(mem_lvs.1 r.2).1] at h2; exact absurd h2 (by decide)
      · refine .inr ⟨fun y _ hy => a2 (h1 y hy), ?_⟩
        have h3 : Λᶜ.filter (fun y => Even (G.degree y)) = univ.filter fun y => Even (G.degree y) := by
          ext y
          rw [mem_filter, mem_filter, mem_compl]
          exact ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨ev h.2, h.2⟩⟩
        rw [h3, sum_congr rfl fun y hy => by rw [a3 (mem_coe.2 (h1 y (mem_filter.1 hy).2))]]
        exact h2 }
  refine Exists.imp (fun f' h => ⟨h.1, fun y hy => (h.2 (mem_coe.2 (a2 (mem_coe.1 hy)))).trans (a3 hy)⟩) <| stage.label (c:=c₀) (O:=Bw) (ρ':=ρ') hk.tree hL (by positivity) hρ₁ hc₀ hc₁ (by linarith only [n1]) (by linarith only [n2]) hm (by omega) (fun y => ?_) hBw (by rw [Fintype.card_coe]; exact n4) n3 hrow
  rw [cnt_sites hwc fun j => P j = y]
  refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ind_mono fun h => ?_) (hp.s1.w0 j)) ((hp.s1.win (y.val : ℤ) 1).trans ?_)
  · rw [h]; constructor <;> push_cast <;> omega
  · have := add_nonneg hp.s1.a0 hp.s1.b0
    push_cast; linarith only [r3, this]

end LargeTrees.Place
