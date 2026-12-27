import LargeTrees.Place.CorePasses
import LargeTrees.Place.Medium.LeafKinds
import LargeTrees.Place.StartLeaves

/-!
# Placing the core by kinds

`med_place`: completion sites go to random labels, reserve and bulk sites to windows near the ends, the other sites to middle labels of a prescribed parity.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function Real RandomTree RandomTree.Prune RandomTree.Colour LargeTrees.Rows
open scoped Classical

variable {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {kd : Fin (m+1) → ℕ} {f₀ : Fin (m+1) → Fin (m+1)} {vt : Fin T → Fin (m+1)} {Bs : ℕ → Finset (Fin (m+1))}

/-- Labels allowed next to the start. -/
def Fine (E : ℕ) (x : Fin (m+1)) : Prop := (x.val < 65536 * 2^E → ¬ Sl x.val) ∧ (m - x.val < 49152 * 2^E → ¬ Sr (m - x.val))

/-- Window of a site of kind `k`. -/
def Wk (m i E k θ : ℕ) : Finset (Fin (m+1)) := univ.filter fun x =>
  (k = 3 ∧ 1280*2^i ≤ x.val ∧ x.val < 1408*2^i) ∨ (k = 4 ∧ 1536*2^i ≤ m - x.val ∧ m - x.val < 1664*2^i) ∨ (k = 2 ∧ 1280*2^E ≤ x.val ∧ x.val < 1408*2^E) ∨
    (k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ x.val % 2 = θ ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m)

theorem low_fine {i z : ℕ} (h1 : 1280*2^i ≤ z) (h2 : z < 1408*2^i) : ¬ Sl z := by
  rintro ⟨j, ⟨_, h3, h4⟩ | ⟨h3, h4⟩⟩
  · exact dy_apart (a:=1280) (b:=1408) (c:=1408) (d:=2048) (k:=0) (by norm_num) (by norm_num) h1 h2 h3 h4
  · exact dy_apart (a:=1280) (b:=1408) (c:=96512) (d:=129408) (k:=6) (by norm_num) (by norm_num) h1 h2 h3 h4

theorem high_fine {i z : ℕ} (h1 : 1536*2^i ≤ z) (h2 : z < 1664*2^i) : ¬ Sr z := by
  rintro (h3 | ⟨j, ⟨_, h3, h4⟩ | ⟨h3, h4⟩⟩)
  · have := Nat.one_le_two_pow (n:=i); omega
  · exact dy_apart (a:=1024) (b:=1536) (c:=1536) (d:=1664) (k:=0) (by norm_num) (by norm_num) h3 h4 h1 h2
  · exact dy_apart (a:=1536) (b:=1664) (c:=64256) (d:=97152) (k:=5) (by norm_num) (by norm_num) h1 h2 h3 h4

theorem Wk_fine {i E k θ : ℕ} (hi : i ≤ E) (hm : 4 * (65536 * 2^E) ≤ m) {x : Fin (m+1)} (hx : x ∈ Wk m i E k θ) : Fine E x := by
  have h0 : 2^i ≤ 2^E := Nat.pow_le_pow_right (by norm_num) hi
  have hx1 := x.2
  rcases (mem_filter.1 hx).2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩
  · exact ⟨fun _ => low_fine h1 h2, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun _ => high_fine h1 h2⟩
  · exact ⟨fun _ => low_fine h1 h2, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩

theorem Wk_card {i E k θ : ℕ} (hi : i ≤ E) (hm : 4 * (65536 * 2^E) ≤ m) (hθ : θ < 2) : 128 * 2^(if k = 2 then E else i) ≤ (Wk m i E k θ).card := by
  have h0 : 2^i ≤ 2^E := Nat.pow_le_pow_right (by norm_num) hi
  have h1 := Nat.one_le_two_pow (n:=i)
  have lab {y : ℕ} (hy : y ≤ m) : (Fin.ofNat' (m+1) y).val = y := Nat.mod_eq_of_lt (by omega)
  have low (e : ℕ) (he : 2^e ≤ 2^E) (hS : ∀ x : Fin (m+1), 1280*2^e ≤ x.val → x.val < 1408*2^e → x ∈ Wk m i E k θ) : 128 * 2^e ≤ (Wk m i E k θ).card := by
    refine le_trans (le_of_eq ?_) (card_le_card_of_injOn (s:=Ico (1280*2^e) (1408*2^e)) (fun y => Fin.ofNat' (m+1) y) (fun y hy => ?_) fun y hy y' hy' h => ?_)
    · rw [Nat.card_Ico]; omega
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := lab (y:=y) (by omega)
      exact hS _ (by rw [h3]; exact h2.1) (by rw [h3]; exact h2.2)
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := mem_Ico.1 (mem_coe.1 hy')
      have h4 := congrArg Fin.val h
      dsimp only at h4
      rwa [lab (by omega), lab (by omega)] at h4
  by_cases k2 : k = 2
  · rw [if_pos k2]
    exact low E le_rfl fun x h2 h3 => mem_filter.2 ⟨mem_univ _, .inr (.inr (.inl ⟨k2, h2, h3⟩))⟩
  rw [if_neg k2]
  by_cases k3 : k = 3
  · exact low i h0 fun x h2 h3 => mem_filter.2 ⟨mem_univ _, .inl ⟨k3, h2, h3⟩⟩
  by_cases k4 : k = 4
  · refine le_trans (le_of_eq ?_) (card_le_card_of_injOn (s:=Ico (1536*2^i) (1664*2^i)) (fun y => Fin.ofNat' (m+1) (m-y)) (fun y hy => ?_) fun y hy y' hy' h => ?_)
    · rw [Nat.card_Ico]; omega
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := lab (y:=m-y) (by omega)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, .inr (.inl ⟨k4, by rw [h3]; omega, by rw [h3]; omega⟩)⟩)
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := mem_Ico.1 (mem_coe.1 hy')
      have h4 := congrArg Fin.val h
      dsimp only at h4
      rw [lab (by omega), lab (by omega)] at h4; omega
  · have h2 := half_card (m:=m) hθ
    have h3 : (univ.filter fun x : Fin (m+1) => x.val % 2 = θ ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m).card ≤ (Wk m i E k θ).card :=
      card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, .inr (.inr (.inr ⟨k2, k3, k4, (mem_filter.1 hx).2⟩))⟩
    have h4 : m ≤ 4 * (univ.filter fun x : Fin (m+1) => x.val % 2 = θ ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m).card + 8 := by
      have h5 : (m:ℝ) ≤ 4 * ((univ.filter fun x : Fin (m+1) => x.val % 2 = θ ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m).card : ℝ) + 8 := by linarith only [h2]
      exact_mod_cast h5
    omega

/-- Relation bound of `core_place`. -/
def Rel (W M c₁ K L : ℝ) : ℝ := (W + 10 * (W * L + 2 * (M * (1/c₁)))) * L + 8 * (M * (10 * K / c₁))

/-- Number of leaves at sites of kind `k`. -/
def wk (G : SimpleGraph (Fin (m+1))) (kd : Fin (m+1) → ℕ) (vt : Fin T → Fin (m+1)) (k : ℕ) (j : Fin T) : ℝ := if kd (vt j) = k then ((lat G (vt j)).card : ℝ) else 0

theorem med_place (hk : Skel G X₀ C) (h : COrd G X₀ C vt Bs) (hX : X₀.Nonempty) (hf : Valid G X₀ f₀) (hkX : ∀ y ∈ X₀, kd y ≠ 1 ∧ kd y ≠ 2) {i E : ℕ} (hi : i ≤ E) (hm : 4 * (65536 * 2^E) ≤ m) (hC : 5 * C.card ≤ 64 * 2^i)
    {θ : Fin T → (Fin T → Fin (m+1)) → ℕ} (hθ : ∀ j g, θ j g < 2) (hθl : ∀ j g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → θ j g = θ j g') {W M M' : ℝ} (hW0 : 0 < W)
    (hW : ∀ j, kd (vt j) = 1 ∨ kd (vt j) = 2 → ((lat G (vt j)).card : ℝ) ≤ W) (hM : ∑ j, wk G kd vt 1 j ≤ M) (hM' : ∑ j, wk G kd vt 2 j ≤ M')
    {H : (Fin T → Fin (m+1)) → ℝ} (hH : ∀ z, 0 ≤ H z) (hH1 : mean (product fun _ : Fin T => LargeTrees.Rows.unif m) H < 1/2) :
    ∃ g z P : Fin T → Fin (m+1), H z < 1 ∧ (∀ j, kd (vt j) = 1 → P j = z j) ∧ Set.EqOn (clab vt f₀ g) f₀ ↑X₀ ∧
      Placed G X₀ C kd (65536 * 2^E) (clab vt f₀ g) vt P (wk G kd vt 1) (wk G kd vt 2) (fun j => cnew G vt Bs f₀ j g)
        (W * Lc m Bool) (2*M/((m+1 : ℕ) : ℝ)) (Rel W M (64*2^i) C.card (Lc m Bool)) M (W * Lc m Bool) (2*M'/(64*2^E)) (Rel W M' (64*2^i) C.card (Lc m Bool)) M'
        (W * Lc m Bool + 2 * (M * ((2*(65536*2^E) + 5*C.card) / ((m+1 : ℕ) : ℝ)))) ∧
      (∀ j, Fine E (clab vt f₀ g (vt j))) ∧ ∀ j, kd (vt j) ≠ 1 → clab vt f₀ g (vt j) ∈ Wk m i E (kd (vt j)) (θ j g) := by
  have h0 : 2^i ≤ 2^E := Nat.pow_le_pow_right (by norm_num) hi
  have h0r : (2:ℝ)^i ≤ 2^E := by exact_mod_cast h0
  have h1r : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
  have hmr : 4 * (65536 * (2:ℝ)^E) ≤ m := by exact_mod_cast hm
  have hCr : 5 * (C.card : ℝ) ≤ 64 * 2^i := by exact_mod_cast hC
  have hvi := h.inj
  have hcl (g) (j) : clab vt f₀ g (vt j) = g j := clab_at hvi g j
  have hvt : ∀ y, (y ∈ C ∧ y ∉ X₀) ↔ ∃ j, vt j = y := fun y => by
    rw [← h.bT, h.mem _ le_rfl]
    constructor
    · rintro ⟨h1 | ⟨j, _, h1⟩, h2⟩
      · exact absurd h1 h2
      · exact ⟨j, h1⟩
    · rintro ⟨j, rfl⟩
      exact ⟨.inr ⟨j, j.2, rfl⟩, h.out j⟩
  obtain ⟨co, hco⟩ : ∃ co : Fin T → Prop, ∀ j, co j ↔ kd (vt j) = 1 := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ cw : Fin T → ℝ, ∀ j, cw j = 64 * 2^(if kd (vt j) = 2 then E else i) := ⟨_, fun _ => rfl⟩
  have hcw1 (j) : (64:ℝ) * 2^i ≤ cw j := by rw [hcw]; split <;> linarith only [h0r]
  let w : Bool → Fin T → ℝ := fun o => if o = true then wk G kd vt 1 else wk G kd vt 2
  have w0 (k) (j) : 0 ≤ wk G kd vt k j := by unfold wk; split <;> positivity
  have wW (k) (hk : k = 1 ∨ k = 2) (j) : wk G kd vt k j ≤ W := by
    unfold wk; split
    · next h1 => exact hW j (h1 ▸ hk)
    · exact hW0.le
  let Zc : Finset (Fin (m+1)) := univ.filter fun x => Fine E x
  have hZc : (Zcᶜ.card : ℝ) ≤ 2 * (65536 * 2^E) := by
    have h1 : Zcᶜ.card ≤ (range (65536 * 2^E) ∪ Ico (m + 1 - 49152 * 2^E) (m+1)).card := card_le_card_of_injOn (fun x => x.val) (fun x hx => by
      have h2 : ¬ Fine E x := fun h2 => (mem_compl.1 (mem_coe.1 hx)) (mem_filter.2 ⟨mem_univ _, h2⟩)
      dsimp only
      rw [mem_union, mem_range, mem_Ico]
      refine Classical.byContradiction fun h3 => h2 ⟨fun h4 => absurd (.inl h4) h3, fun h4 => absurd (.inr ⟨by have := x.2; omega, x.2⟩) h3⟩) fun x _ y _ h => Fin.ext h
    have h2 : Zcᶜ.card ≤ 2 * (65536 * 2^E) := h1.trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
    exact_mod_cast h2
  obtain ⟨g, z, p1, p2, p3, p4, p5, p6⟩ := core_place (Q:=Bool) (co:=co) (Zc:=Zc) (Win:=fun j g => Wk m i E (kd (vt j)) (θ j g)) (cw:=cw) (w:=w) (W:=fun _ => W) (M:=fun o => if o = true then M else M')
    (wr:=wk G kd vt 1) (Wr:=W) hk.tree h hX hf (c₁:=64*2^i) (by positivity) (by push_cast; linarith only [h0r, hmr, h1r]) hcw1 (fun j g => by
      have h1 := Wk_card (k:=kd (vt j)) hi hm (hθ j g)
      have h2 : (128:ℝ) * 2^(if kd (vt j) = 2 then E else i) ≤ (Wk m i E (kd (vt j)) (θ j g)).card := by exact_mod_cast h1
      have h3 := hcw1 j
      rw [hcw] at h3 ⊢
      linarith only [h2, h3, hCr]) (fun j g g' hg => by dsimp only; rw [hθl j g g' hg])
    (fun o j => by cases o; exacts [w0 2 j, w0 1 j]) (fun o j => by cases o; exacts [wW 2 (.inr rfl) j, wW 1 (.inl rfl) j]) (fun _ => hW0) (fun o => by cases o; exacts [hM', hM])
    (w0 1) (wW 1 (.inl rfl)) hW0 hH hH1
  have hL0 : 0 ≤ Lc m Bool := by
    refine log_nonneg ?_
    have h1 : 0 < Fintype.card (Tt Bool (Wy m) Bes (Icc (-(6*(m:ℤ))) (6*(m:ℤ)))) := Fintype.card_pos_iff.2 ⟨.inl ()⟩
    have h2 : (1:ℝ) ≤ Fintype.card (Tt Bool (Wy m) Bes (Icc (-(6*(m:ℤ))) (6*(m:ℤ)))) := by exact_mod_cast h1
    linarith only [h2]
  have hM0 : 0 ≤ M := (sum_nonneg fun j _ => w0 1 j).trans hM
  have hM0' : 0 ≤ M' := (sum_nonneg fun j _ => w0 2 j).trans hM'
  have hR0 {M : ℝ} (hM : 0 ≤ M) : 0 ≤ Rel W M (64*2^i) C.card (Lc m Bool) := by unfold Rel; positivity
  have h2 (j) : kd (vt j) ≠ 1 → clab vt f₀ g (vt j) ∈ Wk m i E (kd (vt j)) (θ j g) := fun h1 => by
    rw [hcl]; exact (p2 j).resolve_left fun h3 => h1 ((hco j).1 h3.1)
  have h3 (j) : Fine E (clab vt f₀ g (vt j)) := by
    rw [hcl]
    rcases p2 j with h3 | h3
    · exact (mem_filter.1 h3.2).2
    · exact Wk_fine hi hm h3
  refine ⟨g, z, fun j => if co j then z j else g j, p3, fun j hj => if_pos ((hco j).2 hj), fun x hx => clab_off fun j hj => h.out j (hj ▸ mem_coe.1 hx), ?_, h3, h2⟩
  exact {
    val := p1
    vti := hvi
    vts := hvt
    kX := hkX
    w1 := fun _ => rfl
    w2 := fun _ => rfl
    res := fun j hj => by
      have h4 : ¬ co j := fun h4 => by rw [hco, hj] at h4; omega
      refine ⟨by rw [if_neg h4, hcl], ?_⟩
      rcases (mem_filter.1 (h2 j (by omega))).2 with ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨_, _, h5⟩ | ⟨h5, _⟩
      · omega
      · omega
      · omega
      · exact absurd hj h5
    s1 := core_spr h (w0 1) (c₂:=((m+1 : ℕ) : ℝ)) (co:=co) (cw:=cw) (by positivity) (fun j hj => by
        have h4 : kd (vt j) = 1 := Classical.byContradiction fun h4 => hj (if_neg h4)
        rw [if_pos ((hco j).2 h4)]) hM (mul_nonneg hW0.le hL0) (p5 true) (p6 true)
    s2 := core_spr h (w0 2) (c₂:=64*2^E) (co:=co) (cw:=cw) (by positivity) (fun j hj => by
        have h4 : kd (vt j) = 2 := Classical.byContradiction fun h4 => hj (if_neg h4)
        rw [if_neg (fun h5 => by rw [hco, h4] at h5; omega), hcw, if_pos h4]) hM' (mul_nonneg hW0.le hL0) (p5 false) (p6 false)
    r1 := hR0 hM0
    r2 := hR0 hM0'
    hx := fun x h4 h5 => cnew_hx h h4 h5
    own := fun j n hn h4 => by
      rcases mem_union.1 hn with h5 | h5
      · rcases mem_insert.1 h5 with rfl | h5
        · rfl
        · rw [mem_singleton.1 h5]
      · obtain ⟨p, _, h6⟩ := mem_biUnion.1 h5
        rw [lobs, mem_insert, mem_insert, mem_insert, mem_singleton] at h6
        have n2 : ¬ (2 : Fin 4) = 0 := by decide
        have n3 : ¬ (3 : Fin 4) = 0 := by decide
        rcases h6 with rfl | rfl | rfl | rfl
        exacts [absurd h4 n2, absurd h4 n2, absurd h4 n3, absurd h4 n3]
    rej := by
      have h4 (j) : wk G kd vt 1 j * ind ((if co j then z j else g j) ≠ clab vt f₀ g (vt j)) ≤ wk G kd vt 1 j * ind (co j ∧ g j ≠ z j) := by
        refine mul_le_mul_of_nonneg_left (ind_mono fun h5 => ?_) (w0 1 j)
        rw [hcl] at h5
        by_cases h6 : co j
        · rw [if_pos h6] at h5; exact ⟨h6, h5.symm⟩
        · rw [if_neg h6] at h5; exact absurd rfl h5
      refine (sum_le_sum fun j _ => h4 j).trans (p4.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ two_pos.le) _))
      rw [← sum_mul]
      refine mul_le_mul hM (div_le_div_of_nonneg_right (add_le_add_right hZc _) (by positivity)) (by positivity) hM0 }

end LargeTrees.Place
