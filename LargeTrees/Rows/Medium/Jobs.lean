import LargeTrees.Rows.Medium.Allocate
import LargeTrees.Rows.Medium.ThreeSubsets

/-!
# The reserve of a medium pile

From three subsets as in `Trio`: the template is placed on `T 1 ∪ T 2` with `T 1` flexible, and the gadgets run through `T 0`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function Template
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {p l r : ℕ} {ε c₀ c' g₀ g₁ g₂ : ℝ} {lo hi Δ : ℤ}
  {E : Finset (Md C m)} {T : Fin 3 → Finset (Md C m)} {β : Fin 3 → ℝ}

/-- Places of the template. -/
def Pl (E : Finset (Md C m)) (T : Fin 3 → Finset (Md C m)) : Finset (Md C m) := Es E ∩ (T 1 ∪ T 2)
/-- Labels and lengths of the gadgets. -/
def Yg (E : Finset (Md C m)) (T : Fin 3 → Finset (Md C m)) : Finset (Nm m) := nv (Eo E ∩ T 0)
/-- Used copies. -/
def Ug (E : Finset (Md C m)) (T : Fin 3 → Finset (Md C m)) (c : C) : Prop := pc c ∈ Pl E T

theorem Trio.sum12 (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (F : Md C m → ℝ) (hF : ∀ w, 0 ≤ F w) {x y : ℝ} (h1 : ∑ w ∈ T 1, F w ≤ x)
    (h2 : ∑ w ∈ T 2, F w ≤ y) : ∑ w ∈ Pl E T, F w ≤ x + y := by
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right fun w _ _ => hF w).trans ?_
  rw [sum_union (hT.dis 1 2 (by decide))]
  exact add_le_add h1 h2

/-- Weight of the used copies in one group. -/
theorem Trio.used (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (hθ : ∀ c, 0 ≤ θ c) (x : Fin (m+1)) {j : ℕ} (hj : j < 2*l+1) :
    ∑ c, (if Ug E T c then ωs u θ G x j c else 0) ≤ β 1 + β 2 := by
  have h0 (c) : 0 ≤ ωs u θ G x j c := by unfold ωs; split; exact hθ c; exact le_rfl
  refine le_trans (sum_le_sum fun c _ => ?_) ((wc_hit (F:=Fst u x) h0 (Pl E T)).trans
    (hT.sum12 _ (fun w => wc_nonneg h0 w) (hT.stp x j hj 1) (hT.stp x j hj 2)))
  by_cases h : Ug E T c
  · rw [if_pos h, if_pos ⟨pc c, by simp [Fst], h⟩]
  · rw [if_neg h]; split; exact h0 c; exact le_rfl

theorem Trio.step (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (hθ : ∀ c, 0 ≤ θ c) (x : Fin (m+1)) :
    StepTest u θ G (2*l+1) ∅ (Ug E T) (β 1 + β 2) x := fun j hj => by
  refine le_trans (sum_le_sum fun c _ => ?_) (hT.used hθ x hj)
  have h0 : 0 ≤ if Ug E T c then ωs u θ G x j c else 0 := by
    split
    · unfold ωs; split; exact hθ c; exact le_rfl
    · exact le_rfl
  split
  · next h =>
      obtain ⟨h1, h2, h3⟩ := h
      have h4 : Ug E T c := by
        rcases h3 with h3 | h3 | h3
        · exact absurd (not_mem_empty _) h3
        · exact absurd (not_mem_empty _) h3
        · exact h3
      rw [if_pos h4, ωs, if_pos ⟨h1, h2⟩]
  · exact h0

/-- Little weight on copies with a prescribed neighbour. -/
theorem Centres.vt_at (hc : Centres u θ G (2*l+1) p l r ε c₀) (x : Fin (m+1)) {d : Fin (m+1)} (hd : 5 * d.val ≤ 2 * m) :
    ∑ a, (if pl (u a) d = x then vt θ G l u a else 0) ≤ ε ∧ ∑ a, (if mi (u a) d = x then vt θ G l u a else 0) ≤ ε := by
  have key (P : C → Prop) [DecidablePred P] (z : Fin (m+1)) (h : ∀ a, vt θ G l u a ≠ 0 → P a → u a = z) : ∑ a, (if P a then vt θ G l u a else 0) ≤ ε := by
    refine le_trans ?_ (hc.pt (2*l) (by omega) z)
    rw [← sum_subset (subset_univ (G (2*l))) fun a _ ha => by
      rw [show vt θ G l u a = 0 from if_neg fun h2 => ha h2.1, ite_self]]
    refine sum_le_sum fun a _ => ?_
    have h0 : 0 ≤ if u a = z then θ a else 0 := by split; exact hc.nn a; exact le_rfl
    by_cases h1 : P a ∧ vt θ G l u a ≠ 0
    · rw [if_pos h1.1, if_pos (h a h1.2 h1.1)]; exact vt_le hc.nn a
    · have h2 : (if P a then vt θ G l u a else 0) = 0 := by
        by_cases h3 : P a
        · rw [if_pos h3]; exact not_not.1 fun h4 => h1 ⟨h3, h4⟩
        · rw [if_neg h3]
      rw [h2]; exact h0
  constructor
  · refine key _ (mi x d) fun a ha h => ?_
    have h1 := (vt_ne ha).2
    have h2 := congrArg Fin.val h
    simp only [pl] at h2
    exact Fin.ext (by simp only [mi]; omega)
  · refine key _ (pl x d) fun a ha h => ?_
    have h1 := (vt_ne ha).2
    have h2 := congrArg Fin.val h
    have h3 := (u a).2
    simp only [mi] at h2
    exact Fin.ext (by simp only [pl]; omega)

omit [Fintype C] in
theorem mem_Yg1 {y : Fin (m+1)} : ((1 : Fin 3), y) ∈ Yg E T \ ∅ ↔ lb y ∈ Eo E ∩ T 0 := by rw [sdiff_empty]; exact mem_nv1
omit [Fintype C] in
theorem mem_Yg2 {y : Fin (m+1)} : ((2 : Fin 3), y) ∈ Yg E T \ ∅ ↔ ln y ∈ Eo E ∩ T 0 := by rw [sdiff_empty]; exact mem_nv2

/-- One job. -/
theorem Trio.job (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (hc : Centres u θ G (2*l+1) p l r ε c₀) (hm : 1 ≤ m) {ca : ℝ} (hg₀ : 0 ≤ g₀)
    (hca : ca + (β 1 + β 2) + 2*ε ≤ g₀) {c y d₂ : Fin (m+1)} (hcu : ∃ c', u c' = c) (hpar : d₂.val % 2 = (c.val + y.val) % 2) (hsh : 5 * d₂.val ≤ 2 * m) (hyE : lb y ∈ E) (hdE : ln d₂ ∈ E) :
    JobOk u θ G l (nv (Eo E)) (Yg E T) ∅ (Ug E T) (β 1 + β 2) (g₀/2) ca c y d₂ where
  mem := mem_nv1.2 (mem_filter.2 ⟨hyE, fun _ h => absurd h lb_ne_ln⟩)
  par := hpar
  short := hsh
  tst := hT.step hc.nn y
  dlist := by
    have h1 := hT.dl c ⟨d₂.val % 2, Nat.mod_lt _ two_pos⟩ hcu
    have h2 : dOk (Yg E T) ∅ c d₂ = (wd m).filter fun d => ln d ∈ Eo E ∩ T 0 ∧ lb (xo c d) ∈ Eo E ∩ T 0 ∧ d.val % 2 = d₂.val % 2 := by
      unfold dOk
      exact filter_congr fun d _ => and_congr mem_Yg2 (and_congr mem_Yg1 Iff.rfl)
    rw [h2]
    refine le_trans ?_ h1
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left hm1 hg₀
    push_cast; linarith only [this]
  alist := fun d hd => by
    have hd' : 5 * d.val ≤ m := ((mem_filter.1 (mem_filter.1 hd).1).2).2
    have h1 := hT.al d d₂ hd' hsh (Eo_sub E (mem_inter.1 (mem_Yg2.1 (mem_filter.1 hd).2.1)).1) hdE
    have hv := vt_nonneg (G:=G) (l:=l) (u:=u) hc.nn
    have h2 := (hc.vt_at (xo c d) (d:=d) (by omega)).1
    have h3 := (hc.vt_at (xo c d) hsh).2
    have h4 : ∑ a, (if Ug E T a then vt θ G l u a else 0) ≤ β 1 + β 2 := by
      refine le_trans (sum_le_sum fun a _ => ?_) (hT.used hc.nn ⟨m/2, by omega⟩ (j:=2*l) (by omega))
      split
      · by_cases h5 : vt θ G l u a = 0
        · rw [h5]; unfold ωs; split; exact hc.nn a; exact le_rfl
        · have h6 := vt_ne h5
          refine (vt_le hc.nn a).trans (le_of_eq (if_pos ⟨h6.1, ?_⟩).symm)
          unfold ok; dsimp only; omega
      · exact le_rfl
    have h5 : ∑ a, (if lb (pl (u a) d) ∈ Eo E ∩ T 0 ∧ lb (mi (u a) d₂) ∈ Eo E ∩ T 0 then vt θ G l u a else 0) ≤
        ∑ a, (if aOk u (Yg E T) ∅ (Ug E T) c d₂ d a then vt θ G l u a else 0) + (∑ a, (if Ug E T a then vt θ G l u a else 0) +
          (∑ a, (if pl (u a) d = xo c d then vt θ G l u a else 0) + ∑ a, (if mi (u a) d₂ = xo c d then vt θ G l u a else 0))) := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      have e0 (P : Prop) [Decidable P] : 0 ≤ if P then vt θ G l u a else 0 := by split; exact hv a; exact le_rfl
      have f1 := e0 (aOk u (Yg E T) ∅ (Ug E T) c d₂ d a)
      have f2 := e0 (Ug E T a)
      have f3 := e0 (pl (u a) d = xo c d)
      have f4 := e0 (mi (u a) d₂ = xo c d)
      by_cases g1 : lb (pl (u a) d) ∈ Eo E ∩ T 0 ∧ lb (mi (u a) d₂) ∈ Eo E ∩ T 0
      · rw [if_pos g1]
        by_cases g2 : Ug E T a
        · rw [if_pos g2]; linarith only [f1, f3, f4]
        by_cases g3 : pl (u a) d = xo c d
        · rw [if_pos g3]; linarith only [f1, f2, f4]
        by_cases g4 : mi (u a) d₂ = xo c d
        · rw [if_pos g4]; linarith only [f1, f2, f3]
        rw [if_pos (show aOk u (Yg E T) ∅ (Ug E T) c d₂ d a from ⟨g2, mem_Yg1.2 g1.1, mem_Yg1.2 g1.2, fun h => g3 h.symm, fun h => g4 h.symm⟩)]
        linarith only [f2, f3, f4]
      · rw [if_neg g1]; linarith only [f1, f2, f3, f4]
    linarith only [h1, h2, h3, h4, h5, hca]

/-- The environment of the gadgets. -/
theorem Trio.env (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (hc : Centres u θ G (2*l+1) p l r ε c₀) (hS : Size m l r lo hi Δ) (hp : 2*p ≤ l)
    (hβ : ∀ p, 0 ≤ β p) {c₂ : ℝ} (hc2 : 0 < c₂) (hc12 : c₂ + l * (6*(β 1 + β 2)) ≤ c') :
    Env u θ G p l r ε c₀ lo hi Δ (nv (Eo E)) (Yg E T) ∅ (Ug E T) c' c₂ (β 1 + β 2) where
  cen := hc
  siz := hS
  lp := hp
  t0 := add_nonneg (hβ 1) (hβ 2)
  sub := nv_mono inter_subset_left
  k₀ := hT.k₀
  k₁ := hT.k₁
  tst := fun x _ => hT.step hc.nn x
  c2 := hc2
  c12 := hc12

omit [Fintype C] in
/-- Objects with a given class. -/
theorem of_cls0 {s : Md C m} {θ : Bool × Bool} (h : (med u).cls s = entry θ 0) : ∃ c, s = pc c ∧ decide ((u c).val % 2 = 1) = θ.1 := by
  have h1 : (med u).part s = 0 := congrArg Prod.fst h
  rcases s with c | y | d
  · exact ⟨c, rfl, congrArg Prod.snd h⟩
  · exact absurd h1 (show (1 : Fin 3) ≠ 0 by decide)
  · exact absurd h1 (show (2 : Fin 3) ≠ 0 by decide)
omit [Fintype C] in
theorem of_cls1 {s : Md C m} {θ : Bool × Bool} (h : (med u).cls s = entry θ 1) : ∃ y : Fin (m+1), s = lb y ∧ decide (y.val % 2 = 1) = θ.2 := by
  have h1 : (med u).part s = 1 := congrArg Prod.fst h
  rcases s with c | y | d
  · exact absurd h1 (show (0 : Fin 3) ≠ 1 by decide)
  · exact ⟨y, rfl, congrArg Prod.snd h⟩
  · exact absurd h1 (show (2 : Fin 3) ≠ 1 by decide)
omit [Fintype C] in
theorem of_cls2 {s : Md C m} {θ : Bool × Bool} (h : (med u).cls s = entry θ 2) : ∃ d : Fin (m+1), s = ln d ∧ decide (d.val % 2 = 1) = xor θ.1 θ.2 := by
  have h1 : (med u).part s = 2 := congrArg Prod.fst h
  rcases s with c | y | d
  · exact absurd h1 (show (0 : Fin 3) ≠ 2 by decide)
  · exact absurd h1 (show (1 : Fin 3) ≠ 2 by decide)
  · exact ⟨d, rfl, congrArg Prod.snd h⟩

theorem par_of {a y d : ℕ} {θ : Bool × Bool} (h0 : decide (a % 2 = 1) = θ.1) (h1 : decide (y % 2 = 1) = θ.2) (h2 : decide (d % 2 = 1) = xor θ.1 θ.2) :
    d % 2 = (a + y) % 2 := by
  rw [← h0, ← h1] at h2
  by_cases ha : a % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [ha, hy] at h2 <;> omega

section place
variable {n b h : ℕ} {Sl : Finset (Slot n (2*b+b))} {Ω : Finset (Ob n (2*b+b))} {t : Slot n (2*b+b) → Finset (Ob n (2*b+b))}
  {f : Cls → Ix n (2*b+b) → Md C m}

omit [Fintype C] in
theorem Pl_sub1 : Pl E T ⊆ T 1 ∪ T 2 := inter_subset_right
omit [Fintype C] in
theorem Pl_subE : Pl E T ⊆ E := inter_subset_left.trans ((Es_sub E).trans (Eo_sub E))

theorem Trio.pl_gav (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) {w : Md C m} (hw : w ∈ Pl E T) : w ∉ gav (Yg E T) ∅ (Ug E T) := fun h => by
  have h0 : w ∉ T 0 := fun h0 => by
    rcases mem_union.1 (Pl_sub1 hw) with h1 | h1
    · exact disjoint_left.1 (hT.dis 0 1 (by decide)) h0 h1
    · exact disjoint_left.1 (hT.dis 0 2 (by decide)) h0 h1
  rcases w with c | y | d
  · exact gav_pc.1 h hw
  · exact h0 (mem_inter.1 (mem_Yg1.1 (gav_lb.1 h))).2
  · exact h0 (mem_inter.1 (mem_Yg2.1 (gav_ln.1 h))).2

/-- Charges of the jobs. -/
theorem Trio.charges (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (hc : Centres u θ G (2*l+1) p l r ε c₀) (hβ : ∀ p, 0 ≤ β p)
    (ha : Asg (med u) Sl Ω (Pl E T) (Es E ∩ T 1) f)
    (hts : ∀ s ∈ Sl, t s ⊆ Ω) (h3 : ∀ s, (t s).card ≤ 3) (h4 : ∀ v, (Sl.filter fun s => v ∈ t s).card ≤ 3) {tl td : Jb Sl t → Fin (m+1)}
    (hl : ∀ T, plc f T 1 = lb (tl T)) (hd : ∀ T, plc f T 2 = ln (td T)) (hsh : ∀ T, 5 * (td T).val ≤ 2 * m) :
    Charges u θ G l (6 * (β 1 + β 2)) tl td := by
  have hv := vt_nonneg (G:=G) (l:=l) (u:=u) hc.nn
  have hω₀ (c) : 0 ≤ ω₀ θ G c := by unfold ω₀; split; exact hc.nn c; exact le_rfl
  have hB : 0 ≤ 6 * (β 1 + β 2) := by have := hβ 1; have := hβ 2; positivity
  have key (q : Fin 3) (F : Md C m → ℝ) (hF : ∀ w, 0 ≤ F w) (e1 : ∑ w ∈ T 1, F w ≤ β 1) (e2 : ∑ w ∈ T 2, F w ≤ β 2) :
      ∑ x : Jb Sl t, F (plc f x q) ≤ 6 * (β 1 + β 2) :=
    (ha.sum_le hts h3 h4 q hF).trans (mul_le_mul_of_nonneg_left (hT.sum12 F hF e1 e2) (by norm_num))
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · refine le_trans (sum_le_sum fun x _ => ?_) (key 1 (wc (ω₀ θ G) (Flab u v)) (fun w => wc_nonneg hω₀ w) (hT.lab v 1) (hT.lab v 2))
    rw [hl x]
    refine sum_le_sum fun c _ => ?_
    by_cases h5 : (tl x).val + v.val = 2 * (u c).val
    · rw [if_pos h5, if_pos (show lb (tl x) ∈ Flab u v c from mem_filter.2 ⟨mem_univ _, tl x, rfl, h5⟩)]; exact le_rfl
    · rw [if_neg h5]; split; exact hω₀ c; exact le_rfl
  · refine le_trans (sum_le_sum fun x _ => ?_) ((key 1 (wc (ω₀ θ G) (Flen u v)) (fun w => wc_nonneg hω₀ w) (hT.len v 1) (hT.len v 2)).trans
      (by linarith only [hB]))
    rw [hl x]
    refine sum_le_sum fun c _ => ?_
    by_cases h5 : dst (tl x) (u c) = v
    · rw [if_pos h5, mul_one, if_pos (show lb (tl x) ∈ Flen u v c from mem_filter.2 ⟨mem_univ _, tl x, rfl, h5⟩)]
      split; exact le_rfl; exact hω₀ c
    · rw [if_neg h5, mul_zero, ite_self]; split; exact hω₀ c; exact le_rfl
  · refine le_trans (sum_le_sum fun x _ => ?_) (key 2 (wc (vt θ G l u) (Ffar u v)) (fun w => wc_nonneg hv w) (hT.far v 1) (hT.far v 2))
    rw [hd x]
    refine sum_le_sum fun c _ => ?_
    unfold Rows.dl
    by_cases h5 : v = mi (u c) (td x)
    · rw [if_pos h5, mul_one, if_pos (show ln (td x) ∈ Ffar u v c from mem_filter.2 ⟨mem_univ _, td x, rfl, hsh x, h5.symm⟩)]
    · rw [if_neg h5, mul_zero]; split; exact hv c; exact le_rfl

end place

end LargeTrees.Rows
