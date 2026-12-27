import LargeTrees.Rows.JobsAll
import LargeTrees.Rows.Medium.Charges
import LargeTrees.Rows.Sample

/-!
# Tests for the three random subsets: charges
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open scoped Classical

/-- One-object tests succeed. -/
def ChargeOK {V : Type} [Fintype V] {M : ℕ} (φ : V ≃ Fin (M+1)) {ν : Fin 3 → ℝ} (h0 : ∀ p, 0 ≤ ν p) (h1 : ∑ p, ν p ≤ 1) (D R ρ η δ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → V → ℝ), (Fintype.card ι : ℝ) ≤ R → (∀ i v, 0 ≤ f i v) → (∀ i, ∑ v, f i v ≤ D) → (∀ i v, f i v ≤ ρ) →
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i (p : Fin 3), |∑ v ∈ marked φ y p, f i v - ν p * ∑ v, f i v| ≤ η) ≤ δ

/-- Pattern tests succeed. -/
def PatOK {V : Type} [Fintype V] {M : ℕ} (φ : V ≃ Fin (M+1)) {ν : Fin 3 → ℝ} (h0 : ∀ p, 0 ≤ ν p) (h1 : ∑ p, ν p ≤ 1) (D R ρ η δ : ℝ) (K : ℕ) : Prop :=
  ∀ (ι E : Type) [Fintype ι] [Fintype E] (part : ι → Fin 3) (S : ι → E → Finset V) (b : ι → E → ℝ), (Fintype.card ι : ℝ) ≤ R →
    (∀ i e, 0 ≤ b i e) → (∀ i e, (S i e).card ≤ K) → (∀ i, ∑ e, b i e ≤ D) → (∀ i v, ∑ e, (if v ∈ S i e then b i e else 0) ≤ ρ) →
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i,
      |∑ e, (if S i e ⊆ marked φ y (part i) then b i e else 0) - ∑ e, b i e * ν (part i) ^ (S i e).card| ≤ η) ≤ δ

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {M : ℕ} {φ : Md C m ≃ Fin (M+1)} {ν : Fin 3 → ℝ} {h0 : ∀ p, 0 ≤ ν p}
  {h1 : ∑ p, ν p ≤ 1} {D R ρ η δ B : ℝ}

/-- Upper bounds only. -/
theorem ChargeOK.up (h : ChargeOK φ h0 h1 D R ρ η δ) {ι : Type} [Fintype ι] {f : ι → Md C m → ℝ} (hι : (Fintype.card ι : ℝ) ≤ R)
    (hf : ∀ i v, 0 ≤ f i v) {D' : ℝ} (hD : D' ≤ D) (hfD : ∀ i, ∑ v, f i v ≤ D') (hi : ∀ i v, f i v ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i (p : Fin 3), ∑ v ∈ marked φ y p, f i v ≤ ν p * D' + η) ≤ δ :=
  (prob_sub _ fun _ hy i p => by
    have h2 := (abs_le.1 (hy i p)).2
    have h3 := mul_le_mul_of_nonneg_left (hfD i) (h0 p)
    linarith only [h2, h3]).trans (h ι f hι hf (fun i => (hfD i).trans hD) hi)

/-- Charges of the marked sets on rows. -/
theorem test_row (h : ChargeOK φ h0 h1 D R ρ η δ) (hB : 1 ≤ B) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) {O : ℝ} (hO : 1 ≤ O)
    (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) (hR : (Fintype.card (Md C m) : ℝ) ≤ R) (hD : 6 * B ≤ D) (hρ : 2 * O / m ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ (s : Md C m) (p : Fin 3), cg u (marked φ y p) s ≤ (ν p * (6*B) + η) * m) ≤ δ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hf (s v : Md C m) : 0 ≤ (if v = s then 0 else rc u s v / m) := by split; exact le_rfl; exact div_nonneg (rc_nonneg _ _) hm0.le
  have key := h.up (ι:=Md C m) (f:=fun s v => if v = s then 0 else rc u s v / m) hR hf hD (fun s => by
      refine (sum_le_sum (g:=fun v => rc u s v / m) fun v _ => ?_).trans ?_
      · dsimp only; split; exact div_nonneg (rc_nonneg _ _) hm0.le; exact le_rfl
      · rw [← sum_div, div_le_iff₀ hm0]; exact sum_rc hB hm hC s) (fun s v => by
      refine le_trans ?_ hρ
      dsimp only
      split
      · positivity
      · next h2 => exact div_le_div_of_nonneg_right (rc_le hO hocc fun h => h2 h.symm) hm0.le)
  refine (prob_sub _ fun y hy s p => ?_).trans key
  have h2 := hy s p
  have h3 : ∑ v ∈ marked φ y p, (if v = s then 0 else rc u s v / m) = cg u (marked φ y p) s / m := by
    unfold cg
    rw [sum_div, ← filter_ne', sum_filter]
    exact sum_congr rfl fun v _ => by by_cases h : v = s <;> simp [h]
  rw [h3, div_le_iff₀ hm0] at h2
  exact h2

/-- Sizes of the marked sets. -/
theorem test_cnt (h : ChargeOK φ h0 h1 D R ρ η δ) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) (hR : 1 ≤ R) (hD : B + 4 ≤ D) (hρ : 1 / (m:ℝ) ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ p : Fin 3, ((marked φ y p).card : ℝ) ≤ (ν p * (B+4) + η) * m) ≤ δ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have key := h.up (ι:=Unit) (f:=fun _ _ => 1 / (m:ℝ)) (by simpa using hR) (fun _ _ => by positivity) hD (fun _ => by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_le_iff₀ hm0]
      have h3 : Fintype.card (Md C m) = Fintype.card C + ((m+1) + (m+1)) := by simp [Md]
      rw [h3]; push_cast; linarith only [hC, hm1]) (fun _ _ => hρ)
  refine (prob_sub _ fun y hy p => ?_).trans key
  have h2 := hy () p
  rwa [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ hm0] at h2

/-- Every class keeps enough marked objects. -/
theorem test_pool (h : ChargeOK φ h0 h1 D R ρ η δ) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) (hR : 6 ≤ R) (hD : B + 4 ≤ D) (hρ : 1 / (m:ℝ) ≤ ρ)
    {I : Finset (Md C m)} {g : ℝ} (hg : ∀ j, g * m ≤ (((med u).grp I j).card : ℝ)) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ (j : Cls) (p : Fin 3), (ν p * g - η) * m ≤ (((med u).grp (I ∩ marked φ y p) j).card : ℝ)) ≤ δ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs (j : Cls) : ∑ v : Md C m, (if v ∈ (med u).grp I j then 1 / (m:ℝ) else 0) = (((med u).grp I j).card : ℝ) / m := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div]
  have key := h Cls (fun j v => if v ∈ (med u).grp I j then 1 / (m:ℝ) else 0) (by simpa using hR) (fun j v => by dsimp only; split <;> positivity) (fun j => by
      rw [hs, div_le_iff₀ hm0]
      have h3 : Fintype.card (Md C m) = Fintype.card C + ((m+1) + (m+1)) := by simp [Md]
      have h4 : (((med u).grp I j).card : ℝ) ≤ Fintype.card (Md C m) := Nat.cast_le.2 (card_le_univ _)
      rw [h3] at h4; push_cast at h4
      have := mul_le_mul_of_nonneg_right hD hm0.le
      linarith only [hC, hm1, h4, this]) (fun j v => by dsimp only; split; exact hρ; exact (by positivity : (0:ℝ) ≤ 1 / m).trans hρ)
  refine (prob_sub _ fun y hy j p => ?_).trans key
  have h2 := (abs_le.1 (hy j p)).1
  have h4 : ∑ v ∈ marked φ y p, (if v ∈ (med u).grp I j then 1 / (m:ℝ) else 0) = (((med u).grp (I ∩ marked φ y p) j).card : ℝ) / m := by
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one_div]
    congr 3
    ext v; simp only [Obj.grp, mem_inter, mem_filter]; tauto
  rw [hs, h4] at h2
  have h5 : g ≤ (((med u).grp I j).card : ℝ) / m := (le_div_iff₀ hm0).2 (hg j)
  have h6 := mul_le_mul_of_nonneg_left h5 (h0 p)
  rw [← le_div_iff₀ hm0]
  linarith only [h2, h6]

/-- Weighted charges. -/
theorem test_wc (h : ChargeOK φ h0 h1 D R ρ η δ) {ι : Type} [Fintype ι] (hι : (Fintype.card ι : ℝ) ≤ R) {ω : ι → C → ℝ} {F : ι → C → Finset (Md C m)}
    (hω : ∀ i c, 0 ≤ ω i c) (hs : ∀ i, ∑ c, ω i c ≤ 1) (hF : ∀ i c, ω i c ≠ 0 → (F i c).card ≤ 3) (hD : 3 ≤ D) (hρ : ∀ i w, wc (ω i) (F i) w ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i (p : Fin 3), ∑ w ∈ marked φ y p, wc (ω i) (F i) w ≤ ν p * 3 + η) ≤ δ :=
  h.up hι (fun i w => wc_nonneg (hω i) w) hD (fun i => sum_wc (hω i) (hs i) (hF i)) hρ

section fields
variable {θ : C → ℝ} {G : ℕ → Finset C} {L p₀ l₀ r l : ℕ} {ε c₀ : ℝ}

/-- Objects met by the step from `x` through a copy. -/
def Fst (u : C → Fin (m+1)) (x : Fin (m+1)) (c : C) : Finset (Md C m) := {lb (nxt x (u c)), ln (dst x (u c)), pc c}
def Flab (u : C → Fin (m+1)) (v : Fin (m+1)) (c : C) : Finset (Md C m) := univ.filter fun w => ∃ y, w = lb y ∧ y.val + v.val = 2 * (u c).val
def Flen (u : C → Fin (m+1)) (v : Fin (m+1)) (c : C) : Finset (Md C m) := univ.filter fun w => ∃ y, w = lb y ∧ dst y (u c) = v
def Ffar (u : C → Fin (m+1)) (v : Fin (m+1)) (c : C) : Finset (Md C m) := univ.filter fun w => ∃ d, w = ln d ∧ 5 * d.val ≤ 2 * m ∧ mi (u c) d = v
def Fal (u : C → Fin (m+1)) (d d₂ : Fin (m+1)) (c : C) : Finset (Md C m) := {lb (pl (u c) d), lb (mi (u c) d₂), pc c}

/-- Weight of a group, on the copies for which `x` can be reflected. -/
def ωs (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (x : Fin (m+1)) (j : ℕ) (c : C) : ℝ := if c ∈ G j ∧ ok x (u c) then θ c else 0
def ω₀ (θ : C → ℝ) (G : ℕ → Finset C) (c : C) : ℝ := if c ∈ G 0 then θ c else 0

omit [Fintype C] in
theorem lb_ne_ln {y d : Fin (m+1)} : (lb y : Md C m) ≠ ln d := by simp [lb, ln]
omit [Fintype C] in
theorem pc_ne_lb {c : C} {y : Fin (m+1)} : (pc c : Md C m) ≠ lb y := by simp [lb, pc]
omit [Fintype C] in
theorem pc_ne_ln {c : C} {y : Fin (m+1)} : (pc c : Md C m) ≠ ln y := by simp [ln, pc]

theorem mid_card (x y : Fin (m+1)) : ((univ : Finset (Fin (m+1))).filter fun a => x.val + y.val = 2 * a.val).card ≤ 2 := by
  refine (card_le_one.2 fun a ha b hb => ?_).trans one_le_two
  have h1 := (mem_filter.1 ha).2
  have h2 := (mem_filter.1 hb).2
  exact Fin.ext (by omega)

theorem of_dst {x a d : Fin (m+1)} (h : dst x a = d) : a = pl x d ∨ a = mi x d := by
  have h2 := congrArg Fin.val h
  simp only [dst] at h2
  have h3 := a.2
  rcases Nat.le_total x.val a.val with h4 | h4
  · left; exact Fin.ext (by simp only [pl]; omega)
  · right; exact Fin.ext (by simp only [mi]; omega)

theorem Centres.vt_facts (h : Centres u θ G L p₀ l₀ r ε c₀) (hl : 2*l < L) : (∀ a, 0 ≤ vt θ G l u a) ∧ ∑ a, vt θ G l u a ≤ 1 ∧
    ∀ a, vt θ G l u a ≤ if a ∈ G (2*l) then θ a else 0 := by
  refine ⟨vt_nonneg h.nn, sum_vt h.nn (h.one _ hl), fun a => ?_⟩
  unfold vt
  by_cases h2 : a ∈ G (2*l)
  · rw [if_pos h2]; split; exact le_rfl; exact h.nn a
  · rw [if_neg h2, if_neg fun h3 => h2 h3.1]

omit [Fintype C] in
theorem step_card (x : Fin (m+1)) (c : C) : (Fst u x c).card ≤ 3 := card_le_three
theorem lab_card (v : Fin (m+1)) (c : C) : (Flab u v c).card ≤ 3 := by
  refine (card_le_one.2 fun a ha b hb => ?_).trans (by norm_num)
  obtain ⟨y, rfl, h1⟩ := (mem_filter.1 ha).2
  obtain ⟨y', rfl, h2⟩ := (mem_filter.1 hb).2
  exact congrArg lb (Fin.ext (by omega))

theorem len_card (v : Fin (m+1)) (c : C) : (Flen u v c).card ≤ 3 := by
  refine (card_le_card (t:={lb (pl (u c) v), lb (mi (u c) v)}) fun w hw => ?_).trans (card_le_two.trans (by norm_num))
  obtain ⟨y, rfl, h1⟩ := (mem_filter.1 hw).2
  have h2 : dst (u c) y = v := by rw [← h1]; exact Fin.ext (by simp only [dst]; omega)
  rcases of_dst h2 with h3 | h3 <;> simp [← h3]

theorem far_card {c : C} (hc : vt θ G l u c ≠ 0) (v : Fin (m+1)) : (Ffar u v c).card ≤ 3 := by
  refine (card_le_one.2 fun a ha b hb => ?_).trans (by norm_num)
  obtain ⟨y, rfl, h1, h2⟩ := (mem_filter.1 ha).2
  obtain ⟨y', rfl, h3, h4⟩ := (mem_filter.1 hb).2
  have h5 := (vt_ne hc).2
  have h6 := congrArg Fin.val (h2.trans h4.symm)
  simp only [mi] at h6
  exact congrArg ln (Fin.ext (by omega))

theorem Centres.step_point (h : Centres u θ G L p₀ l₀ r ε c₀) {j : ℕ} (hj : j < L) (hε : 0 ≤ ε) (x : Fin (m+1)) (w : Md C m) :
    wc (ωs u θ G x j) (Fst u x) w ≤ 2 * ε := by
  have a1 (c) : 0 ≤ ωs u θ G x j c := by unfold ωs; split; exact h.nn c; exact le_rfl
  have a2 (c) : ωs u θ G x j c ≤ if c ∈ G j then θ c else 0 := by
    unfold ωs
    by_cases h2 : c ∈ G j
    · rw [if_pos h2]; split; exact le_rfl; exact h.nn c
    · rw [if_neg h2, if_neg fun h3 => h2 h3.1]
  rcases w with c₀ | y | d
  · refine wc_point (u:=u) a1 a2 (h.pt j hj) hε (A:={u c₀}) ((card_singleton _).trans_le one_le_two) fun c _ h2 => mem_singleton.2 ?_
    simp only [Fst, mem_insert, mem_singleton] at h2
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 pc_ne_lb
    · exact absurd h2 pc_ne_ln
    · exact congrArg u (pc_inj h2).symm
  · refine wc_point (u:=u) a1 a2 (h.pt j hj) hε (mid_card x y) fun c hc h2 => mem_filter.2 ⟨mem_univ _, ?_⟩
    have hok : ok x (u c) := (Classical.byContradiction fun h3 => hc (if_neg h3) : c ∈ G j ∧ ok x (u c)).2
    simp only [Fst, mem_insert, mem_singleton] at h2
    rcases h2 with h2 | h2 | h2
    · exact nxt_iff.1 ⟨hok, (lb_inj h2).symm⟩
    · exact absurd h2 lb_ne_ln
    · exact absurd h2.symm pc_ne_lb
  · refine wc_point (u:=u) a1 a2 (h.pt j hj) hε (A:={pl x d, mi x d}) card_le_two fun c _ h2 => ?_
    simp only [Fst, mem_insert, mem_singleton] at h2 ⊢
    rcases h2 with h2 | h2 | h2
    · exact absurd h2.symm lb_ne_ln
    · exact of_dst (ln_inj h2).symm
    · exact absurd h2.symm pc_ne_ln

theorem Centres.lab_point (h : Centres u θ G L p₀ l₀ r ε c₀) (hL : 0 < L) (hε : 0 ≤ ε) (v : Fin (m+1)) (w : Md C m) :
    wc (ω₀ θ G) (Flab u v) w ≤ 2 * ε ∧ wc (ω₀ θ G) (Flen u v) w ≤ 2 * ε := by
  have a1 (c) : 0 ≤ ω₀ θ G c := by unfold ω₀; split; exact h.nn c; exact le_rfl
  by_cases hw : ∃ y, w = lb y
  · obtain ⟨y, rfl⟩ := hw
    constructor
    · refine wc_point (u:=u) a1 (fun _ => le_rfl) (h.pt 0 hL) hε (mid_card y v) fun c _ h2 => mem_filter.2 ⟨mem_univ _, ?_⟩
      obtain ⟨y', h3, h4⟩ := (mem_filter.1 h2).2
      rw [lb_inj h3]; exact h4
    · refine wc_point (u:=u) a1 (fun _ => le_rfl) (h.pt 0 hL) hε (A:={pl y v, mi y v}) card_le_two fun c _ h2 => ?_
      obtain ⟨y', h3, h4⟩ := (mem_filter.1 h2).2
      rw [← lb_inj h3] at h4
      simp only [mem_insert, mem_singleton]
      exact of_dst h4
  · constructor
    · exact wc_point (u:=u) a1 (fun _ => le_rfl) (h.pt 0 hL) hε (A:=∅) (by simp) fun c _ h2 => by
        obtain ⟨y', h3, _⟩ := (mem_filter.1 h2).2
        exact absurd ⟨y', h3⟩ hw
    · exact wc_point (u:=u) a1 (fun _ => le_rfl) (h.pt 0 hL) hε (A:=∅) (by simp) fun c _ h2 => by
        obtain ⟨y', h3, _⟩ := (mem_filter.1 h2).2
        exact absurd ⟨y', h3⟩ hw

theorem Centres.far_point (h : Centres u θ G L p₀ l₀ r ε c₀) (hl : 2*l < L) (hε : 0 ≤ ε) (v : Fin (m+1)) (w : Md C m) :
    wc (vt θ G l u) (Ffar u v) w ≤ 2 * ε := by
  obtain ⟨a1, _, a2⟩ := h.vt_facts hl
  by_cases hw : ∃ d, w = ln d
  · obtain ⟨d, rfl⟩ := hw
    refine wc_point (u:=u) a1 a2 (h.pt _ hl) hε (A:={pl v d}) ((card_singleton _).trans_le one_le_two) fun c hc h2 => mem_singleton.2 ?_
    obtain ⟨d', h3, h4, h5⟩ := (mem_filter.1 h2).2
    rw [← ln_inj h3] at h4 h5
    have h6 := (vt_ne hc).2
    have h7 := congrArg Fin.val h5
    have h8 := (u c).2
    simp only [mi] at h7
    exact Fin.ext (by simp only [pl]; omega)
  · exact wc_point (u:=u) a1 a2 (h.pt _ hl) hε (A:=∅) (by simp) fun c _ h2 => by
      obtain ⟨y', h3, _⟩ := (mem_filter.1 h2).2
      exact absurd ⟨y', h3⟩ hw

theorem Centres.al_point (h : Centres u θ G L p₀ l₀ r ε c₀) (hl : 2*l < L) (hε : 0 ≤ ε) {d d₂ : Fin (m+1)} (hd : 5 * d.val ≤ m) (hd₂ : 5 * d₂.val ≤ 2 * m)
    (w : Md C m) : wc (vt θ G l u) (Fal u d d₂) w ≤ 2 * ε := by
  obtain ⟨a1, _, a2⟩ := h.vt_facts hl
  rcases w with c₀ | y | d'
  · refine wc_point (u:=u) a1 a2 (h.pt _ hl) hε (A:={u c₀}) ((card_singleton _).trans_le one_le_two) fun c _ h2 => mem_singleton.2 ?_
    simp only [Fal, mem_insert, mem_singleton] at h2
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 pc_ne_lb
    · exact absurd h2 pc_ne_lb
    · exact congrArg u (pc_inj h2).symm
  · refine wc_point (u:=u) a1 a2 (h.pt _ hl) hε (A:={mi y d, pl y d₂}) card_le_two fun c hc h2 => ?_
    have h6 := (vt_ne hc).2
    have h8 := (u c).2
    simp only [Fal, mem_insert, mem_singleton] at h2 ⊢
    rcases h2 with h2 | h2 | h2
    · have h7 := congrArg Fin.val (lb_inj h2 : y = pl (u c) d)
      simp only [pl] at h7
      left; exact Fin.ext (by simp only [mi]; omega)
    · have h7 := congrArg Fin.val (lb_inj h2 : y = mi (u c) d₂)
      simp only [mi] at h7
      right; exact Fin.ext (by simp only [pl]; omega)
    · exact absurd h2.symm pc_ne_lb
  · refine wc_point (u:=u) a1 a2 (h.pt _ hl) hε (A:=∅) (by simp) fun c _ h2 => ?_
    simp only [Fal, mem_insert, mem_singleton] at h2
    rcases h2 with h2 | h2 | h2
    · exact absurd h2.symm lb_ne_ln
    · exact absurd h2.symm lb_ne_ln
    · exact absurd h2.symm pc_ne_ln

end fields

end LargeTrees.Rows
