import Mathlib

/-! Classes 3 and 4 (`appendices/automatic_midpoint_ports.tex` §1): an integral flow
on a multigraph with two edge-disjoint connected spanning edge sets can be changed so that every magnitude is
at least `M`. Loops are allowed. -/

namespace LargeTrees.LongChains
open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Net inflow of `f` at `v`; the edge `e` goes from `s e` to `t e`. -/
def inflow (s t : E → V) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e ∈ univ.filter (fun e => t e = v), f e - ∑ e ∈ univ.filter (fun e => s e = v), f e

/-- Degree of `v` in the edge set `A`; a loop counts twice. -/
def dg (s t : E → V) (A : Finset E) (v : V) : ℕ := (A.filter fun e => s e = v).card + (A.filter fun e => t e = v).card

/-- The edge set `T` connects all of `V`: it crosses every cut. -/
def Conn (s t : E → V) (T : Finset E) : Prop :=
  ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ e ∈ T, (s e ∈ S ∧ t e ∉ S) ∨ (s e ∉ S ∧ t e ∈ S)

omit [Fintype V] [DecidableEq E] in
private theorem inflow_eq_sum (s t : E → V) (f : E → ℤ) (v : V) :
    inflow s t f v = ∑ e : E, ((if t e = v then f e else 0) - (if s e = v then f e else 0)) := by
  unfold inflow
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem dg_eq_sum (s t : E → V) (A : Finset E) (v : V) :
    dg s t A v = ∑ e ∈ A, ((if s e = v then 1 else 0) + (if t e = v then 1 else 0)) := by
  unfold dg
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]

omit [Fintype V] [Fintype E] in
private theorem dg_erase (s t : E → V) {A : Finset E} {e : E} (he : e ∈ A) (v : V) :
    dg s t A v = dg s t (A.erase e) v + (if s e = v then 1 else 0) + (if t e = v then 1 else 0) := by
  rw [dg_eq_sum, dg_eq_sum, ← Finset.add_sum_erase A _ he]
  omega

omit [Fintype V] in
/-- An edge set with even degrees has a balanced orientation. -/
theorem balanced_signs (A : Finset E) (s t : E → V) (hA : ∀ v, Even (dg s t A v)) :
    ∃ σ : E → ℤ, (∀ e ∈ A, σ e = 1 ∨ σ e = -1) ∧ (∀ e, e ∉ A → σ e = 0) ∧ ∀ v, inflow s t σ v = 0 := by
  revert s t hA
  induction A using Finset.strongInduction with
  | H A ih =>
    intro s t hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · refine ⟨fun _ => 0, fun _ h => by simp at h, fun _ _ => rfl, fun v => ?_⟩
      simp [inflow]
    · by_cases hloop : s e = t e
      · let A₁ : Finset E := A.erase e
        have hA₁ : ∀ v, Even (dg s t A₁ v) := fun v => by
          have hd : dg s t A v = dg s t A₁ v + (if s e = v then 1 else 0) + (if t e = v then 1 else 0) :=
            dg_erase s t he v
          have hv := Nat.even_iff.1 (hA v)
          rw [hloop] at hd
          rw [Nat.even_iff]
          omega
        obtain ⟨σ₁, hσ₁1, hσ₁2, hσ₁3⟩ := ih A₁ (Finset.erase_ssubset he) s t hA₁
        let σ : E → ℤ := Function.update σ₁ e 1
        refine ⟨σ, fun a ha => ?_, fun a ha => ?_, fun v => ?_⟩
        · by_cases hae : a = e
          · rw [hae]
            left
            dsimp [σ]
            exact Function.update_self _ _ _
          · dsimp [σ]
            rw [Function.update_of_ne hae]
            exact hσ₁1 a (mem_erase.2 ⟨hae, ha⟩)
        · have hae : a ≠ e := fun h => ha (h ▸ he)
          dsimp [σ]
          rw [Function.update_of_ne hae]
          exact hσ₁2 a (fun h => ha (mem_of_mem_erase h))
        · trans inflow s t σ₁ v
          · simp_rw [inflow_eq_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hae : a = e
            · rw [hae]
              dsimp [σ]
              rw [Function.update_self, hloop]
              simp
            · dsimp [σ]
              rw [Function.update_of_ne hae]
          · exact hσ₁3 v
      · let v : V := t e
        have hte : t e = v := rfl
        have hpos : 0 < dg s t (A.erase e) v := by
          have hd := dg_erase s t he v
          have hv_ev := Nat.even_iff.1 (hA v)
          have hse : s e ≠ v := hloop
          rw [if_neg hse, if_pos hte] at hd
          omega
        have hex : ∃ e' ∈ A.erase e, s e' = v ∨ t e' = v := by
          unfold dg at hpos
          obtain h1 | h2 : 0 < ((A.erase e).filter fun a => s a = v).card ∨
              0 < ((A.erase e).filter fun a => t a = v).card := by omega
          · obtain ⟨e', he'⟩ := Finset.card_pos.1 h1
            rw [mem_filter] at he'
            exact ⟨e', he'.1, Or.inl he'.2⟩
          · obtain ⟨e', he'⟩ := Finset.card_pos.1 h2
            rw [mem_filter] at he'
            exact ⟨e', he'.1, Or.inr he'.2⟩
        obtain ⟨e', he', hinc⟩ := hex
        obtain ⟨hne', he'A⟩ := mem_erase.1 he'
        let w : V := if s e' = v then t e' else s e'
        let sgn : ℤ := if s e' = v then 1 else -1
        let A₁ : Finset E := A.erase e'
        let t₁ : E → V := Function.update t e w
        have heA₁ : e ∈ A₁ := mem_erase.2 ⟨hne'.symm, he⟩
        have hA₁ : ∀ x, Even (dg s t₁ A₁ x) := fun x => by
          let R : Finset E := A₁.erase e
          have hd1 : dg s t A x = dg s t A₁ x + (if s e' = x then 1 else 0) + (if t e' = x then 1 else 0) :=
            dg_erase s t he'A x
          have hd2 := dg_erase s t heA₁ x
          have hd3 := dg_erase s t₁ heA₁ x
          have hdR : dg s t₁ R x = dg s t R x := by
            simp_rw [dg_eq_sum]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hae : a ≠ e := ne_of_mem_erase ha
            dsimp [t₁]
            rw [Function.update_of_ne hae]
          dsimp only [R] at hdR
          have ht₁e : t₁ e = w := Function.update_self _ _ _
          have hv_ev := Nat.even_iff.1 (hA x)
          rw [Nat.even_iff]
          by_cases hse' : s e' = v
          · have hw : w = t e' := if_pos hse'
            rw [hdR, ht₁e, hw] at hd3
            rw [hte] at hd2
            rw [hse'] at hd1
            omega
          · have hte' : t e' = v := hinc.resolve_left hse'
            have hw : w = s e' := if_neg hse'
            rw [hdR, ht₁e, hw] at hd3
            rw [hte] at hd2
            rw [hte'] at hd1
            omega
        obtain ⟨σ₁, hσ₁1, hσ₁2, hσ₁3⟩ := ih A₁ (Finset.erase_ssubset he'A) s t₁ hA₁
        let σ : E → ℤ := Function.update σ₁ e' (sgn * σ₁ e)
        refine ⟨σ, fun a ha => ?_, fun a ha => ?_, fun x => ?_⟩
        · by_cases hae' : a = e'
          · rw [hae']
            dsimp [σ]
            rw [Function.update_self]
            rcases hσ₁1 e heA₁ with h | h <;> by_cases hse' : s e' = v <;> simp [sgn, hse', h]
          · dsimp [σ]
            rw [Function.update_of_ne hae']
            exact hσ₁1 a (mem_erase.2 ⟨hae', ha⟩)
        · have hae' : a ≠ e' := fun h => ha (h ▸ he'A)
          dsimp [σ]
          rw [Function.update_of_ne hae']
          exact hσ₁2 a (fun h => ha (mem_of_mem_erase h))
        · trans inflow s t₁ σ₁ x
          · simp_rw [inflow_eq_sum]
            let F1 : E → ℤ := fun a => (if t a = x then σ a else 0) - (if s a = x then σ a else 0)
            let F2 : E → ℤ := fun a => (if t₁ a = x then σ₁ a else 0) - (if s a = x then σ₁ a else 0)
            change ∑ a ∈ univ, F1 a = ∑ a ∈ univ, F2 a
            have hS1 : F1 e + (F1 e' + ∑ a ∈ (univ.erase e).erase e', F1 a) = ∑ a ∈ univ, F1 a := by
              rw [Finset.add_sum_erase (univ.erase e) F1 (mem_erase.2 ⟨hne', mem_univ e'⟩),
                  Finset.add_sum_erase univ F1 (mem_univ e)]
            have hS2 : F2 e + (F2 e' + ∑ a ∈ (univ.erase e).erase e', F2 a) = ∑ a ∈ univ, F2 a := by
              rw [Finset.add_sum_erase (univ.erase e) F2 (mem_erase.2 ⟨hne', mem_univ e'⟩),
                  Finset.add_sum_erase univ F2 (mem_univ e)]
            have hrest : ∑ a ∈ (univ.erase e).erase e', F1 a = ∑ a ∈ (univ.erase e).erase e', F2 a := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have hae' : a ≠ e' := ne_of_mem_erase ha
              have hae : a ≠ e := ne_of_mem_erase (mem_of_mem_erase ha)
              dsimp only [F1, F2, σ, t₁]
              rw [Function.update_of_ne hae', Function.update_of_ne hae]
            have hhead : F1 e + F1 e' = F2 e + F2 e' := by
              have hσe : σ e = σ₁ e := by dsimp [σ]; exact Function.update_of_ne hne'.symm _ _
              have hσe' : σ e' = sgn * σ₁ e := by dsimp [σ]; exact Function.update_self _ _ _
              have hσ₁e' : σ₁ e' = 0 := hσ₁2 e' (not_mem_erase e' A)
              have ht₁e : t₁ e = w := by dsimp [t₁]; exact Function.update_self _ _ _
              dsimp only [F1, F2]
              rw [hσe, hσe', hσ₁e', ht₁e, hte]
              by_cases hse' : s e' = v
              · have hsgn : sgn = 1 := if_pos hse'
                have hw : w = t e' := if_pos hse'
                rw [hse', hsgn, hw]
                split_ifs <;> ring
              · have hte' : t e' = v := hinc.resolve_left hse'
                have hsgn : sgn = -1 := if_neg hse'
                have hw : w = s e' := if_neg hse'
                rw [hte', hsgn, hw]
                split_ifs <;> ring
            linarith [hS1, hS2, hrest, hhead]
          · exact hσ₁3 x

omit [Fintype V] [Fintype E] in
private theorem dg_union_disjoint (s t : E → V) {A B : Finset E} (h : Disjoint A B) (v : V) :
    dg s t (A ∪ B) v = dg s t A v + dg s t B v := by
  rw [dg_eq_sum, dg_eq_sum, dg_eq_sum, Finset.sum_union h]

omit [Fintype V] [Fintype E] in
private theorem dg_symmDiff_add (s t : E → V) (A B : Finset E) (v : V) :
    dg s t (symmDiff A B) v + 2 * dg s t (A ∩ B) v = dg s t A v + dg s t B v := by
  have hsd_eq : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext x
    simp [Finset.mem_symmDiff]
  have h1 : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.2 fun x hx hy => (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hy).1
  have hsd : dg s t (symmDiff A B) v = dg s t (A \ B) v + dg s t (B \ A) v := by
    rw [hsd_eq, dg_union_disjoint s t h1]
  have hA : dg s t A v = dg s t (A \ B) v + dg s t (A ∩ B) v := by
    conv_lhs => rw [← Finset.sdiff_union_inter A B]
    exact dg_union_disjoint s t (Finset.disjoint_sdiff_inter A B) v
  have hB : dg s t B v = dg s t (B \ A) v + dg s t (A ∩ B) v := by
    conv_lhs => rw [← Finset.sdiff_union_inter B A]
    rw [dg_union_disjoint s t (Finset.disjoint_sdiff_inter B A) v, Finset.inter_comm B A]
  omega

omit [Fintype V] [Fintype E] in
private theorem even_dg_symmDiff (s t : E → V) (A B : Finset E) (v : V) :
    Even (dg s t (symmDiff A B) v) ↔ (Even (dg s t A v) ↔ Even (dg s t B v)) := by
  have h := dg_symmDiff_add s t A B v
  simp only [Nat.even_iff]
  omega

omit [Fintype E] [DecidableEq E] in
private theorem sum_dg (s t : E → V) (A : Finset E) :
    ∑ v : V, dg s t A v = 2 * A.card := by
  simp_rw [dg_eq_sum]
  rw [Finset.sum_comm]
  have h : ∀ e ∈ A, ∑ v : V, ((if s e = v then (1 : ℕ) else 0) + (if t e = v then 1 else 0)) = 2 := by
    intro e _
    rw [Finset.sum_add_distrib]
    simp
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype E] [DecidableEq E] in
private theorem even_card_odd_sum (s t : E → V) (A B : Finset E) :
    Even (univ.filter fun v => ¬ Even (dg s t A v + dg s t B v)).card := by
  rw [Nat.even_iff]
  have h1 : (∑ v : V, (dg s t A v + dg s t B v)) % 2 = 0 := by
    rw [Finset.sum_add_distrib, sum_dg, sum_dg]
    omega
  have h2 : ∀ v : V, (dg s t A v + dg s t B v) % 2 =
      if ¬ Even (dg s t A v + dg s t B v) then 1 else 0 := fun v => by
    by_cases hv : Even (dg s t A v + dg s t B v)
    · rw [if_neg (not_not.2 hv), Nat.even_iff.1 hv]
    · rw [if_pos hv, Nat.not_even_iff.1 hv]
  rw [Finset.sum_nat_mod] at h1
  simp_rw [h2] at h1
  rw [← Finset.card_filter] at h1
  convert h1

omit [Fintype E] in
private theorem exists_path_parity {s t : E → V} {T : Finset E} (hT : Conn s t T)
    (u w : V) (huw : u ≠ w) :
    ∃ P ⊆ T, ∀ v : V, ¬ Even (dg s t P v) ↔ v = u ∨ v = w := by
  classical
  let R : Finset V := univ.filter fun z =>
    z = u ∨ ∃ P ⊆ T, ∀ v : V, ¬ Even (dg s t P v) ↔ v = u ∨ v = z
  have huR : u ∈ R := mem_filter.2 ⟨mem_univ u, Or.inl rfl⟩
  have hRc : ¬ Rᶜ.Nonempty := by
    intro hne
    obtain ⟨e, heT, hcross⟩ := hT R ⟨u, huR⟩ hne
    have hxy : ∃ x y, x ∈ R ∧ y ∉ R ∧ ((s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)) := by
      rcases hcross with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact ⟨s e, t e, hs, ht, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨t e, s e, ht, hs, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨x, y, hxR, hyR, hst⟩ := hxy
    have hxy_ne : x ≠ y := fun h => hyR (h ▸ hxR)
    have huy : u ≠ y := fun h => hyR (h ▸ huR)
    have he_par : ∀ v : V, ¬ Even (dg s t {e} v) ↔ v = x ∨ v = y := fun v => by
      have hdg : dg s t {e} v = (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
        rw [dg_eq_sum, Finset.sum_singleton]
        rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · rw [hs, ht]
        · rw [hs, ht, add_comm]
      rw [hdg, Nat.even_iff]
      by_cases hvx : v = x <;> by_cases hvy : v = y
      · exact absurd (hvx.symm.trans hvy) hxy_ne
      · rw [if_pos hvx.symm, if_neg (fun h => hvy h.symm)]
        simp [hvx]
      · rw [if_neg (fun h => hvx h.symm), if_pos hvy.symm]
        simp [hvy]
      · rw [if_neg (fun h => hvx h.symm), if_neg (fun h => hvy h.symm)]
        simp [hvx, hvy]
    by_cases hux : u = x
    · refine hyR (mem_filter.2 ⟨mem_univ y, Or.inr ⟨{e}, Finset.singleton_subset_iff.2 heT, fun v => ?_⟩⟩)
      rw [hux]
      exact he_par v
    · obtain ⟨P, hPT, hP⟩ := (mem_filter.1 hxR).2.resolve_left (Ne.symm hux)
      have hP'T : symmDiff P {e} ⊆ T := by
        intro a ha
        rw [Finset.mem_symmDiff, Finset.mem_singleton] at ha
        rcases ha with ⟨haP, _⟩ | ⟨rfl, _⟩
        · exact hPT haP
        · exact heT
      have hP' : ∀ v : V, ¬ Even (dg s t (symmDiff P {e}) v) ↔ v = u ∨ v = y := fun v => by
        by_cases hvu : v = u
        · rw [hvu]
          have h1' := even_dg_symmDiff s t P {e} u
          have hPu : ¬ Even (dg s t P u) := (hP u).2 (Or.inl rfl)
          have heu : Even (dg s t {e} u) := by
            by_contra hneu
            rcases (he_par u).1 hneu with h | h
            · exact hux h
            · exact huy h
          simp [h1', hPu, heu]
        · by_cases hvx : v = x
          · rw [hvx]
            have h1' := even_dg_symmDiff s t P {e} x
            have hPx : ¬ Even (dg s t P x) := (hP x).2 (Or.inr rfl)
            have hex : ¬ Even (dg s t {e} x) := (he_par x).2 (Or.inl rfl)
            simp [h1', hPx, hex, Ne.symm hux, hxy_ne]
          · by_cases hvy : v = y
            · rw [hvy]
              have h1' := even_dg_symmDiff s t P {e} y
              have hPy : Even (dg s t P y) := by
                by_contra hnPy
                rcases (hP y).1 hnPy with h | h
                · exact huy h.symm
                · exact hxy_ne h.symm
              have hey : ¬ Even (dg s t {e} y) := (he_par y).2 (Or.inr rfl)
              simp [h1', hPy, hey]
            · have h1 := even_dg_symmDiff s t P {e} v
              have hPv : Even (dg s t P v) := by
                by_contra hnPv
                rcases (hP v).1 hnPv with h | h
                · exact hvu h
                · exact hvx h
              have hev : Even (dg s t {e} v) := by
                by_contra hnev
                rcases (he_par v).1 hnev with h | h
                · exact hvx h
                · exact hvy h
              simp [h1, hPv, hev, hvu, hvy]
      exact hyR (mem_filter.2 ⟨mem_univ y, Or.inr ⟨symmDiff P {e}, hP'T, hP'⟩⟩)
  have hwR : w ∈ R := by
    by_contra hw
    exact hRc ⟨w, Finset.mem_compl.2 hw⟩
  exact (mem_filter.1 hwR).2.resolve_left huw.symm

omit [Fintype E] in
/-- Every edge set can be completed to even degrees inside a connected set. -/
theorem even_completion {s t : E → V} {T : Finset E} (hT : Conn s t T) (A : Finset E) :
    ∃ B ⊆ T, ∀ v, Even (dg s t A v + dg s t B v) := by
  let oddV : Finset E → Finset V := fun B => univ.filter fun v => ¬ Even (dg s t A v + dg s t B v)
  have hstep : ∀ k (B : Finset E), B ⊆ T → (oddV B).card ≤ k →
      ∃ B' ⊆ T, ∀ v, Even (dg s t A v + dg s t B' v) := by
    intro k
    induction k with
    | zero =>
      intro B hBT hcard
      refine ⟨B, hBT, fun v => ?_⟩
      have h0 : oddV B = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      by_contra hnv
      have hv : v ∈ oddV B := mem_filter.2 ⟨mem_univ v, hnv⟩
      rw [h0] at hv
      simp at hv
    | succ k ih =>
      intro B hBT hcard
      rcases Nat.eq_zero_or_pos (oddV B).card with h0 | hpos
      · refine ⟨B, hBT, fun v => ?_⟩
        have hem : oddV B = ∅ := Finset.card_eq_zero.1 h0
        by_contra hnv
        have hv : v ∈ oddV B := mem_filter.2 ⟨mem_univ v, hnv⟩
        rw [hem] at hv
        simp at hv
      · have hev : Even (oddV B).card := even_card_odd_sum s t A B
        have hgt1 : 1 < (oddV B).card := Nat.one_lt_of_ne_zero_of_even hpos.ne' hev
        obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 hgt1
        obtain ⟨P, hPT, hP⟩ := exists_path_parity hT u w huw
        let B₁ : Finset E := symmDiff B P
        have hB₁T : B₁ ⊆ T := by
          intro e he
          rw [Finset.mem_symmDiff] at he
          rcases he with ⟨heB, _⟩ | ⟨heP, _⟩
          · exact hBT heB
          · exact hPT heP
        have hodd : oddV B₁ = ((oddV B).erase u).erase w := by
          ext v
          simp only [oddV, mem_filter, mem_univ, true_and, mem_erase]
          dsimp only [B₁]
          by_cases hvu : v = u
          · rw [hvu]
            have h1' := even_dg_symmDiff s t B P u
            have hnp : ¬ Even (dg s t P u) := (hP u).2 (Or.inl rfl)
            have hu' := (mem_filter.1 hu).2
            simp only [Nat.even_add, h1'] at hu' ⊢
            by_cases ha : Even (dg s t A u) <;> by_cases hb : Even (dg s t B u)
            · exact absurd (iff_of_true ha hb) hu'
            · simp [ha, hb, hnp]
            · simp [ha, hb, hnp]
            · exact absurd (iff_of_false ha hb) hu'
          · by_cases hvw : v = w
            · rw [hvw]
              have h1' := even_dg_symmDiff s t B P w
              have hnp : ¬ Even (dg s t P w) := (hP w).2 (Or.inr rfl)
              have hw' := (mem_filter.1 hw).2
              simp only [Nat.even_add, h1'] at hw' ⊢
              by_cases ha : Even (dg s t A w) <;> by_cases hb : Even (dg s t B w)
              · exact absurd (iff_of_true ha hb) hw'
              · simp [ha, hb, hnp]
              · simp [ha, hb, hnp]
              · exact absurd (iff_of_false ha hb) hw'
            · have h1 := even_dg_symmDiff s t B P v
              have hp : Even (dg s t P v) := Classical.byContradiction fun hnp => by
                rcases (hP v).1 hnp with h | h
                · exact hvu h
                · exact hvw h
              simp only [Nat.even_add, h1, hp, iff_true]
              simp [hvu, hvw]
        have hw' : w ∈ (oddV B).erase u := mem_erase.2 ⟨huw.symm, hw⟩
        have hc1 : ((oddV B).erase u).card + 1 = (oddV B).card := Finset.card_erase_add_one hu
        have hc2 : (((oddV B).erase u).erase w).card + 1 = ((oddV B).erase u).card :=
          Finset.card_erase_add_one hw'
        have hle : (oddV B₁).card ≤ k := by rw [hodd]; omega
        exact ih B₁ hB₁T hle
  exact hstep (oddV ∅).card ∅ (Finset.empty_subset T) le_rfl

omit [Fintype V] [DecidableEq E] in
private theorem inflow_add_smul (s t : E → V) (f σ : E → ℤ) (c : ℤ) (v : V) :
    inflow s t (fun e => f e + c * σ e) v = inflow s t f v + c * inflow s t σ v := by
  simp only [inflow_eq_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

private theorem abs_add_mul_sign_le {x c s : ℤ} (hc : 0 ≤ c) (hs : s = 1 ∨ s = -1 ∨ s = 0) :
    |x + c * s| ≤ |x| + c := by
  have hcs : |c * s| ≤ c := by
    rcases hs with rfl | rfl | rfl <;> simp [abs_of_nonneg hc, hc]
  have h1 := abs_add_le x (c * s)
  linarith

private theorem sub_abs_le_abs_add_mul_sign {x c s : ℤ} (hc : 0 ≤ c) (hs : s = 1 ∨ s = -1) :
    c - |x| ≤ |x + c * s| := by
  have hcs : |c * s| = c := by
    rcases hs with rfl | rfl <;> simp [abs_of_nonneg hc]
  have h1 : c ≤ |x + c * s| + |x| := calc
    c = |c * s| := hcs.symm
    _ = |(x + c * s) + (-x)| := congrArg abs (by ring)
    _ ≤ |x + c * s| + |-x| := abs_add_le _ _
    _ = |x + c * s| + |x| := by rw [abs_neg]
  linarith

private theorem abs_sub_le_abs_add_mul_sign {x c s : ℤ} (hc : 0 ≤ c) (hs : s = 1 ∨ s = -1 ∨ s = 0) :
    |x| - c ≤ |x + c * s| := by
  have hcs : |c * s| ≤ c := by
    rcases hs with rfl | rfl | rfl <;> simp [abs_of_nonneg hc, hc]
  have h1 : |x| ≤ |x + c * s| + |c * s| := calc
    |x| = |(x + c * s) + (-(c * s))| := congrArg abs (by ring)
    _ ≤ |x + c * s| + |-(c * s)| := abs_add_le _ _
    _ = |x + c * s| + |c * s| := by rw [abs_neg]
  linarith

/-- FLOWFIX. -/
theorem flow_fix {s t : E → V} {T₁ T₂ : Finset E} (hd : Disjoint T₁ T₂) (h₁ : Conn s t T₁) (h₂ : Conn s t T₂)
    (f : E → ℤ) {K M : ℤ} (hM : 0 ≤ M) (hf : ∀ e, |f e| ≤ K - 8 * M) :
    ∃ f' : E → ℤ, (∀ v, inflow s t f' v = inflow s t f v) ∧ ∀ e, M ≤ |f' e| ∧ |f' e| ≤ K := by
  let A₁ : Finset E := univ.filter fun e => e ∉ T₁ ∧ |f e| < 3 * M
  obtain ⟨B₁, hB₁T, hB₁ev⟩ := even_completion h₁ A₁
  have hd₁ : Disjoint A₁ B₁ := Finset.disjoint_left.2 fun e heA heB =>
    (mem_filter.1 heA).2.1 (hB₁T heB)
  have hev₁ : ∀ v, Even (dg s t (A₁ ∪ B₁) v) := fun v => by
    rw [dg_union_disjoint s t hd₁ v]
    exact hB₁ev v
  obtain ⟨σ₁, hσ₁_pm, hσ₁_zero, hσ₁_bal⟩ := balanced_signs (A₁ ∪ B₁) s t hev₁
  let f₁ : E → ℤ := fun e => f e + 6 * M * σ₁ e
  have hf₁_flow : ∀ v, inflow s t f₁ v = inflow s t f v := fun v => by
    dsimp [f₁]
    rw [inflow_add_smul, hσ₁_bal v, mul_zero, add_zero]
  have hσ₁_val : ∀ e, σ₁ e = 1 ∨ σ₁ e = -1 ∨ σ₁ e = 0 := fun e => by
    by_cases he : e ∈ A₁ ∪ B₁
    · rcases hσ₁_pm e he with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hσ₁_zero e he))
  have hf₁_le : ∀ e, |f₁ e| ≤ K - 2 * M := fun e => by
    dsimp [f₁]
    have h1 := abs_add_mul_sign_le (x := f e) (by linarith : 0 ≤ 6 * M) (hσ₁_val e)
    linarith [hf e]
  have hf₁_out : ∀ e, e ∉ T₁ → 3 * M ≤ |f₁ e| := fun e he => by
    by_cases hlt : |f e| < 3 * M
    · have heA₁ : e ∈ A₁ := mem_filter.2 ⟨mem_univ e, he, hlt⟩
      dsimp [f₁]
      have h1 := sub_abs_le_abs_add_mul_sign (x := f e) (by linarith : 0 ≤ 6 * M)
        (hσ₁_pm e (mem_union.2 (Or.inl heA₁)))
      linarith
    · have hge : 3 * M ≤ |f e| := not_lt.1 hlt
      have he1 : e ∉ A₁ ∪ B₁ := by
        intro hmem
        rcases mem_union.1 hmem with heA₁ | heB₁
        · exact hlt (mem_filter.1 heA₁).2.2
        · exact he (hB₁T heB₁)
      have h0 : σ₁ e = 0 := hσ₁_zero e he1
      have hfeq : f₁ e = f e := by dsimp [f₁]; rw [h0, mul_zero, add_zero]
      rw [hfeq]
      exact hge
  let A₂ : Finset E := univ.filter fun e => e ∈ T₁ ∧ |f₁ e| < M
  obtain ⟨B₂, hB₂T, hB₂ev⟩ := even_completion h₂ A₂
  have hd₂ : Disjoint A₂ B₂ := Finset.disjoint_left.2 fun e heA heB =>
    (Finset.disjoint_left.1 hd (mem_filter.1 heA).2.1) (hB₂T heB)
  have hev₂ : ∀ v, Even (dg s t (A₂ ∪ B₂) v) := fun v => by
    rw [dg_union_disjoint s t hd₂ v]
    exact hB₂ev v
  obtain ⟨σ₂, hσ₂_pm, hσ₂_zero, hσ₂_bal⟩ := balanced_signs (A₂ ∪ B₂) s t hev₂
  let f' : E → ℤ := fun e => f₁ e + 2 * M * σ₂ e
  have hσ₂_val : ∀ e, σ₂ e = 1 ∨ σ₂ e = -1 ∨ σ₂ e = 0 := fun e => by
    by_cases he : e ∈ A₂ ∪ B₂
    · rcases hσ₂_pm e he with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hσ₂_zero e he))
  refine ⟨f', fun v => ?_, fun e => ⟨?_, ?_⟩⟩
  · dsimp [f']
    rw [inflow_add_smul, hσ₂_bal v, mul_zero, add_zero, hf₁_flow v]
  · by_cases he : e ∈ T₁
    · by_cases hlt : |f₁ e| < M
      · have heA₂ : e ∈ A₂ := mem_filter.2 ⟨mem_univ e, he, hlt⟩
        dsimp [f']
        have h1 := sub_abs_le_abs_add_mul_sign (x := f₁ e) (by linarith : 0 ≤ 2 * M)
          (hσ₂_pm e (mem_union.2 (Or.inl heA₂)))
        linarith
      · have hge : M ≤ |f₁ e| := not_lt.1 hlt
        have he2 : e ∉ A₂ ∪ B₂ := by
          intro hmem
          rcases mem_union.1 hmem with heA₂ | heB₂
          · exact hlt (mem_filter.1 heA₂).2.2
          · exact (Finset.disjoint_left.1 hd he) (hB₂T heB₂)
        have h0 : σ₂ e = 0 := hσ₂_zero e he2
        have hfeq : f' e = f₁ e := by dsimp [f']; rw [h0, mul_zero, add_zero]
        rw [hfeq]
        exact hge
    · dsimp [f']
      have h1 := abs_sub_le_abs_add_mul_sign (x := f₁ e) (by linarith : 0 ≤ 2 * M) (hσ₂_val e)
      have h2 := hf₁_out e he
      linarith
  · dsimp [f']
    have h1 := abs_add_mul_sign_le (x := f₁ e) (by linarith : 0 ≤ 2 * M) (hσ₂_val e)
    linarith [hf₁_le e]

end LargeTrees.LongChains
