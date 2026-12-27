import LargeTrees.LongChains.Flow.IntegralFlow

/-! Integral flows from the cut condition. -/

namespace LargeTrees.LongChains
open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
private theorem inflow_eq_sum (s t : E → V) (f : E → ℤ) (v : V) :
    inflow s t f v = ∑ e : E, ((if t e = v then f e else 0) - (if s e = v then f e else 0)) := by
  unfold inflow
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]

private def cap (s t : E → V) (u : E → ℕ) (S : Finset V) : ℤ :=
  ∑ e, if t e ∈ S ∧ s e ∉ S then (u e : ℤ) else 0

omit [Fintype V] in
private theorem cap_update_sub_one (s t : E → V) {u : E → ℕ} {e : E} (he : 1 ≤ u e)
    (S : Finset V) :
    cap s t (Function.update u e (u e - 1)) S =
      cap s t u S - if t e ∈ S ∧ s e ∉ S then 1 else 0 := by
  unfold cap
  let F1 : E → ℤ := fun x =>
    if t x ∈ S ∧ s x ∉ S then ((Function.update u e (u e - 1) x : ℕ) : ℤ) else 0
  let F2 : E → ℤ := fun x => if t x ∈ S ∧ s x ∉ S then (u x : ℤ) else 0
  change ∑ x ∈ univ, F1 x = ∑ x ∈ univ, F2 x - if t e ∈ S ∧ s e ∉ S then 1 else 0
  rw [← Finset.add_sum_erase univ F1 (mem_univ e),
      ← Finset.add_sum_erase univ F2 (mem_univ e)]
  have hrest : ∑ x ∈ univ.erase e, F1 x = ∑ x ∈ univ.erase e, F2 x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxe : x ≠ e := ne_of_mem_erase hx
    dsimp only [F1, F2]
    rw [Function.update_of_ne hxe]
  have hu'e : ((Function.update u e (u e - 1) e : ℕ) : ℤ) = (u e : ℤ) - 1 := by
    rw [Function.update_self, Nat.cast_sub he, Nat.cast_one]
  rw [hrest]
  dsimp only [F1, F2]
  by_cases h : t e ∈ S ∧ s e ∉ S
  · simp only [if_pos h, hu'e]
    ring
  · simp only [if_neg h]
    ring

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem cap_submodular_edge (s t : E → V) (u : E → ℕ) (S T : Finset V) (x : E) :
    (if t x ∈ S ∩ T ∧ s x ∉ S ∩ T then (u x : ℤ) else 0) +
      (if t x ∈ S ∪ T ∧ s x ∉ S ∪ T then (u x : ℤ) else 0) ≤
    (if t x ∈ S ∧ s x ∉ S then (u x : ℤ) else 0) +
      (if t x ∈ T ∧ s x ∉ T then (u x : ℤ) else 0) := by
  by_cases h1 : t x ∈ S <;> by_cases h2 : t x ∈ T <;>
    by_cases h3 : s x ∈ S <;> by_cases h4 : s x ∈ T <;>
    simp [Finset.mem_inter, Finset.mem_union, h1, h2, h3, h4]

omit [Fintype V] in
private theorem cap_submodular_lt (s t : E → V) (u : E → ℕ) (S T : Finset V) (e : E)
    (haS : s e ∈ S) (hbS : t e ∉ S) (hbT : t e ∈ T) (haT : s e ∉ T) (he : 1 ≤ u e) :
    cap s t u (S ∩ T) + cap s t u (S ∪ T) < cap s t u S + cap s t u T := by
  unfold cap
  let L : E → ℤ := fun x =>
    (if t x ∈ S ∩ T ∧ s x ∉ S ∩ T then (u x : ℤ) else 0) +
      (if t x ∈ S ∪ T ∧ s x ∉ S ∪ T then (u x : ℤ) else 0)
  let R : E → ℤ := fun x =>
    (if t x ∈ S ∧ s x ∉ S then (u x : ℤ) else 0) +
      (if t x ∈ T ∧ s x ∉ T then (u x : ℤ) else 0)
  have hL_eq : (∑ x, if t x ∈ S ∩ T ∧ s x ∉ S ∩ T then (u x : ℤ) else 0) +
      (∑ x, if t x ∈ S ∪ T ∧ s x ∉ S ∪ T then (u x : ℤ) else 0) =
      L e + ∑ x ∈ univ.erase e, L x := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.add_sum_erase univ L (mem_univ e)).symm
  have hR_eq : (∑ x, if t x ∈ S ∧ s x ∉ S then (u x : ℤ) else 0) +
      (∑ x, if t x ∈ T ∧ s x ∉ T then (u x : ℤ) else 0) =
      R e + ∑ x ∈ univ.erase e, R x := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.add_sum_erase univ R (mem_univ e)).symm
  have hrest : ∑ x ∈ univ.erase e, L x ≤ ∑ x ∈ univ.erase e, R x :=
    Finset.sum_le_sum fun x _ => cap_submodular_edge s t u S T x
  have hLe : L e = 0 := by
    dsimp only [L]
    simp [Finset.mem_inter, Finset.mem_union, haS, hbS, hbT, haT]
  have hRe : R e = (u e : ℤ) := by
    dsimp only [R]
    simp [haS, hbS, hbT, haT]
  rw [hL_eq, hR_eq, hLe, hRe]
  omega

/-- Directed capacities `u`, demand `h`: if no set demands more than can enter it, an integral flow exists. -/
theorem flow_of_cut (s t : E → V) (u : E → ℕ) (h : V → ℤ) (h0 : ∑ v, h v = 0)
    (hc : ∀ S : Finset V, ∑ v ∈ S, h v ≤ ∑ e, if t e ∈ S ∧ s e ∉ S then (u e : ℤ) else 0) :
    ∃ φ : E → ℤ, (∀ e, 0 ≤ φ e ∧ φ e ≤ u e) ∧ ∀ v, inflow s t φ v = h v := by
  have hc₀ : ∀ S : Finset V, ∑ v ∈ S, h v ≤ cap s t u S := hc
  have aux : ∀ (n : ℕ) (u : E → ℕ) (h : V → ℤ), ∑ e, u e = n → ∑ v, h v = 0 →
      (∀ S : Finset V, ∑ v ∈ S, h v ≤ cap s t u S) →
      ∃ φ : E → ℤ, (∀ e, 0 ≤ φ e ∧ φ e ≤ u e) ∧ ∀ v, inflow s t φ v = h v := by
    intro n
    induction n with
    | zero =>
      intro u h hsum h0 hc
      have hu : ∀ e, u e = 0 := fun e => by
        have hle : u e ≤ ∑ x, u x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)
        omega
      have hcap : ∀ S : Finset V, cap s t u S = 0 := fun S => by
        unfold cap
        exact Finset.sum_eq_zero fun e _ => by simp [hu e]
      have hle : ∀ S : Finset V, ∑ v ∈ S, h v ≤ 0 := fun S => (hc S).trans_eq (hcap S)
      have hh : ∀ v : V, h v = 0 := fun v => by
        have h1 : ∑ x ∈ ({v} : Finset V), h x ≤ 0 := hle {v}
        have h2 : ∑ x ∈ ({v} : Finset V)ᶜ, h x ≤ 0 := hle {v}ᶜ
        have h3 : ∑ x ∈ ({v} : Finset V), h x + ∑ x ∈ ({v} : Finset V)ᶜ, h x = ∑ x, h x :=
          Finset.sum_add_sum_compl {v} h
        rw [Finset.sum_singleton, h0] at h3
        rw [Finset.sum_singleton] at h1
        omega
      refine ⟨fun _ => 0, fun e => ⟨le_rfl, Nat.cast_nonneg (u e)⟩, fun v => ?_⟩
      simp [inflow, hh v]
    | succ n ih =>
      intro u h hsum h0 hc
      have hex : ∃ e : E, 1 ≤ u e := by
        by_contra hne
        push_neg at hne
        have hz : ∑ e : E, u e = 0 := Finset.sum_eq_zero fun e _ => by have := hne e; omega
        omega
      obtain ⟨e, he⟩ := hex
      set a : V := s e
      set b : V := t e
      let u' : E → ℕ := Function.update u e (u e - 1)
      have hu'_sum : ∑ x, u' x = n := by
        have h1 : u e + ∑ x ∈ univ.erase e, u x = ∑ x, u x :=
          Finset.add_sum_erase univ u (mem_univ e)
        have h2 : u' e + ∑ x ∈ univ.erase e, u' x = ∑ x, u' x :=
          Finset.add_sum_erase univ u' (mem_univ e)
        have hrest : ∑ x ∈ univ.erase e, u' x = ∑ x ∈ univ.erase e, u x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          dsimp [u']
          exact Function.update_of_ne (ne_of_mem_erase hx) _ _
        have hu'e : u' e = u e - 1 := Function.update_self _ _ _
        omega
      have hu'_le : ∀ x, u' x ≤ u x := fun x => by
        by_cases hx : x = e
        · rw [hx]; dsimp [u']; rw [Function.update_self]; omega
        · dsimp [u']; rw [Function.update_of_ne hx]
      by_cases hc_ok : ∀ S : Finset V, ∑ v ∈ S, h v ≤ cap s t u' S
      · obtain ⟨φ, hφ_b, hφ_in⟩ := ih u' h hu'_sum h0 hc_ok
        exact ⟨φ, fun x => ⟨(hφ_b x).1, (hφ_b x).2.trans (Nat.cast_le.2 (hu'_le x))⟩, hφ_in⟩
      · push_neg at hc_ok
        obtain ⟨T, hT_lt⟩ := hc_ok
        have hT_info : b ∈ T ∧ a ∉ T ∧ ∑ v ∈ T, h v = cap s t u T := by
          have hcapT := cap_update_sub_one s t he T
          change cap s t u' T = cap s t u T - if b ∈ T ∧ a ∉ T then 1 else 0 at hcapT
          have hcT := hc T
          by_cases hba : b ∈ T ∧ a ∉ T
          · rw [if_pos hba] at hcapT
            exact ⟨hba.1, hba.2, by omega⟩
          · rw [if_neg hba] at hcapT
            exfalso
            omega
        obtain ⟨hbT, haT, hTeq⟩ := hT_info
        let h' : V → ℤ := fun v => h v - (if b = v then 1 else 0) + (if a = v then 1 else 0)
        have hh'_sum : ∀ S : Finset V,
            ∑ v ∈ S, h' v = ∑ v ∈ S, h v - (if b ∈ S then 1 else 0) + (if a ∈ S then 1 else 0) := by
          intro S
          dsimp [h']
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_ite_eq S b (fun _ => (1 : ℤ)), Finset.sum_ite_eq S a (fun _ => (1 : ℤ))]
        have hh'0 : ∑ v, h' v = 0 := by
          have hs := hh'_sum univ
          rw [if_pos (mem_univ b), if_pos (mem_univ a), h0] at hs
          omega
        have hc' : ∀ S : Finset V, ∑ v ∈ S, h' v ≤ cap s t u' S := by
          refine Classical.byContradiction fun hbad => ?_
          push_neg at hbad
          obtain ⟨S, hS_lt⟩ := hbad
          have hS_info : a ∈ S ∧ b ∉ S ∧ ∑ v ∈ S, h v = cap s t u S := by
            have hs := hh'_sum S
            have hcapS := cap_update_sub_one s t he S
            change cap s t u' S = cap s t u S - if b ∈ S ∧ a ∉ S then 1 else 0 at hcapS
            have hcS := hc S
            by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
            · rw [if_pos hb, if_pos ha] at hs
              rw [if_neg (fun h => h.2 ha)] at hcapS
              exfalso
              omega
            · rw [if_neg hb, if_pos ha] at hs
              rw [if_neg (fun h => hb h.1)] at hcapS
              exact ⟨ha, hb, by omega⟩
            · rw [if_pos hb, if_neg ha] at hs
              rw [if_pos ⟨hb, ha⟩] at hcapS
              exfalso
              omega
            · rw [if_neg hb, if_neg ha] at hs
              rw [if_neg (fun h => hb h.1)] at hcapS
              exfalso
              omega
          obtain ⟨haS, hbS, hSeq⟩ := hS_info
          have hmod : ∑ v ∈ S ∪ T, h v + ∑ v ∈ S ∩ T, h v = ∑ v ∈ S, h v + ∑ v ∈ T, h v :=
            Finset.sum_union_inter
          have huncross := cap_submodular_lt s t u S T e haS hbS hbT haT he
          have hcUT : ∑ v ∈ S ∪ T, h v ≤ cap s t u (S ∪ T) := hc (S ∪ T)
          have hcIT : ∑ v ∈ S ∩ T, h v ≤ cap s t u (S ∩ T) := hc (S ∩ T)
          omega
        obtain ⟨φ', hφ'_b, hφ'_in⟩ := ih u' h' hu'_sum hh'0 hc'
        let φ : E → ℤ := fun x => φ' x + if x = e then 1 else 0
        refine ⟨φ, fun x => ?_, fun v => ?_⟩
        · dsimp [φ]
          by_cases hxe : x = e
          · rw [if_pos hxe, hxe]
            have h1 := hφ'_b e
            have hu'e : u' e = u e - 1 := Function.update_self _ _ _
            rw [hu'e] at h1
            omega
          · rw [if_neg hxe]
            have h1 := hφ'_b x
            have h2 : (u' x : ℤ) ≤ (u x : ℤ) := Nat.cast_le.2 (hu'_le x)
            omega
        · have hdiff : inflow s t φ v =
              inflow s t φ' v + (if t e = v then 1 else 0) - (if s e = v then 1 else 0) := by
            simp_rw [inflow_eq_sum]
            let G1 : E → ℤ := fun x => (if t x = v then φ x else 0) - (if s x = v then φ x else 0)
            let G2 : E → ℤ := fun x => (if t x = v then φ' x else 0) - (if s x = v then φ' x else 0)
            change ∑ x ∈ univ, G1 x =
              ∑ x ∈ univ, G2 x + (if t e = v then 1 else 0) - (if s e = v then 1 else 0)
            rw [← Finset.add_sum_erase univ G1 (mem_univ e),
                ← Finset.add_sum_erase univ G2 (mem_univ e)]
            have hrest : ∑ x ∈ univ.erase e, G1 x = ∑ x ∈ univ.erase e, G2 x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxe : x ≠ e := ne_of_mem_erase hx
              dsimp only [G1, G2, φ]
              rw [if_neg hxe, add_zero]
            have hhead : G1 e = G2 e + (if t e = v then 1 else 0) - (if s e = v then 1 else 0) := by
              dsimp only [G1, G2, φ]
              rw [if_pos rfl]
              split_ifs <;> ring
            rw [hrest, hhead]
            ring
          rw [hdiff, hφ'_in v]
          dsimp only [h', a, b]
          split_ifs <;> ring
  exact aux (∑ e, u e) u h rfl h0 hc₀

/-- The same with flow allowed in both directions. -/
theorem flow_of_cut_both (s t : E → V) (b : ℕ) (h : V → ℤ) (h0 : ∑ v, h v = 0)
    (hc : ∀ S : Finset V, ∑ v ∈ S, h v ≤ b * ((univ.filter fun e => (s e ∈ S ∧ t e ∉ S) ∨ (s e ∉ S ∧ t e ∈ S)).card : ℤ)) :
    ∃ φ : E → ℤ, (∀ e, |φ e| ≤ b) ∧ ∀ v, inflow s t φ v = h v := by
  let s' : E ⊕ E → V := Sum.elim s t
  let t' : E ⊕ E → V := Sum.elim t s
  have hc' : ∀ S : Finset V,
      ∑ v ∈ S, h v ≤ ∑ e : E ⊕ E, if t' e ∈ S ∧ s' e ∉ S then (b : ℤ) else 0 := by
    intro S
    refine (hc S).trans_eq ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Fintype.sum_sum_type]
    change _ = (∑ e : E, if t e ∈ S ∧ s e ∉ S then (b : ℤ) else 0) +
      (∑ e : E, if s e ∈ S ∧ t e ∉ S then (b : ℤ) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hs : s e ∈ S <;> by_cases ht : t e ∈ S <;> simp [hs, ht]
  obtain ⟨ψ, hψ_b, hψ_in⟩ := flow_of_cut s' t' (fun _ => b) h h0 hc'
  refine ⟨fun e => ψ (Sum.inl e) - ψ (Sum.inr e), fun e => ?_, fun v => ?_⟩
  · have h1 := hψ_b (Sum.inl e)
    have h2 := hψ_b (Sum.inr e)
    dsimp only at h1 h2 ⊢
    rw [abs_le]
    constructor <;> omega
  · rw [← hψ_in v]
    simp_rw [inflow_eq_sum]
    rw [Fintype.sum_sum_type]
    change _ =
      (∑ e : E, ((if t e = v then ψ (Sum.inl e) else 0) - (if s e = v then ψ (Sum.inl e) else 0))) +
        (∑ e : E, ((if s e = v then ψ (Sum.inr e) else 0) - (if t e = v then ψ (Sum.inr e) else 0)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring

end LargeTrees.LongChains
