import LargeTrees.ManyLeaves.PortCases

/-!
# Class 2, large sites: data of the port step

`PortData`: the first anchor `u` and the set `S` leave the core, `tag` gets a prescribed label, `T ⊆ {tag}` is hung on `v`.
**`exists_port_data`**: the four cases of `graceful_of_sections`, without labels. `PortData.extend`: leaves may be added to the core.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

structure PortData (p : Fin n → Fin n) (u v : Fin n) (C X S T : Finset (Fin n)) (tag : Fin n) (P : ℕ) (xl : ℕ → Fin n → ℕ) : Prop where
  SC : S ⊆ C
  uS : u ∉ S
  vS : v ∉ S
  Sc : S.card ≤ 2
  SX : S ⊆ X
  tagC : tag ∈ C
  tagu : tag ≠ u
  tagS : tag ∉ S
  tagv : tag = v → S = ∅ ∧ T = ∅
  tagX : tag ≠ v → tag ∈ X
  T1 : ∀ x ∈ T, x = tag
  ord : ∀ x ∈ S, tag ∈ T ∨ tag = p x
  lab : ∀ t, 0 < t → 4 * t < P → xl t u = 0 ∧ Set.InjOn (xl t) (insert u S : Finset (Fin n)) ∧
      ∀ x ∈ S, xl t x = P + t ∨ (tag ∈ T ∧ xl t x + t = P)
  par : ∀ x ∈ C, x ≠ v → x ≠ u → x ∉ S → x ∉ T → p x ∈ S → ∀ t, xl t (p x) = P + t
  bal : ∀ t, 0 < t → 4 * t < P → ∀ φ : Fin n → ℕ, φ v = P → (tag ≠ v → φ tag = t) → (∀ x ∈ insert u S, φ x = xl t x) →
      ∑ x ∈ insert u S ∪ T, ({len s(φ x, φ (p x))} : Multiset ℕ) = {P} + ∑ x ∈ S, {φ x} + ∑ x ∈ T, {φ x}

theorem PortData.extend {p : Fin n → Fin n} {u v : Fin n} {C X S T : Finset (Fin n)} {tag : Fin n} {P : ℕ} {xl : ℕ → Fin n → ℕ}
    (h : PortData p u v C X S T tag P xl) {F : Finset (Fin n)} (hF : ∀ y ∈ F, p y ∉ S) : PortData p u v (C ∪ F) X S T tag P xl :=
  { h with
    SC := h.SC.trans subset_union_left
    tagC := mem_union_left _ h.tagC
    par := fun x hx a b c d e => (mem_union.1 hx).elim (fun h1 => h.par x h1 a b c d e) fun h1 => absurd e (hF x h1) }

set_option maxHeartbeats 1000000 in
theorem exists_port_data {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v)
    (u : Fin n) (huv : u ≠ v) (C X : Finset (Fin n)) (hv : v ∈ C) (hcl : ∀ x, T₀.p x ∈ C)
    (hwX : T₀.p u ∈ X) (hzX : T₀.p (T₀.p u) ∈ X)
    (hcase : T₀.p u = v ∨ T₀.p (T₀.p u) ≠ v ∨ (∃ x ∈ C, x ∈ X ∧ x ≠ u ∧ T₀.p x = T₀.p u) ∨
      ((∀ x ∈ C, T₀.p x = T₀.p u → x = u) ∧
        ∃ x y₀, y₀ ∈ C ∧ x ∈ X ∧ y₀ ∈ X ∧ x ≠ v ∧ y₀ ≠ v ∧ T₀.p x = u ∧ T₀.p y₀ = x)) (P : ℕ) :
    ∃ (S T : Finset (Fin n)) (tag : Fin n) (xl : ℕ → Fin n → ℕ), PortData T₀.p u v C X S T tag P xl := by
  classical
  obtain ⟨κ, hκ, hκp⟩ := exists_key T₀
  have nep : ∀ x, x ≠ v → T₀.p x ≠ x := fun x hx e => by
    have := hκp x hx; rw [e] at this; omega
  have nepp : ∀ x, x ≠ v → T₀.p x ≠ v → T₀.p (T₀.p x) ≠ x := fun x hx hx' e => by
    have h1 := hκp x hx
    have h2 := hκp _ hx'
    rw [e] at h2; omega
  by_cases hA : T₀.p u = v
  · -- adjacent anchors
    refine ⟨∅, ∅, v, fun _ _ => 0, ⟨empty_subset _, not_mem_empty _, not_mem_empty _, by simp, empty_subset _, hv, huv.symm, not_mem_empty _,
      fun _ => ⟨rfl, rfl⟩, fun e => absurd rfl e, by simp, by simp, fun t _ _ => ⟨rfl, by simp, by simp⟩, by simp, fun t _ _ φ f1 _ f3 => ?_⟩⟩
    have f4 : φ u = 0 := f3 u (mem_insert_self _ _)
    simp only [LawfulSingleton.insert_empty_eq, union_empty, sum_singleton, sum_empty, add_zero]
    rw [hA, f1, f4, len_mk]; congr 1; omega
  have hw_u : T₀.p u ≠ u := nep u huv
  have hz_u : T₀.p (T₀.p u) ≠ u := nepp u huv hA
  have hz_w : T₀.p (T₀.p u) ≠ T₀.p u := nep _ hA
  have hS1 : ∀ x ∈ ({T₀.p u} : Finset (Fin n)), x = T₀.p u := fun x hx => mem_singleton.1 hx
  by_cases hB : T₀.p (T₀.p u) ≠ v
  · -- distance at least three
    refine ⟨{T₀.p u}, ∅, T₀.p (T₀.p u), fun t x => if x = u then 0 else P + t, ⟨singleton_subset_iff.2 (hcl u),
      fun e => hw_u (mem_singleton.1 e).symm, fun e => hA (mem_singleton.1 e).symm, by simp, singleton_subset_iff.2 hwX,
      hcl _, hz_u, fun e => hz_w (mem_singleton.1 e), fun e => absurd e hB, fun _ => hzX, by simp,
      fun x hx => Or.inr (by rw [hS1 x hx]), fun t h1 h2 => ⟨if_pos rfl, ?_, fun x hx => Or.inl ?_⟩, fun x _ hxv _ _ _ hp t => ?_,
      fun t h1 h2 φ f1 f2 f3 => ?_⟩⟩
    · intro x hx z hz e
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
      simp only at e
      rcases hx with hx | hx <;> rcases hz with hz | hz
      · rw [hx, hz]
      · rw [if_pos hx, if_neg (by rw [hz]; exact hw_u)] at e; omega
      · rw [if_neg (by rw [hx]; exact hw_u), if_pos hz] at e; omega
      · rw [hx, hz]
    · rw [hS1 x hx, if_neg hw_u]
    · rw [hS1 _ hp, if_neg hw_u]
    · have e1 : φ u = 0 := (f3 u (mem_insert_self _ _)).trans (if_pos rfl)
      have e2 : φ (T₀.p u) = P + t :=
        (f3 _ (mem_insert_of_mem (mem_singleton_self _))).trans (if_neg hw_u)
      have e3 := f2 hB
      rw [union_empty, sum_insert (fun e => hw_u (mem_singleton.1 e).symm), sum_singleton,
        sum_singleton, sum_empty, add_zero, e1, e2, e3, len_mk, len_mk, add_comm]
      congr 2 <;> omega
  rw [not_not] at hB
  have hcase' := (hcase.resolve_left hA).resolve_left (not_not.2 hB)
  rcases hcase' with ⟨x, hxC, hxX, hxu, hpx⟩ | ⟨hbw, x, y₀, hyC, hxX, hyX, hxv, hyv, hpx, hpy⟩
  · -- distance two, `x` a third neighbour of the middle vertex
    have hxv : x ≠ v := fun e => by rw [e, T₀.top] at hpx; exact hA hpx.symm
    have hxw : x ≠ T₀.p u := fun e => nep x hxv (hpx.trans e.symm)
    refine ⟨{T₀.p u}, {x}, x, fun t z => if z = u then 0 else P + t, ⟨singleton_subset_iff.2 (hcl u),
      fun e => hw_u (mem_singleton.1 e).symm, fun e => hA (mem_singleton.1 e).symm, by simp, singleton_subset_iff.2 hwX,
      hxC, hxu, fun e => hxw (mem_singleton.1 e), fun e => absurd e hxv, fun _ => hxX, by simp,
      fun _ _ => Or.inl (mem_singleton_self _), fun t h1 h2 => ⟨if_pos rfl, ?_, fun z hz => Or.inl ?_⟩, fun z _ _ _ _ _ hp t => ?_,
      fun t h1 h2 φ f1 f2 f3 => ?_⟩⟩
    · intro x hx z hz e
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
      simp only at e
      rcases hx with hx | hx <;> rcases hz with hz | hz
      · rw [hx, hz]
      · rw [if_pos hx, if_neg (by rw [hz]; exact hw_u)] at e; omega
      · rw [if_neg (by rw [hx]; exact hw_u), if_pos hz] at e; omega
      · rw [hx, hz]
    · rw [hS1 z hz, if_neg hw_u]
    · rw [hS1 _ hp, if_neg hw_u]
    · have e1 : φ u = 0 := (f3 u (mem_insert_self _ _)).trans (if_pos rfl)
      have e2 : φ (T₀.p u) = P + t :=
        (f3 _ (mem_insert_of_mem (mem_singleton_self _))).trans (if_neg hw_u)
      have e3 := f2 hxv
      rw [sum_union, sum_insert (fun e => hw_u (mem_singleton.1 e).symm)]
      · simp only [sum_singleton]
        rw [hpx, hB, e1, e2, e3, f1, len_mk, len_mk, len_mk,
          show 0 - (P + t) + (P + t - 0) = P + t by omega, show P + t - P + (P - (P + t)) = t by omega,
          show t - (P + t) + (P + t - t) = P by omega]
        abel
      · rw [disjoint_singleton_right, mem_insert, mem_singleton, not_or]; exact ⟨hxu, hxw⟩
  · -- distance two, bare middle vertex, arm `u, x, y₀`
    have hxC : x ∈ C := hpy ▸ hcl y₀
    have hxu : x ≠ u := fun e => nep x hxv (by rw [hpx, e])
    have hyx : y₀ ≠ x := fun e => nep y₀ hyv (hpy.trans e.symm)
    have hyu : y₀ ≠ u := fun e => nepp y₀ hyv (by rw [hpy]; exact hxv) (by rw [hpy, hpx, e])
    have hxw : x ≠ T₀.p u := fun e => hz_u (by rw [← e, hpx])
    have hyw : y₀ ≠ T₀.p u := fun e => hxv (by rw [← hpy, e, hB])
    have mS : ∀ z, z ∈ ({T₀.p u, x} : Finset (Fin n)) ↔ z = T₀.p u ∨ z = x := fun z => by simp
    refine ⟨{T₀.p u, x}, {y₀}, y₀, fun t z => if z = u then 0 else if z = x then P + t else P - t,
      ⟨fun z hz => by rcases (mS z).1 hz with e | e <;> rw [e]; exacts [hcl u, hxC],
      fun e => by rcases (mS u).1 e with e | e; exacts [hw_u e.symm, hxu e.symm],
      fun e => by rcases (mS v).1 e with e | e; exacts [hA e.symm, hxv e.symm], card_le_two,
      fun z hz => by rcases (mS z).1 hz with e | e <;> rw [e]; exacts [hwX, hxX],
      hyC, hyu, fun e => by rcases (mS y₀).1 e with e | e; exacts [hyw e, hyx e],
      fun e => absurd e hyv, fun _ => hyX, by simp,
      fun _ _ => Or.inl (mem_singleton_self _), fun t h1 h2 => ⟨if_pos rfl, ?_, fun z hz => ?_⟩, fun z hzC _ hzu _ _ hp t => ?_,
      fun t h1 h2 φ f1 f2 f3 => ?_⟩⟩
    · intro a ha b hb e
      rw [mem_coe, mem_insert, mS] at ha hb
      simp only at e
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at e ⊢ <;>
        simp only [if_true, if_neg hw_u, if_neg hxu, if_neg hxw.symm] at e <;> omega
    · rcases (mS z).1 hz with e | e
      · refine Or.inr ⟨mem_singleton_self _, ?_⟩
        rw [e, if_neg hw_u, if_neg hxw.symm]; omega
      · left; simp [e, hxu]
    · rcases (mS _).1 hp with e | e
      · exact absurd (hbw z hzC e) hzu
      · simp [e, hxu]
    · have e1 : φ u = 0 := (f3 u (mem_insert_self _ _)).trans (if_pos rfl)
      have e2 : φ (T₀.p u) = P - t := by
        rw [f3 _ (mem_insert_of_mem ((mS _).2 (Or.inl rfl)))]
        rw [if_neg hw_u, if_neg hxw.symm]
      have e4 : φ x = P + t := by
        rw [f3 _ (mem_insert_of_mem ((mS _).2 (Or.inr rfl)))]
        simp [hxu]
      have e3 := f2 hyv
      rw [sum_union, sum_insert, sum_pair hxw.symm, sum_pair hxw.symm]
      · simp only [sum_singleton]
        rw [hpy, hpx, hB, e1, e2, e3, e4, f1, len_mk, len_mk, len_mk, len_mk,
          show 0 - (P - t) + (P - t - 0) = P - t by omega, show P - t - P + (P - (P - t)) = t by omega,
          show P + t - 0 + (0 - (P + t)) = P + t by omega, show t - (P + t) + (P + t - t) = P by omega]
        abel
      · rw [mS, not_or]; exact ⟨hw_u.symm, hxu.symm⟩
      · rw [disjoint_singleton_right, mem_insert, mS, not_or, not_or]; exact ⟨hyu, hyw, hyx⟩

end LargeTrees.ManyLeaves
