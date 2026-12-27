import LargeTrees.Rows.KeepJobs

/-!
# Real objects for the places of a template
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function Template
open scoped Classical

/-- Injection whose image of `F` contains a prescribed set. -/
theorem alloc {A S : Type} [DecidableEq S] [Nonempty S] {X F : Finset A} {P core : Finset S} (hF : F ⊆ X) (hcP : core ⊆ P)
    (h1 : core.card ≤ F.card) (h2 : X.card ≤ P.card) : ∃ f : A → S, Set.InjOn f X ∧ (∀ x ∈ X, f x ∈ P) ∧ core ⊆ F.image f := by
  obtain ⟨F', hF', hc⟩ := exists_subset_card_eq h1
  have h3 : (X \ F').card ≤ (P \ core).card := by
    rw [card_sdiff (hF'.trans hF), card_sdiff hcP, hc]; omega
  obtain ⟨P', hP', hc'⟩ := exists_subset_card_eq h3
  let g₁ : F' ≃ core := Finset.equivOfCardEq hc
  let g₂ : (X \ F' : Finset A) ≃ P' := Finset.equivOfCardEq hc'.symm
  let f : A → S := fun x => if h : x ∈ F' then (g₁ ⟨x, h⟩).1 else if h : x ∈ X \ F' then (g₂ ⟨x, h⟩).1 else Classical.arbitrary S
  have f1 (x) (h : x ∈ F') : f x = (g₁ ⟨x, h⟩).1 := dif_pos h
  have f2 (x) (h : x ∈ X \ F') : f x = (g₂ ⟨x, h⟩).1 := by
    show dite _ _ _ = _
    rw [dif_neg (mem_sdiff.1 h).2, dif_pos h]
  have m1 (x) (h : x ∈ F') : f x ∈ core := by rw [f1 x h]; exact (g₁ ⟨x, h⟩).2
  have m2 (x) (h : x ∈ X \ F') : f x ∈ P \ core := by rw [f2 x h]; exact hP' (g₂ ⟨x, h⟩).2
  refine ⟨f, fun x hx y hy h => ?_, fun x hx => ?_, fun s hs => ?_⟩
  · by_cases hx' : x ∈ F' <;> by_cases hy' : y ∈ F'
    · rw [f1 x hx', f1 y hy'] at h
      exact congrArg Subtype.val (g₁.injective (Subtype.ext h))
    · exact absurd (h ▸ m1 x hx') (mem_sdiff.1 (m2 y (mem_sdiff.2 ⟨hy, hy'⟩))).2
    · exact absurd (h.symm ▸ m1 y hy') (mem_sdiff.1 (m2 x (mem_sdiff.2 ⟨hx, hx'⟩))).2
    · rw [f2 x (mem_sdiff.2 ⟨hx, hx'⟩), f2 y (mem_sdiff.2 ⟨hy, hy'⟩)] at h
      exact congrArg Subtype.val (g₂.injective (Subtype.ext h))
  · by_cases hx' : x ∈ F'
    · exact hcP (m1 x hx')
    · exact (mem_sdiff.1 (m2 x (mem_sdiff.2 ⟨hx, hx'⟩))).1
  · refine mem_image.2 ⟨(g₁.symm ⟨s, hs⟩).1, hF' (g₁.symm ⟨s, hs⟩).2, ?_⟩
    rw [f1 _ (g₁.symm ⟨s, hs⟩).2]
    simp

/-- Row type through a class. -/
def ty (j : Cls) : Bool × Bool := if j.1 = 1 then (false, j.2) else (j.2, false)
theorem ty_self : ∀ j : Cls, entry (ty j) j.1 = j := by decide
section
variable {S : Type} [DecidableEq S] {O : Obj S} {n r q : ℕ} {Sl : Finset (Slot n (r+q))} {Ω : Finset (Ob n (r+q))} {t : Slot n (r+q) → Finset (Ob n (r+q))}

/-- Places: objects of the template, and companions of the slots. -/
abbrev Ix (n k : ℕ) := Ob n k ⊕ (Cls × Slot n k × Fin 3)

def ixs (Sl : Finset (Slot n (r+q))) (Ω : Finset (Ob n (r+q))) : Finset (Ix n (r+q)) := Ω.disjSum ((univ : Finset Cls) ×ˢ Sl ×ˢ (univ : Finset (Fin 3)))

theorem card_ixs {M : ℕ} (h1 : Sl.card ≤ M) (h2 : Ω.card ≤ M) : (ixs Sl Ω).card ≤ 19 * M := by
  rw [ixs, card_disjSum, card_product, card_product]
  have h3 : (univ : Finset Cls).card = 6 := rfl
  have h4 : (univ : Finset (Fin 3)).card = 3 := rfl
  rw [h3, h4]; omega

theorem ix_inl {v : Ob n (r+q)} : (.inl v : Ix n (r+q)) ∈ ixs Sl Ω ↔ v ∈ Ω := by simp [ixs]
theorem ix_inr {j : Cls} {s : Slot n (r+q)} {p : Fin 3} : (.inr (j, s, p) : Ix n (r+q)) ∈ ixs Sl Ω ↔ s ∈ Sl := by simp [ixs]

/-- A choice of objects for all places. -/
structure Asg (O : Obj S) (Sl : Finset (Slot n (r+q))) (Ω : Finset (Ob n (r+q))) (P core : Finset S) (f : Cls → Ix n (r+q) → S) : Prop where
  inj : ∀ k, Set.InjOn (f k) (ixs Sl Ω)
  mem : ∀ k, ∀ x ∈ ixs Sl Ω, f k x ∈ O.grp P k
  core : ∀ k, O.grp core k ⊆ (flex r q).image fun b => f k (.inl (.inl b))

theorem Asg.exists [Nonempty S] (hΩ : ∀ w, .inl w ∈ Ω) {P core : Finset S} (hcP : core ⊆ P) (h1 : ∀ k, (O.grp core k).card ≤ q)
    (h2 : ∀ k, (ixs Sl Ω).card ≤ (O.grp P k).card) : ∃ f, Asg (r:=r) (q:=q) O Sl Ω P core f := by
  have h3 : (flex r q).card = q := by
    have : flex r q = univ.map (Fin.natAddEmb r) := by
      ext i
      simp only [flex, mem_filter, mem_univ, true_and, mem_map, Fin.natAddEmb_apply]
      exact ⟨fun h => ⟨⟨i.val - r, by omega⟩, Fin.ext (by simp; omega)⟩, by rintro ⟨a, rfl⟩; simp⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have h4 (k : Cls) := alloc (X:=ixs Sl Ω) (F:=(flex r q).image fun b => (.inl (.inl b) : Ix n (r+q))) (P:=O.grp P k) (core:=O.grp core k)
    (fun x hx => by obtain ⟨b, _, rfl⟩ := mem_image.1 hx; exact ix_inl.2 (hΩ b)) (filter_subset_filter _ hcP)
    (by rw [card_image_of_injective _ fun a b h => Sum.inl_injective (Sum.inl_injective h), h3]; exact h1 k) (h2 k)
  choose f a b c using h4
  exact ⟨f, a, b, fun k x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (c k hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    exact mem_image.2 ⟨b, hb, rfl⟩⟩

variable {P core : Finset S} {f : Cls → Ix n (r+q) → S}

theorem Asg.cls (h : Asg O Sl Ω P core f) {k : Cls} {x : Ix n (r+q)} (hx : x ∈ ixs Sl Ω) : O.cls (f k x) = k := (mem_filter.1 (h.mem k x hx)).2
theorem Asg.sub (h : Asg O Sl Ω P core f) {k : Cls} {x : Ix n (r+q)} (hx : x ∈ ixs Sl Ω) : f k x ∈ P := (mem_filter.1 (h.mem k x hx)).1
theorem Asg.eq (h : Asg O Sl Ω P core f) {k k' : Cls} {x x' : Ix n (r+q)} (hx : x ∈ ixs Sl Ω) (hx' : x' ∈ ixs Sl Ω) (he : f k x = f k' x') :
    k = k' ∧ x = x' := by
  have h1 : k = k' := (h.cls hx).symm.trans ((congrArg O.cls he).trans (h.cls hx'))
  subst h1
  exact ⟨rfl, h.inj k hx hx' he⟩

/-- Companions of a slot. -/
def cmp (f : Cls → Ix n (r+q) → S) (j : Cls) (s : Slot n (r+q)) : Finset S :=
  (univ.filter fun p : Fin 3 => p ≠ j.1).image fun p => f (entry (ty j) p) (.inr (j, s, p))

/-- Object of a job in part `p`. -/
def plc (f : Cls → Ix n (r+q) → S) (T : Jb Sl t) (p : Fin 3) : S :=
  if p = T.1.1.1 then f T.1.1 (.inl T.1.2.2) else f (entry (ty T.1.1) p) (.inr (T.1.1, T.1.2.1, p))

theorem Asg.cmp_sub (h : Asg O Sl Ω P core f) {j : Cls} {s : Slot n (r+q)} (hs : s ∈ Sl) : cmp f j s ⊆ P := fun x hx => by
  obtain ⟨p, _, rfl⟩ := mem_image.1 hx
  exact h.sub (ix_inr.2 hs)

theorem Asg.cmp_disj (h : Asg O Sl Ω P core f) : ∀ x ∈ (univ : Finset Cls) ×ˢ Sl, ∀ y ∈ (univ : Finset Cls) ×ˢ Sl, x ≠ y →
    Disjoint (cmp f x.1 x.2) (cmp f y.1 y.2) := fun x hx y hy hne => disjoint_left.2 fun s h1 h2 => by
  obtain ⟨p, _, rfl⟩ := mem_image.1 h1
  obtain ⟨p', _, h3⟩ := mem_image.1 h2
  have h4 := (h.eq (ix_inr.2 (mem_product.1 hy).2) (ix_inr.2 (mem_product.1 hx).2) h3).2
  have h5 := Sum.inr_injective h4
  exact hne (Prod.ext (congrArg (fun z => z.1) h5).symm (congrArg (fun z => z.2.1) h5).symm)

theorem Asg.cmp_ob (h : Asg O Sl Ω P core f) {j k : Cls} {s : Slot n (r+q)} (hs : s ∈ Sl) {v : Ob n (r+q)} (hv : v ∈ Ω) : f k (.inl v) ∉ cmp f j s := fun h1 => by
  obtain ⟨p, _, h3⟩ := mem_image.1 h1
  exact absurd (h.eq (ix_inr.2 hs) (ix_inl.2 hv) h3).2 (by simp)

variable (ht : ∀ s ∈ Sl, t s ⊆ Ω)
include ht

theorem Asg.plc_cls (h : Asg O Sl Ω P core f) (T : Jb Sl t) (p : Fin 3) : O.cls (plc f T p) = entry (ty T.1.1) p := by
  unfold plc
  split
  · next h1 => rw [h.cls (ix_inl.2 (ht _ T.2.1 T.2.2)), h1, ty_self]
  · exact h.cls (ix_inr.2 T.2.1)

theorem Asg.plc_mem (h : Asg O Sl Ω P core f) (T : Jb Sl t) (p : Fin 3) : plc f T p ∈ P := by
  unfold plc
  split
  · exact h.sub (ix_inl.2 (ht _ T.2.1 T.2.2))
  · exact h.sub (ix_inr.2 T.2.1)

omit ht in
theorem Asg.plc_sum (h : Asg O Sl Ω P core f) (T : Jb Sl t) :
    (cmp f T.1.1 T.1.2.1).val + {f T.1.1 (.inl T.1.2.2)} = ({plc f T 0} + {plc f T 1} + {plc f T 2} : Multiset S) := by
  rw [← Fin.sum_univ_three (fun p => ({plc f T p} : Multiset S)), cmp, image_val_sum, ← sum_filter_add_sum_filter_not univ (fun p : Fin 3 => p ≠ T.1.1.1)]
  · congr 1
    · exact sum_congr rfl fun p hp => by unfold plc; rw [if_neg (mem_filter.1 hp).2]
    · have h2 : (univ.filter fun p : Fin 3 => ¬ p ≠ T.1.1.1) = {T.1.1.1} := by ext p; simp
      rw [h2, sum_singleton]; unfold plc; rw [if_pos rfl]
  · intro p hp p' hp' he
    have h1 := (h.eq (ix_inr.2 T.2.1) (ix_inr.2 T.2.1) he).2
    exact congrArg (fun z => z.2.2) (Sum.inr_injective h1)

/-- An object serves few jobs. -/
theorem Asg.mult (h : Asg O Sl Ω P core f) (h3 : ∀ s, (t s).card ≤ 3) (h4 : ∀ v, (Sl.filter fun s => v ∈ t s).card ≤ 3) (p : Fin 3) (w : S) :
    (univ.filter fun T : Jb Sl t => plc f T p = w).card ≤ 6 := by
  have h5 : (univ.filter fun T : Jb Sl t => plc f T p = w ∧ p = T.1.1.1).card ≤ 3 := by
    rcases (univ.filter fun T : Jb Sl t => plc f T p = w ∧ p = T.1.1.1).eq_empty_or_nonempty with h6 | ⟨T₀, h6⟩
    · rw [h6]; exact Nat.zero_le _
    · obtain ⟨_, a1, a2⟩ := mem_filter.1 h6
      have h7 (T) (hT : T ∈ univ.filter fun T : Jb Sl t => plc f T p = w ∧ p = T.1.1.1) : T.1.1 = T₀.1.1 ∧ T.1.2.2 = T₀.1.2.2 := by
        obtain ⟨_, b1, b2⟩ := mem_filter.1 hT
        have h8 := b1.trans a1.symm
        unfold plc at h8
        rw [if_pos b2, if_pos a2] at h8
        have h9 := h.eq (ix_inl.2 (ht _ T.2.1 T.2.2)) (ix_inl.2 (ht _ T₀.2.1 T₀.2.2)) h8
        exact ⟨h9.1, Sum.inl_injective h9.2⟩
      refine (card_le_card_of_injOn (fun T => T.1.2.1) (fun T hT => ?_) fun T hT T' hT' he => ?_).trans (h4 T₀.1.2.2)
      · exact mem_coe.2 (mem_filter.2 ⟨T.2.1, (h7 T hT).2 ▸ T.2.2⟩)
      · exact Subtype.ext (Prod.ext ((h7 T hT).1.trans (h7 T' hT').1.symm) (Prod.ext he ((h7 T hT).2.trans (h7 T' hT').2.symm)))
  have h6 : (univ.filter fun T : Jb Sl t => plc f T p = w ∧ ¬ p = T.1.1.1).card ≤ 3 := by
    rcases (univ.filter fun T : Jb Sl t => plc f T p = w ∧ ¬ p = T.1.1.1).eq_empty_or_nonempty with h6 | ⟨T₀, h6⟩
    · rw [h6]; exact Nat.zero_le _
    · obtain ⟨_, a1, a2⟩ := mem_filter.1 h6
      have h7 (T) (hT : T ∈ univ.filter fun T : Jb Sl t => plc f T p = w ∧ ¬ p = T.1.1.1) : T.1.1 = T₀.1.1 ∧ T.1.2.1 = T₀.1.2.1 := by
        obtain ⟨_, b1, b2⟩ := mem_filter.1 hT
        have h8 := b1.trans a1.symm
        unfold plc at h8
        rw [if_neg b2, if_neg a2] at h8
        have h9 := Sum.inr_injective (h.eq (ix_inr.2 T.2.1) (ix_inr.2 T₀.2.1) h8).2
        exact ⟨congrArg (fun z => z.1) h9, congrArg (fun z => z.2.1) h9⟩
      refine (card_le_card_of_injOn (fun T => T.1.2.2) (fun T hT => ?_) fun T hT T' hT' he => ?_).trans (h3 T₀.1.2.1)
      · exact mem_coe.2 ((h7 T hT).2 ▸ T.2.2)
      · exact Subtype.ext (Prod.ext ((h7 T hT).1.trans (h7 T' hT').1.symm) (Prod.ext ((h7 T hT).2.trans (h7 T' hT').2.symm) he))
  have h7 := filter_card_add_filter_neg_card_eq_card (s:=univ.filter fun T : Jb Sl t => plc f T p = w) fun T => p = T.1.1.1
  rw [filter_filter, filter_filter] at h7
  omega

/-- Sums over jobs. -/
theorem Asg.sum_le (h : Asg O Sl Ω P core f) (h3 : ∀ s, (t s).card ≤ 3) (h4 : ∀ v, (Sl.filter fun s => v ∈ t s).card ≤ 3) (p : Fin 3) {F : S → ℝ}
    (hF : ∀ w, 0 ≤ F w) : ∑ T : Jb Sl t, F (plc f T p) ≤ 6 * ∑ w ∈ P, F w := by
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=P) (g:=fun T : Jb Sl t => plc f T p) fun T _ => h.plc_mem ht T p, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2], sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.mult ht h3 h4 p w) (hF w)

end

end LargeTrees.Rows
