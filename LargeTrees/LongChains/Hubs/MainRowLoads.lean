import LargeTrees.LongChains.Hubs.ColouringForLoads
import LargeTrees.LongChains.Hubs.TiltedLinks
import LargeTrees.LongChains.Rows.FixedLinks
import LargeTrees.LongChains.Stage.HubCapacities

/-!
# Class 4: loads of the main rows with hub links

`gb ρ i = some a`: the variable is a child of the big hub `a`; `fx ρ i = some e`: child of a small hub with the label `e`. `Bulk.strip`: rows in which children of big hubs (centres of gadgets) have no label request. `Bulk.lm`: load of these rows with the links to
small hubs, `Bulk.bu`: load of the bundles. `Hbs.kl`: a child of a hub may be tilted away from its hub (kind `4` or `5`).
`Bulk.ndH`: nodes of the rows with these links. **`hub_load`**: together they stay below the loads of `Z.ph` with the nodes `Z.ndH`, up to `p₀/2` at the lengths.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Place LargeTrees.Completion
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Children of big hubs lose their label request. -/
def Bulk.strip (Z : Bulk R J₀ E₀ St) {Kh : ℕ} (gb : R → J₀ → Option (Fin Kh)) : Bulk R J₀ E₀ St where
  D ρ := ⟨fun i => if (gb ρ i).isSome then none else (Z.D ρ).cla i, (Z.D ρ).ed, (Z.D ρ).an⟩
  β := Z.β
  h := Z.h
  κ := Z.κ

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
theorem strip_ok {Z : Bulk R J₀ E₀ St} {Kh : ℕ} {gb : R → J₀ → Option (Fin Kh)} (ok : Z.Ok) : (Z.strip gb).Ok where
  c2 ρ i := by
    show (if (gb ρ i).isSome then none else (Z.D ρ).cla i) ≠ some 2
    split_ifs
    · simp
    · exact ok.c2 ρ i
  h1 := ok.h1
  k2 := ok.k2
  ed := ok.ed
  an := ok.an

/-- Label of the hub of a link. -/
def lLk {Kh : ℕ} (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) (ρ : R) (i : J₀) : ℤ := (fx ρ i).elim ((gb ρ i).elim 0 eHub) id

/-- Type of the end of a link, read in the same mirror. -/
def bLk {Kh : ℕ} (β : R → J₀ → Bool) (T : ℕ) (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) (ρ : R) (i : J₀) : Bool := if lLk gb eHub fx ρ i < T then !β ρ i else β ρ i

/-- **Hub links of the rows.** `oN`: bound for a negative label of a big hub; `kl`: a child of a hub is untilted or tilted away from the hub. -/
structure Hbs {Kh : ℕ} (oN : ℕ) (Z : Bulk R J₀ E₀ St) (u b T H : ℕ) (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) : Prop where
  top : ∀ a, (T + 20*(u*b) ≤ eHub a ∧ eHub a + 4 ≤ H) ∨ (-(oN:ℤ) ≤ eHub a ∧ eHub a < T)
  rng : ∀ ρ i e, fx ρ i = some e → (T + 20*(u*b) ≤ e ∧ e + 4 ≤ H) ∨ (0 ≤ e ∧ e < T)
  one : ∀ ρ i a, gb ρ i = some a → fx ρ i = none
  lab : ∀ ρ i a, gb ρ i = some a → (Z.D ρ).cla i = some 1
  kl : ∀ ρ i, ((∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) → Z.κ ρ i = 0 ∨ Z.κ ρ i = if bLk Z.β T gb eHub fx ρ i then 4 else 5

/-- Pairs (row, variable) with a hub link. -/
abbrev HLk {Kh : ℕ} (gb : R → J₀ → Option (Fin Kh)) (fx : R → J₀ → Option ℤ) : Type := {p : R × J₀ // (∃ e, fx p.1 p.2 = some e) ∨ ∃ a, gb p.1 p.2 = some a}

theorem sum_sub {α : Type} [Fintype α] (Q : α → Prop) [Fintype {a // Q a}] (f : α → ℝ) (h : ∀ a, ¬ Q a → f a = 0) : ∑ a, f a = ∑ a : {a // Q a}, f a := by
  rw [← Finset.sum_subtype (univ.filter Q) (fun x => by simp) f]
  exact (sum_filter_of_ne fun a _ hne => by_contra fun hq => hne (h a hq)).symm

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] in
theorem con_slot {H : ℕ} {X : Type} {fx : R → J₀ → Option ℤ} {ρ : R} {i : J₀} {ω : J₀ ⊕ X → Fin H} {x : Fin 4 × Fin H} (h : (conR fx X ρ i).slot ω = some x) :
    ∃ e, fx ρ i = some e ∧ x.1 = 3 ∧ (((ω (.inl i)).1:ℤ) - e).natAbs = x.2.1 := by
  unfold conR at h
  rcases h1 : fx ρ i with _ | e
  · rw [h1] at h; simp [Rq.slot] at h
  · rw [h1] at h
    unfold Rq.slot at h; dsimp only [Option.elim] at h
    split_ifs at h with h2
    have e2 := Option.some.inj h
    subst e2
    exact ⟨e, rfl, rfl, rfl⟩

section
variable {H u b T m q L Kh oN : ℕ} {θ Bw ω : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ}
  (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w) {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

/-- Load by the links to small hubs. -/
def Bulk.lk (Z : Bulk R J₀ E₀ St) (L m : ℕ) (θ : ℝ) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (fx : R → J₀ → Option ℤ) (z : Fin 4 × Fin H) : ℝ :=
  ∑ ρ, ∑ i, pr (Z.row hu hb hH hw L m θ Zs F ρ) fun ω => (conR fx (St × SV q L) ρ i).slot ω = some z

/-- Load of the bundles. -/
def Bulk.bu (Z : Bulk R J₀ E₀ St) (L m : ℕ) (θ : ℝ) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (gb : R → J₀ → Option (Fin Kh)) (p : Fin Kh × Fin H) : ℝ :=
  ∑ ρ, ∑ i, pr (Z.row hu hb hH hw L m θ Zs F ρ) fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2

/-- Load of the rows with links to small hubs. -/
def Bulk.lm (Z : Bulk R J₀ E₀ St) (hL : 0 < L) (m : ℕ) (θ : ℝ) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (gb : R → J₀ → Option (Fin Kh)) (fx : R → J₀ → Option ℤ) (z : Fin 4 × Fin H) : ℝ :=
  (Z.strip gb).load hu hb hH hw hL m θ Zs F z + Z.lk hu hb hH hw L m θ Zs F fx z

omit [Fintype E₀] in
theorem bu_nn (p : Fin Kh × Fin H) : 0 ≤ Z.bu hu hb hH hw L m θ Zs F gb p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _
theorem lm_nn (hL : 0 < L) (z : Fin 4 × Fin H) : 0 ≤ Z.lm hu hb hH hw hL m θ Zs F gb fx z := add_nonneg (load_nn' hu hb hH hw hL _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _)

variable (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w Bw ω)
include ok h0 h1 hs

omit [Fintype R] [Fintype E₀] in
theorem bu_eq (ρ : R) (i : J₀) (a : Fin Kh) (y : Fin H) : pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some a ∧ ω (.inl i) = y) = if gb ρ i = some a then den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i) y else 0 := by
  split_ifs with h
  · exact (congrArg _ (funext fun ω => congrArg ch (propext (and_iff_right h)))).trans ((rowL_main _ _ fun ω => ω i = y).trans (bk_den hu hb hH hw ok h0 h1 hs ρ i y))
  · exact (congrArg _ (funext fun ω => ch_not fun h2 => h h2.1)).trans (constant _ 0)

omit ok h0 h1 hs in
theorem den_out {x : ℕ} (hx : ¬ (T ≤ x ∧ x < T + 20*u*b)) (κ : ℕ) (β : Bool) : den (20*u) m θ w b T κ β x = 0 := by unfold den; exact if_neg hx

/-- Links of one variable at the length `d`. -/
def lnT (Z : Bulk R J₀ E₀ St) (L m : ℕ) (θ : ℝ) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) (d : Fin H) (ρ : R) (i : J₀) : ℝ :=
  pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => (conR fx (St × SV q L) ρ i).slot ω = some (3, d)) +
    ∑ p : Fin Kh × Fin H, if hubDist (eHub p.1) p.2 = d.1 then pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2) else 0

omit [Fintype E₀] in
omit ok h0 h1 hs in
theorem lnT_sum (d : Fin H) : Z.lk hu hb hH hw L m θ Zs F fx (3, d) + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, d) = ∑ ρ, ∑ i, lnT hu hb hH hw Z L m θ Zs F gb eHub fx d ρ i := by
  have h2 : blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, d) = ∑ ρ, ∑ i, ∑ p : Fin Kh × Fin H, if hubDist (eHub p.1) p.2 = d.1 then pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2) else 0 := by
    unfold blS; rw [if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_pos rfl]
    refine Eq.trans (sum_congr rfl fun p _ => ?_) (sum_comm.trans (sum_congr rfl fun ρ _ => sum_comm))
    split_ifs with h
    · rfl
    · simp
  rw [h2]; unfold Bulk.lk lnT
  rw [← sum_add_distrib]; exact sum_congr rfl fun ρ _ => sum_add_distrib.symm

/-- Label of the hub of a link; a label below the window is read in the mirror `x ↦ H-1-x`. -/
def eLk (H T : ℕ) (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) (ρ : R) (i : J₀) : ℕ :=
  if lLk gb eHub fx ρ i < T then ((H:ℤ) - 1 - lLk gb eHub fx ρ i).toNat else (lLk gb eHub fx ρ i).toNat

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] ok h0 h1 hs in
theorem eLk_or {β : R → J₀ → Bool} {ρ : R} {i : J₀} {e : ℤ} (he : lLk gb eHub fx ρ i = e) (hH' : 20*(u*b) + 2*T = H) (h : (T + 20*(u*b) ≤ e ∧ e + 4 ≤ H) ∨ (-(oN:ℤ) ≤ e ∧ e < T)) :
    (T + 20*(u*b) ≤ e ∧ e + 4 ≤ H ∧ ((eLk H T gb eHub fx ρ i : ℕ) : ℤ) = e ∧ bLk β T gb eHub fx ρ i = β ρ i) ∨
    (-(oN:ℤ) ≤ e ∧ e < T ∧ ((eLk H T gb eHub fx ρ i : ℕ) : ℤ) = H - 1 - e ∧ bLk β T gb eHub fx ρ i = !β ρ i) := by
  have ub0 : (0:ℤ) ≤ ((u*b : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold eLk bLk; rw [he]
  rcases h with h | h
  · rw [if_neg (by omega), if_neg (by omega)]; exact .inl ⟨h.1, h.2, by omega, rfl⟩
  · rw [if_pos h.2, if_pos h.2]; exact .inr ⟨h.1, h.2, by omega, rfl⟩

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
omit ok h0 h1 hs in
theorem eLk_big (hH' : 20*(u*b) + 2*T = H) (hb' : Hbs oN Z u b T H gb eHub fx) {ρ : R} {i : J₀} {a : Fin Kh} (ha : gb ρ i = some a) :
    (T + 20*(u*b) ≤ eHub a ∧ eHub a + 4 ≤ H ∧ ((eLk H T gb eHub fx ρ i : ℕ) : ℤ) = eHub a ∧ bLk Z.β T gb eHub fx ρ i = Z.β ρ i) ∨
    (-(oN:ℤ) ≤ eHub a ∧ eHub a < T ∧ ((eLk H T gb eHub fx ρ i : ℕ) : ℤ) = H - 1 - eHub a ∧ bLk Z.β T gb eHub fx ρ i = !Z.β ρ i) :=
  eLk_or (by unfold lLk; rw [hb'.one ρ i a ha, ha]; rfl) hH' (hb'.top a)

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
omit ok h0 h1 hs in
theorem eLk_fx (hH' : 20*(u*b) + 2*T = H) (hb' : Hbs oN Z u b T H gb eHub fx) {ρ : R} {i : J₀} {e : ℤ} (he : fx ρ i = some e) :
    (T + 20*(u*b) ≤ e ∧ e + 4 ≤ H ∧ ((eLk H T gb eHub fx ρ i : ℕ) : ℤ) = e ∧ bLk Z.β T gb eHub fx ρ i = Z.β ρ i) ∨
    (0 ≤ e ∧ e < T ∧ ((eLk H T gb eHub fx ρ i : ℕ) : ℤ) = H - 1 - e ∧ bLk Z.β T gb eHub fx ρ i = !Z.β ρ i) :=
  (eLk_or (oN := 0) (by unfold lLk; rw [he]; rfl) hH' ((hb'.rng ρ i e he).imp id fun h => ⟨by simpa using h.1, h.2⟩)).imp id fun h => ⟨by simpa using h.1, h.2⟩

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
omit ok h0 h1 hs in
/-- Labels of the hubs of links, read in the mirror; a negative label gives one above `H`. -/
theorem eLk_rng (hH' : 20*(u*b) + 2*T = H) (hb' : Hbs oN Z u b T H gb eHub fx) {ρ : R} {i : J₀} (h : (∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) : T + 20*(u*b) ≤ eLk H T gb eHub fx ρ i ∧ eLk H T gb eHub fx ρ i < H + oN := by
  rcases h with ⟨e, h⟩ | ⟨a, h⟩
  · rcases eLk_fx hH' hb' h with h1 | h1 <;> omega
  · rcases eLk_big hH' hb' h with h1 | h1 <;> omega

omit ok h0 h1 hs in
/-- **Mirror.** The labels `y` and `H-1-y` have the same density for opposite types. -/
theorem den_flip {N : ℕ} (hN : 0 < N) (hb : 0 < b) (hH : N*b + 2*T = H) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w Bw ω) (κ : ℕ) (β : Bool) {x y : ℕ} (h : x + y + 1 = H) : den N m θ w b T κ β y = den N m θ w b T κ (!β) x := by
  by_cases hx : T ≤ x ∧ x < T + N*b
  · have hj : (x-T)/b < N := (Nat.div_lt_iff_lt_mul hb).2 (by omega)
    have hr : (x-T)%b < b := Nat.mod_lt _ hb
    have e1 : x = T + ((x-T)/b*b + (x-T)%b) := by have := Nat.div_add_mod' (x-T) b; omega
    have h2 := (den_mirror hN hb hH h0 h1 hs κ β hj hr).1
    rw [← e1, show H-1-x = y by omega] at h2
    rw [h2]; conv_rhs => rw [e1]
    exact (den_at hb κ (!β) hj hr).symm
  · unfold den; rw [if_neg hx, if_neg (by omega)]

omit [Fintype R] [Fintype E₀] in
theorem lnT_le (hb' : Hbs oN Z u b T H gb eHub fx) (d : Fin H) (ρ : R) (i : J₀) (h : (∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) :
    lnT hu hb hH hw Z L m θ Zs F gb eHub fx d ρ i ≤ if (eLk H T gb eHub fx ρ i - d.1) + d.1 = eLk H T gb eHub fx ρ i ∧ eLk H T gb eHub fx ρ i - d.1 < T + 20*u*b then den (20*u) m θ w b T (Z.κ ρ i) (bLk Z.β T gb eHub fx ρ i) (eLk H T gb eHub fx ρ i - d.1) else 0 := by
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have dn (β : Bool) (x : ℕ) : 0 ≤ den (20*u) m θ w b T (Z.κ ρ i) β x := den_nn hw (by omega) hb h0 h1 hs (ok.k2 ρ i).1 _ _
  have win := row_win (q := q) (L := L) (Zs := Zs) (F := F) hu hb hH hw ok h0 h1 hs ρ (.inl i)
  rcases h1' : fx ρ i with _ | e
  · -- big hub
    obtain ⟨a, ha⟩ : ∃ a, gb ρ i = some a := h.resolve_left fun ⟨e, he⟩ => by rw [h1'] at he; cases he
    have cs := eLk_big (by omega) hb' ha
    obtain ⟨E, hE⟩ : ∃ E, E = eLk H T gb eHub fx ρ i := ⟨_, rfl⟩
    obtain ⟨β', hβ⟩ : ∃ β', β' = bLk Z.β T gb eHub fx ρ i := ⟨_, rfl⟩
    rw [← hE, ← hβ] at cs ⊢
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = if eHub a < T then H - 1 - (E - d.1) else E - d.1 := ⟨_, rfl⟩
    have d2 := d.2
    unfold lnT
    rw [show pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => (conR fx (St × SV q L) ρ i).slot ω = some (3, d)) = 0 by unfold conR; rw [h1']; exact pr_no _ _, zero_add]
    have key (p : Fin Kh × Fin H) (h2 : (if hubDist (eHub p.1) p.2 = d.1 then pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2) else 0) ≠ 0) :
        p.1 = a ∧ p.2.1 = Y ∧ (E - d.1) + d.1 = E ∧ E - d.1 < T + 20*u*b ∧ (if hubDist (eHub p.1) p.2 = d.1 then pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2) else 0) = den (20*u) m θ w b T (Z.κ ρ i) β' (E - d.1) := by
      by_cases h3 : hubDist (eHub p.1) p.2 = d.1
      swap
      · exact absurd (if_neg h3) h2
      rw [if_pos h3, bu_eq hu hb hH hw ok h0 h1 hs] at h2 ⊢
      by_cases h4 : gb ρ i = some p.1
      swap
      · exact absurd (if_neg h4) h2
      rw [if_pos h4] at h2 ⊢
      have h5 : p.1 = a := Option.some.inj (h4.symm.trans ha)
      have h6 : T ≤ p.2.1 ∧ p.2.1 < T + 20*u*b := by_contra fun h7 => h2 (den_out h7 _ _)
      have h7 := p.2.2
      rw [h5] at h3; unfold hubDist at h3
      rcases cs with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
      · rw [if_neg (by omega)] at hY
        have h8 : E - d.1 = p.2.1 := by omega
        exact ⟨h5, by omega, by omega, by omega, by rw [c4, h8]⟩
      · rw [if_pos c2] at hY
        refine ⟨h5, by omega, by omega, by omega, ?_⟩
        rw [c4]; exact den_flip (by omega) hb hH h0 h1 hs _ _ (by omega)
    split_ifs with h2
    · have hx : Y < H := by rw [hY]; split_ifs <;> omega
      refine (sum_le_sum (g := fun p => if p = (a, ⟨Y, hx⟩) then den (20*u) m θ w b T (Z.κ ρ i) β' (E - d.1) else 0) fun p _ => ?_).trans (by rw [sum_ite_eq', if_pos (mem_univ _)])
      by_cases h3 : (if hubDist (eHub p.1) p.2 = d.1 then pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2) else 0) = 0
      · rw [h3]; dsimp only; split_ifs; exacts [dn _ _, le_rfl]
      · obtain ⟨g1, g2, -, -, g4⟩ := key p h3
        rw [g4]; dsimp only; rw [if_pos (Prod.ext g1 (Fin.ext g2))]
    · refine sum_nonpos fun p _ => not_lt.1 fun h3 => h2 ?_
      obtain ⟨-, -, g2, g3, -⟩ := key p h3.ne'
      exact ⟨g2, g3⟩
  · -- small hub
    have hg : gb ρ i = none := by
      rcases h2 : gb ρ i with _ | a
      · rfl
      · have := hb'.one ρ i a h2; rw [h1'] at this; cases this
    have cs := eLk_fx (by omega) hb' h1'
    obtain ⟨E, hE⟩ : ∃ E, E = eLk H T gb eHub fx ρ i := ⟨_, rfl⟩
    obtain ⟨β', hβ⟩ : ∃ β', β' = bLk Z.β T gb eHub fx ρ i := ⟨_, rfl⟩
    rw [← hE, ← hβ] at cs ⊢
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = if e < T then H - 1 - (E - d.1) else E - d.1 := ⟨_, rfl⟩
    have d2 := d.2
    unfold lnT
    rw [show (∑ p : Fin Kh × Fin H, if hubDist (eHub p.1) p.2 = d.1 then pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some p.1 ∧ ω (.inl i) = p.2) else 0) = 0 from sum_eq_zero fun p _ => by
      split_ifs
      · rw [bu_eq hu hb hH hw ok h0 h1 hs, hg, if_neg (by simp)]
      · rfl, add_zero]
    split_ifs with h2
    · have hx : Y < H := by rw [hY]; split_ifs <;> omega
      refine (pr_mono (Q' := fun ω => ω (.inl i) = ⟨Y, hx⟩ ∨ ¬ (T ≤ (ω (.inl i)).1 ∧ (ω (.inl i)).1 < T + 20*(u*b))) fun ω h3 => ?_).trans ((pr_or _ _).trans ?_)
      · obtain ⟨e', g1, -, g2⟩ := con_slot h3
        obtain rfl := Option.some.inj (h1'.symm.trans g1)
        by_cases g3 : T ≤ (ω (.inl i)).1 ∧ (ω (.inl i)).1 < T + 20*(u*b)
        · refine .inl (Fin.ext ?_)
          dsimp only at g2 ⊢
          rcases cs with cs | cs
          · rw [if_neg (by omega)] at hY; omega
          · rw [if_pos cs.2.1] at hY; omega
        · exact .inr g3
      · rw [win, add_zero]
        refine ((rowL_main _ _ fun ω => ω i = _).trans (bk_den hu hb hH hw ok h0 h1 hs ρ i _)).le.trans (le_of_eq ?_)
        rcases cs with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
        · rw [if_neg (by omega)] at hY; rw [c4]; exact congrArg (den (20*u) m θ w b T (Z.κ ρ i) (Z.β ρ i)) hY
        · rw [if_pos c2] at hY; rw [c4]; exact den_flip (by omega) hb hH h0 h1 hs _ _ (show E - d.1 + Y + 1 = H by omega)
    · refine (pr_mono fun ω h3 => ?_).trans win.le
      obtain ⟨e', g1, -, g2⟩ := con_slot h3
      obtain rfl := Option.some.inj (h1'.symm.trans g1)
      intro g3
      dsimp only at g2; rcases cs with cs | cs <;> omega

omit [Fintype R] [Fintype E₀] in
theorem lnT_no (d : Fin H) (ρ : R) (i : J₀) (h : ¬ ((∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a)) : lnT hu hb hH hw Z L m θ Zs F gb eHub fx d ρ i = 0 := by
  push_neg at h
  unfold lnT
  rw [sum_eq_zero fun p _ => ?_, add_zero]
  · exact (congrArg _ (funext fun ω => ch_not fun h2 => by obtain ⟨e, h3, -⟩ := con_slot h2; exact h.1 e h3)).trans (constant _ 0)
  · split_ifs
    · rw [bu_eq hu hb hH hw ok h0 h1 hs, if_neg (h.2 _)]
    · rfl

omit ok h0 h1 hs in
/-- The bundles replace the label requests of their variables. -/
theorem lab_load (hL : 0 < L) (hb' : Hbs oN Z u b T H gb eHub fx) {z : Fin 4 × Fin H} (hz : z.1 ≠ 3) : Z.lm hu hb hH hw hL m θ Zs F gb fx z + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z ≤ Z.load hu hb hH hw hL m θ Zs F z := by
  obtain ⟨c, x⟩ := z
  dsimp only at hz
  have h2 : Z.lk hu hb hH hw L m θ Zs F fx (c, x) = 0 := sum_eq_zero fun ρ _ => sum_eq_zero fun i _ =>
    (congrArg _ (funext fun ω => ch_not fun h3 => by obtain ⟨e, -, h4, -⟩ := con_slot h3; exact hz h4)).trans (constant _ 0)
  obtain ⟨ad, had⟩ : ∃ ad : R → J₀ → ℝ, ad = fun ρ i => if c = 1 then ∑ a, pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some a ∧ ω (.inl i) = x) else 0 := ⟨_, rfl⟩
  have h3 : blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (c, x) = ∑ ρ, ∑ i, ad ρ i := by
    unfold blS; rw [had]
    by_cases hc : c = 1
    · simp only [if_pos hc]
      exact sum_comm.trans (sum_congr rfl fun ρ _ => sum_comm)
    · simp only [if_neg hc, if_neg hz, sum_const_zero]
  unfold Bulk.lm
  rw [h2, h3, add_zero]
  unfold Bulk.load
  rw [← sum_add_distrib]
  refine sum_le_sum fun ρ _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun r => pr (Z.row hu hb hH hw L m θ Zs F ρ) fun ω => ((Z.D ρ).f hL r).slot ω = some (c, x)), add_right_comm, ← sum_add_distrib]
  refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun r _ => le_of_eq (by rcases r with e | ⟨s, r⟩ <;> rfl))
  show pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => (labQ (if (gb ρ i).isSome then none else (Z.D ρ).cla i) (.inl i)).slot ω = some (c, x)) + ad ρ i ≤ pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => (labQ ((Z.D ρ).cla i) (.inl i)).slot ω = some (c, x))
  rw [had]; dsimp only
  rcases hg : gb ρ i with _ | a
  · rw [if_neg (by simp)]
    refine (add_le_add le_rfl (le_of_eq ?_)).trans (add_zero _).le
    split_ifs
    · exact sum_eq_zero fun a _ => (congrArg _ (funext fun ω => ch_not fun h4 => by cases h4.1)).trans (constant _ 0)
    · rfl
  · rw [if_pos (by simp), hb'.lab ρ i a hg]
    refine (add_le_add (pr_no _ _).le le_rfl).trans ((zero_add _).le.trans ?_)
    split_ifs with hc
    · subst hc
      refine (le_of_eq ?_ : _ ≤ pr (Z.row hu hb hH hw L m θ Zs F ρ) fun ω => ω (.inl i) = x).trans (pr_mono fun ω h4 => by rw [← h4]; rfl)
      refine (sum_eq_single a (fun a' _ h4 => ?_) fun h4 => absurd (mem_univ _) h4).trans (congrArg _ (funext fun ω => propext (and_iff_right rfl)))
      exact (congrArg _ (funext fun ω => ch_not fun h5 => h4 (Option.some.inj h5.1).symm)).trans (constant _ 0)
    · exact pr_nn _
end

theorem ph_load {H u b T m q L : ℕ} {θ : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w) {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} (hL : 0 < L)
    {Hd : Type} [Fintype Hd] {i₀ i₁ : J₀} {e₀ : E₀} (z : Fin 4 × Fin H) : Z.load hu hb hH hw hL m θ Zs F z ≤ (Z.ph Hd i₀ i₁ e₀).load hu hb hH hw hL m θ Zs F z := by
  unfold Bulk.load; rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _)

section
variable {H u b T m q L Kh oN : ℕ} {θ Bw ω X₀ X₁ p₀ : ℝ} {Z : Bulk R J₀ E₀ St} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} {P₁ : Law (Fin (20*(u*b)))}
  {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

/-- Nodes of the rows with their hub links. -/
abbrev Bulk.ndH (Z : Bulk R J₀ E₀ St) (u b T m : ℕ) (θ X₀ X₁ : ℝ) (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) : ℕ → ℝ :=
  Z.hnd u b m θ X₀ X₁ (fun h : HLk gb fx => Z.κ h.1.1 h.1.2) fun h => bLk Z.β T gb eHub fx h.1.1 h.1.2

omit [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] in
theorem Hbs.k3 (hb' : Hbs oN Z u b T H gb eHub fx) (h : HLk gb fx) : Z.κ h.1.1 h.1.2 = 0 ∨ Z.κ h.1.1 h.1.2 = 4 ∨ Z.κ h.1.1 h.1.2 = 5 := by
  rcases hb'.kl _ _ h.2 with g | g
  · exact .inl g
  · rw [g]; split_ifs <;> simp

/-- **Loads with hubs.** -/
theorem hub_load (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L)
    (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw (20*u) X₀ X₁) (hTo : T + oN ≤ 3*b) (hb' : Hbs oN Z u b T H gb eHub fx) (i₀ i₁ : J₀) (e₀ : E₀)
    (z1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a) (z2 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) (z3 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a)
    (few : Fintype.card (HLk gb fx) * ((4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b) ≤ 1/100) (err : Fintype.card (HLk gb fx) * plE (20*u) m X₀ X₁ Bw ω / b ≤ p₀/2) :
    (∀ z : Fin 4 × Fin H, z.1 ≠ 3 → Z.lm hu hb hH hw hL m θ Zs F gb fx z + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z ≤ (Z.ph (HLk gb fx) i₀ i₁ e₀).load hu hb hH hw hL m θ Zs F z) ∧
    (∀ d : Fin H, 1 ≤ d.1 → d.1 < 20*(u*b) → Z.lm hu hb hH hw hL m θ Zs F gb fx (3, d) + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, d) ≤ lenU (Z.ph (HLk gb fx) i₀ i₁ e₀) (Z.ndH u b T m θ X₀ X₁ gb eHub fx) u b q L m θ (baseW (20*u) X₀ X₁) P₁ Zs F d + p₀/2) ∧
    (∀ d : Fin H, 20*(u*b) < d.1 → Z.lm hu hb hH hw hL m θ Zs F gb fx (3, d) + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, d) ≤ p₀/2) ∧
    ∀ z : Fin 4 × Fin H, blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z ≤ 1/100 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have eT (h : HLk gb fx) : T + 20*u*b ≤ eLk H T gb eHub fx h.1.1 h.1.2 ∧ eLk H T gb eHub fx h.1.1 h.1.2 ≤ T + 20*u*b + 3*b := by
    have := eLk_rng (by omega) hb' h.2; omega
  -- sums over the links
  have toH (f : R → J₀ → ℝ) (hf : ∀ ρ i, ¬ ((∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) → f ρ i = 0) : ∑ ρ, ∑ i, f ρ i = ∑ h : HLk gb fx, f h.1.1 h.1.2 := by
    rw [← Fintype.sum_prod_type (f := fun p : R × J₀ => f p.1 p.2)]
    exact sum_sub (fun p : R × J₀ => (∃ e, fx p.1 p.2 = some e) ∨ ∃ a, gb p.1 p.2 = some a) (fun p => f p.1 p.2) fun p hp => hf p.1 p.2 hp
  have lnk (d : Fin H) : Z.lk hu hb hH hw L m θ Zs F fx (3, d) + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (3, d) ≤ itp b (fun D => (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b) d + p₀/2 := by
    rw [lnT_sum, toH _ fun ρ i h => lnT_no hu hb hH hw ok h0 h1 hs d ρ i h, itp_fsum]
    refine (sum_le_sum (g := fun h : HLk gb fx => itp b (pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2)) d / b + plE (20*u) m X₀ X₁ Bw ω / b) fun h _ => (lnT_le hu hb hH hw ok h0 h1 hs hb' d h.1.1 h.1.2 h.2).trans ?_).trans ?_
    · dsimp only; rw [← add_div]
      split_ifs with h2
      · exact pl_up h0 h1 hs hw (by omega) x0 x1 hW hb (hb'.k3 h) _ (eT h) h2.1 h2.2
      · have p0 := fun D => pl_nn h0 h1 hs hw (ok.k2 h.1.1 h.1.2).1 (bLk Z.β T gb eHub fx h.1.1 h.1.2) D
        exact div_nonneg (add_nonneg (itp_ge hb (p0 _) (p0 _)) (plE_nn h0 hs x0 x1 hW)) b0.le
    · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc]; linarith
  refine ⟨fun z hz => (lab_load hu hb hH hw hL hb' hz).trans (ph_load hu hb hH hw hL z), fun d d1 d2 => ?_, fun d hd => ?_, fun z => ?_⟩
  · -- short and long lengths
    have h2 : (Z.strip gb).load hu hb hH hw hL m θ Zs F (3, d) ≤ itp b (Z.mnod m θ (baseW (20*u) X₀ X₁) u b) d + 2*Fintype.card Z.Ed/b^2 + itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) :=
      bk_len (Z := Z.strip gb) hu hb hH hw (strip_ok ok) h0 h1 hs hL z1 z2 z3 d1 d2.le
    have h3 := lnk d
    unfold Bulk.lm lenU
    rw [ph_An, ph_Ed, show (Z.ph (HLk gb fx) i₀ i₁ e₀).anod m θ (baseW (20*u) X₀ X₁) u b = Z.anod m θ (baseW (20*u) X₀ X₁) u b from funext fun D => ph_anod D,
      show Z.ndH u b T m θ X₀ X₁ gb eHub fx = fun D => Z.mnod m θ (baseW (20*u) X₀ X₁) u b D + (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b from rfl, itp_add]
    have h4 : 2*(Fintype.card Z.Ed : ℝ)/b^2 ≤ 2*((Fintype.card Z.Ed + Fintype.card (HLk gb fx) : ℕ) : ℝ)/b^2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_add_right _ _)) zero_le_two) (by positivity)
    linarith
  · -- lengths above the window
    have h2 : (Z.strip gb).load hu hb hH hw hL m θ Zs F (3, d) = 0 := bk_far hu hb hH hw hL (strip_ok ok) h0 h1 hs hd
    have h3 := lnk d
    have h4 : 20*u ≤ d.1/b := (Nat.le_div_iff_mul_le hb).2 (by omega)
    have h6 : ∀ D, 20*u ≤ D → (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b ≤ 0 := fun D hD => by
      rw [sum_eq_zero fun h _ => pl_far hD, zero_div]
    have h5 := itp_leC (d := d.1) hb (g := fun D => (∑ h : HLk gb fx, pl (20*u) m θ X₀ X₁ (Z.κ h.1.1 h.1.2) (bLk Z.β T gb eHub fx h.1.1 h.1.2) D) / b) (h6 _ h4) (h6 _ (h4.trans (Nat.le_succ _)))
    unfold Bulk.lm; rw [h2, zero_add]; linarith
  · -- load of the bundles alone
    obtain ⟨M, hM⟩ : ∃ M, M = (4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b := ⟨_, rfl⟩
    rw [← hM] at few
    have dM (ρ : R) (i : J₀) (β : Bool) (x : ℕ) : den (20*u) m θ (baseW (20*u) X₀ X₁) b T (Z.κ ρ i) β x ≤ M := by rw [hM]; exact den_le hu hb hw h0 h1 hs hW (ok.k2 ρ i) β x
    have M0 : 0 ≤ M := by
      have B0 : 0 ≤ Bw := (hs.nn 0).trans (hs.le 0)
      have o0 := hs.om0 h0
      rw [hM]; positivity
    have sumH (f : R → J₀ → ℝ) (hf : ∀ ρ i, ¬ ((∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) → f ρ i = 0) (hf' : ∀ ρ i, ((∃ e, fx ρ i = some e) ∨ ∃ a, gb ρ i = some a) → f ρ i ≤ M) : ∑ ρ, ∑ i, f ρ i ≤ 1/100 := by
      rw [toH f hf]
      refine (sum_le_sum fun h _ => hf' h.1.1 h.1.2 h.2).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]; exact few
    obtain ⟨c, x⟩ := z
    by_cases h3 : c = 3
    · subst h3
      have lk0 : 0 ≤ Z.lk hu hb hH hw L m θ Zs F fx (3, x) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _
      refine (le_add_of_nonneg_left lk0).trans ?_
      rw [lnT_sum]
      refine sumH _ (fun ρ i h => lnT_no hu hb hH hw ok h0 h1 hs x ρ i h) fun ρ i h => (lnT_le hu hb hH hw ok h0 h1 hs hb' x ρ i h).trans ?_
      split_ifs; exacts [dM _ _ _ _, M0]
    by_cases h4 : c = 1
    · subst h4
      have h5 : blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (1, x) = ∑ ρ, ∑ i, ∑ a, pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => gb ρ i = some a ∧ ω (.inl i) = x) := by
        unfold blS; rw [if_pos rfl]; exact sum_comm.trans (sum_congr rfl fun ρ _ => sum_comm)
      rw [h5]
      refine sumH _ (fun ρ i h => sum_eq_zero fun a _ => ?_) fun ρ i _ => ?_
      · rw [bu_eq hu hb hH hw ok h0 h1 hs]; exact if_neg fun h6 => h (.inr ⟨a, h6⟩)
      · simp only [bu_eq hu hb hH hw ok h0 h1 hs]
        rcases h6 : gb ρ i with _ | a
        · simpa using M0
        · refine (le_of_eq ?_).trans (dM ρ i (Z.β ρ i) x)
          rw [sum_eq_single a (fun a' _ h7 => if_neg fun h8 => h7 (Option.some.inj h8).symm) fun h7 => absurd (mem_univ _) h7, if_pos rfl]
    · unfold blS; rw [if_neg h4, if_neg h3]; norm_num
end
end LargeTrees.LongChains
