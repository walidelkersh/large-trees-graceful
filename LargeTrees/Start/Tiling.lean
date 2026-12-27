import LargeTrees.Start.LongestLengths
import LargeTrees.Start.PeriodicPattern

/-!
# Exact periodic coverage

`exists_tiling`: the copies of `cyc` and single edges in a reserved class of labels cover every residue mod `W` exactly once,
with labels that stay distinct under all shifts. Three further classes of labels stay free.
-/

noncomputable section

namespace LargeTrees.Start
open Finset Function LargeTrees.Place
open scoped Classical

namespace Shape
variable {V : Type} [Fintype V] [DecidableEq V] {P : Shape V} {q : ℕ}

/-- Digit that separates the classes of labels on the left (`true`) and on the right. -/
def dig (K : ℕ) (s : Bool) (x : ℕ) : ℕ := if s then x%K else x/K%K

theorem dig_add {K : ℕ} (hK : 0 < K) (s : Bool) (x j : ℕ) : dig K s (x + K*(K*j)) = dig K s x := by
  unfold dig
  split
  · rw [Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_div_left _ _ hK, Nat.add_mul_mod_self_left]

theorem dig_enc (o β : Bool) (z : ℕ) : P.bs β ≤ dig P.K (decide (β = o)) (P.enc o β z) ∧
    dig P.K (decide (β = o)) (P.enc o β z) < P.bs β + P.l β := by
  have h1 := P.bs_le β
  have h2 := P.l0 β
  unfold dig enc
  by_cases h : β = o
  · rw [if_pos (decide_eq_true h), if_pos h, (encL_mod h2 (by omega)).1]
    have := Nat.mod_lt z h2; omega
  · rw [if_neg (by simpa using h), if_neg h, (encR_mod P.K0).2, (encL_mod h2 (by omega)).1]
    have := Nat.mod_lt (z/P.K) h2; omega

/-- Orientation, placed vertices, positions. -/
abbrev Tile (V : Type) := Bool × Finset V × (V → ℕ)

/-- Side of a vertex: `true` is the left side. -/
def side (P : Shape V) (τ : Tile V) (v : V) : Bool := decide (P.cl v = τ.1)

/-- Tiles whose shifts have distinct labels and cover every deficit exactly once. -/
structure Tiling (P : Shape V) (q : ℕ) (T : Finset (Tile V)) : Prop where
  lab : ∀ τ ∈ T, ∀ τ' ∈ T, ∀ v ∈ τ.2.1, ∀ v' ∈ τ'.2.1, P.side τ v = P.side τ' v' → ∀ k k',
    τ.2.2 v + k*P.st q (P.cl v) = τ'.2.2 v' + k'*P.st q (P.cl v') → τ = τ' ∧ v = v'
  len : ∀ τ ∈ T, ∀ τ' ∈ T, ∀ e ∈ P.Ed, ∀ e' ∈ P.Ed, e.1 ∈ τ.2.1 → e.2 ∈ τ.2.1 → e'.1 ∈ τ'.2.1 → e'.2 ∈ τ'.2.1 →
    (τ.2.2 e.1 + τ.2.2 e.2) % P.W q = (τ'.2.2 e'.1 + τ'.2.2 e'.2) % P.W q → τ = τ' ∧ e = e'
  cov : ∀ d < P.W q, ∃ τ ∈ T, ∃ e ∈ P.Ed, e.1 ∈ τ.2.1 ∧ e.2 ∈ τ.2.1 ∧ (τ.2.2 e.1 + τ.2.2 e.2) % P.W q = d
  act : ∀ τ ∈ T, τ.2.1 = univ ∨ ∃ e ∈ P.Ed, τ.2.1 = {e.1, e.2}
  free : ∀ τ ∈ T, ∀ v ∈ τ.2.1, dig P.K (P.side τ v) (τ.2.2 v) + 1 = P.K ∨
    dig P.K (P.side τ v) (τ.2.2 v) + 4 < P.K

/-- Label of the single edge number `t` for the deficit `h`. -/
def xt (K h t : ℕ) : ℕ := (h%(K*K) + K - (h+1)%K)%(K*K) + K*(K*t)

theorem xt_dig {K h t W : ℕ} (hK : 2 ≤ K) (hW : K*K ∣ W) (hx : xt K h t ≤ h + W) :
    dig K true (xt K h t) + 1 = K ∧ dig K false (h + W - xt K h t) + 1 = K := by
  obtain ⟨w, rfl⟩ := hW
  have hK0 : 0 < K := by omega
  have hKK : 0 < K*K := Nat.mul_pos hK0 hK0
  have a1 := Nat.mod_lt h hKK
  have a2 := Nat.mod_lt (h+1) hK0
  have a3 : h%(K*K)%K = h%K := Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)
  have a4 : K ≤ K*K := Nat.le_mul_of_pos_left _ hK0
  obtain ⟨r, hr⟩ : ∃ r, r = (h+1)%K := ⟨_, rfl⟩
  have a5 : (h%(K*K) + K - r) % K = K - 1 := by
    have b1 : (h%(K*K) + K - r + r) % K = h%K := by
      rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, a3]
    have b2 : (h + 1) % K = r := hr.symm
    generalize h%(K*K) + K - r = s at b1 ⊢
    have b3 : s + 1 ≡ 0 [MOD K] := by
      refine Nat.ModEq.add_right_cancel' r ?_
      show (s + 1 + r) % K = (0 + r) % K
      rw [show s + 1 + r = s + r + 1 by ring, Nat.add_mod, b1, ← Nat.add_mod, b2, zero_add,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero b3
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · rw [h0, mul_zero] at hu; omega
      · exact h0
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u-1, by omega⟩
    have h4 : s = K*u' + (K-1) := by rw [Nat.mul_add, mul_one] at hu; omega
    rw [h4, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  constructor
  · show xt K h t % K + 1 = K
    unfold xt
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), ← hr, a5]; omega
  · show (h + K*K*w - xt K h t)/K%K + 1 = K
    obtain ⟨y, hy⟩ : ∃ y, y = h + K*K*w - xt K h t := ⟨_, rfl⟩
    have c1 : xt K h t + y = h + K*K*w := by omega
    have c2 : (h%(K*K) + K - r + y) % (K*K) = h%(K*K) := by
      have c3 := congrArg (· % (K*K)) c1
      simp only at c3
      unfold xt at c3
      rw [← hr, ← mul_assoc, Nat.add_mul_mod_self_left] at c3
      rw [show (h%(K*K) + K - r)%(K*K) + K*K*t + y = (h%(K*K) + K - r)%(K*K) + y + K*K*t by ring,
        Nat.add_mul_mod_self_left, Nat.mod_add_mod] at c3
      exact c3
    have c4 : (y + (K - r)) % (K*K) = 0 := by
      have c5 : (h%(K*K) + (y + (K-r))) % (K*K) = (h%(K*K) + 0) % (K*K) := by
        rw [show h%(K*K) + (y + (K-r)) = h%(K*K) + K - r + y by omega, c2, add_zero, Nat.mod_mod]
      exact (Nat.ModEq.add_left_cancel' _ c5 : y + (K-r) ≡ 0 [MOD K*K])
    rw [← hy]
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero c4
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · rw [h0, mul_zero] at hu; omega
      · exact h0
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u-1, by omega⟩
    have hy' : y = r + K*(K*u' + (K-1)) := by
      have : K*K*(u'+1) = K*(K*u' + (K-1)) + K := by
        have : K*(K*u' + (K-1)) + K = K*(K*u' + (K - 1 + 1)) := by ring
        rw [this, Nat.sub_add_cancel (by omega)]; ring
      omega
    rw [hy', Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt (by omega), zero_add, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem st_eq (β : Bool) : P.st q β = P.K*(P.K*(P.c β*q)) := by unfold st; ring

theorem tok_lab (hq : 0 < q) {o o' : Bool} {X X' : V → Fin (P.N q)} {v v' : V}
    (hs : decide (P.cl v = o) = decide (P.cl v' = o')) (hc : P.cl v = P.cl v') {k k' : ℕ}
    (h : P.pos o X v + k*P.st q (P.cl v) = P.pos o' X' v' + k'*P.st q (P.cl v')) :
    P.tok hq o X (.inl v) = P.tok hq o' X' (.inl v') := by
  simp only [tok, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq]
  refine ⟨hs, hc, ?_⟩
  have h1 := congrArg (· % P.st q (P.cl v)) h
  simp only at h1
  rw [Nat.add_mul_mod_self_right] at h1
  rw [h1, hc, Nat.add_mul_mod_self_right]

theorem exists_tiling (P : Shape V) : ∃ q, 0 < q ∧ ∃ T : Finset (Tile V), P.Tiling q T := by
  have hc1 := P.cpos true
  have hK0 := P.K0
  have hK2 : 5 ≤ P.K := by have := P.l_sum; have := P.l0 true; omega
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1/(4*(P.cc*(P.K*P.K))) := ⟨_, rfl⟩
  have hc' : (0:ℝ) < P.cc := by exact_mod_cast P.cc0
  have hK' : (0:ℝ) < P.K := by exact_mod_cast hK0
  obtain ⟨q₀, hq₀⟩ := cyc P (show 0 < ε by rw [hε]; positivity)
  obtain ⟨q, hqd⟩ : ∃ q, q = q₀ + 1 := ⟨_, rfl⟩
  have hq : 0 < q := by omega
  obtain ⟨M, h1, h2, h3⟩ := hq₀ q (by omega) hq
  refine ⟨q, hq, ?_⟩
  have W0 := P.W0 hq
  have hWK : P.K*P.K ∣ P.W q := ⟨P.cc*q, by unfold W; ring⟩
  -- uncovered residues
  let cv (z : (Bool × (V → Fin (P.N q))) × {e // e ∈ P.Ed}) : ℕ :=
    (P.pos z.1.1 z.1.2 z.2.1.1 + P.pos z.1.1 z.1.2 z.2.1.2) % P.W q
  let D := (M ×ˢ (univ : Finset {e // e ∈ P.Ed})).image cv
  let F := range (P.W q) \ D
  have tk {p p' : Bool × (V → Fin (P.N q))} (hp : p ∈ M) (hp' : p' ∈ M) {a a' : P.At}
      (h : P.tok hq p.1 p.2 a = P.tok hq p'.1 p'.2 a') : p = p' ∧ a = a' := by
    by_cases hpp : p = p'
    · subst hpp; exact ⟨rfl, h1 p hp h⟩
    · exact absurd h (h2 p hp p' hp' hpp a a')
  have ln {p p' : Bool × (V → Fin (P.N q))} (hp : p ∈ M) (hp' : p' ∈ M) {e e' : {e // e ∈ P.Ed}}
      (h : cv (p, e) = cv (p', e')) : p = p' ∧ e = e' := by
    have h4 := tk hp hp' (a:=.inr e) (a':=.inr e') (by
      simp only [tok, Sum.elim_inr, Sum.inr.injEq, Fin.mk.injEq]; exact h)
    exact ⟨h4.1, Sum.inr.inj h4.2⟩
  have hDc : D.card = M.card*P.Ed.card := by
    rw [card_image_of_injOn, card_product, card_univ, Fintype.card_coe]
    rintro ⟨p, e⟩ hz ⟨p', e'⟩ hz' h
    have h4 : p = p' ∧ e = e' := ln (mem_product.1 (mem_coe.1 hz)).1 (mem_product.1 (mem_coe.1 hz')).1 h
    rw [h4.1, h4.2]
  have hDs : D ⊆ range (P.W q) := fun d hd => by
    obtain ⟨z, _, rfl⟩ := mem_image.1 hd
    exact mem_range.2 (Nat.mod_lt _ W0)
  have hF : 4*F.card ≤ q := by
    have h4 : F.card + D.card = P.W q := by
      rw [card_sdiff_add_card_eq_card hDs, card_range]
    have h5 : (F.card : ℝ) + M.card*P.Ed.card = P.W q := by rw [hDc] at h4; exact_mod_cast h4
    have h6 : ε*P.W q = q/4 := by
      rw [hε]; unfold W; push_cast; field_simp; ring
    rw [h6] at h3
    have h7 : (4*F.card : ℝ) ≤ q := by linarith only [h3, h5]
    exact_mod_cast h7
  -- single edges
  let Kc (h : ℕ) : Finset (ℕ × ℕ) := (range (P.c true*q)).image fun t => (xt P.K h t, h + P.W q - xt P.K h t)
  have xlt (h t : ℕ) (ht : t < P.c true*q) : xt P.K h t < P.st q true := by
    rw [st_eq]
    have a1 := Nat.mod_lt (h%(P.K*P.K) + P.K - (h+1)%P.K) (Nat.mul_pos hK0 hK0)
    unfold xt
    calc _ < P.K*P.K + P.K*(P.K*t) := Nat.add_lt_add_right a1 _
      _ = P.K*(P.K*(t+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
  have xle (h t : ℕ) (ht : t < P.c true*q) : xt P.K h t ≤ h + P.W q :=
    (xlt h t ht).le.trans ((P.st_lt hq true).le.trans (Nat.le_add_left _ _))
  have hKc (h : ℕ) : (Kc h).card = P.c true*q := by
    rw [card_image_of_injective, card_range]
    intro t t' he
    have h4 := (Prod.ext_iff.1 he).1
    simp only [xt] at h4
    have h5 := Nat.eq_of_mul_eq_mul_left hK0 (Nat.add_left_cancel h4)
    exact Nat.eq_of_mul_eq_mul_left hK0 h5
  obtain ⟨g, hg1, hg2⟩ := greedy (fun u v : ℕ × ℕ => u.1 = v.1 ∨ u.2 ≡ v.2 [MOD P.st q false])
    (fun u v h => h.imp Eq.symm Nat.ModEq.symm) (1 + P.c true) F Kc (fun h _ => by
      rw [hKc]
      have h4 := card_filter_le F (· < h)
      calc _ ≤ (1 + P.c true)*F.card := Nat.mul_le_mul_left _ h4
        _ ≤ 2*P.c true*F.card := Nat.mul_le_mul_right _ (by omega)
        _ = P.c true*(2*F.card) := by ring
        _ < P.c true*q := Nat.mul_lt_mul_of_pos_left (by omega) hc1) fun h _ v => by
      have h4 : ((Kc h).filter fun u => u.1 = v.1 ∨ u.2 ≡ v.2 [MOD P.st q false]).card ≤ 1 + P.c true := by
        rw [filter_or]
        refine (card_union_le _ _).trans (add_le_add ?_ ?_)
        · refine card_le_one.2 fun u hu u' hu' => ?_
          obtain ⟨hu, e⟩ := mem_filter.1 hu
          obtain ⟨hu', e'⟩ := mem_filter.1 hu'
          obtain ⟨t, _, rfl⟩ := mem_image.1 hu
          obtain ⟨t', _, rfl⟩ := mem_image.1 hu'
          have h5 : xt P.K h t = xt P.K h t' := e.trans e'.symm
          rw [h5]
        · let S := (range (P.c true*q)).filter fun t => h + P.W q - xt P.K h t ≡ v.2 [MOD P.st q false]
          have h5 : (Kc h).filter (fun u => u.2 ≡ v.2 [MOD P.st q false]) ⊆
              S.image fun t => (xt P.K h t, h + P.W q - xt P.K h t) := by
            intro u hu
            obtain ⟨hu, e⟩ := mem_filter.1 hu
            obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
            exact mem_image.2 ⟨t, mem_filter.2 ⟨ht, e⟩, rfl⟩
          refine (card_le_card h5).trans (card_image_le.trans ?_)
          rw [← card_range (P.c true)]
          refine card_le_card_of_injOn (fun t => t/q) (fun t ht => ?_) fun t ht t' ht' he => ?_
          · have := mem_range.1 (mem_filter.1 (mem_coe.1 ht)).1
            exact mem_coe.2 (mem_range.2 ((Nat.div_lt_iff_lt_mul hq).2 this))
          · obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 ht)
            obtain ⟨b1, b2⟩ := mem_filter.1 (mem_coe.1 ht')
            have a3 := xle h t (mem_range.1 a1)
            have b3 := xle h t' (mem_range.1 b1)
            have c1 : xt P.K h t ≡ xt P.K h t' [MOD P.st q false] := by
              have c2 := (a2.trans b2.symm).add_right (xt P.K h t + xt P.K h t')
              rw [show h + P.W q - xt P.K h t + (xt P.K h t + xt P.K h t') = h + P.W q + xt P.K h t' by omega,
                show h + P.W q - xt P.K h t' + (xt P.K h t + xt P.K h t') = h + P.W q + xt P.K h t by omega] at c2
              exact (Nat.ModEq.add_left_cancel' _ c2).symm
            unfold xt at c1
            have c2 := Nat.ModEq.add_left_cancel' _ c1
            rw [st_eq] at c2
            have c3 := Nat.ModEq.mul_left_cancel' hK0.ne' (Nat.ModEq.mul_left_cancel' hK0.ne' c2)
            have c4 : t ≡ t' [MOD q] := c3.of_mul_left _
            have c5 : t/q = t'/q := he
            rw [← Nat.div_add_mod t q, ← Nat.div_add_mod t' q, c5, show t%q = t'%q from c4]
      exact ⟨_, h4, fun a ha hb => mem_filter.2 ⟨ha, hb⟩⟩
  have gs (h : ℕ) (hh : h ∈ F) : (g h).1 + (g h).2 = h + P.W q ∧ (g h).1 < P.st q true ∧
      dig P.K true (g h).1 + 1 = P.K ∧ dig P.K false (g h).2 + 1 = P.K := by
    obtain ⟨t, ht, h4⟩ := mem_image.1 (hg1 h hh)
    rw [mem_range] at ht
    have h5 := xle h t ht
    rw [← h4]
    exact ⟨by show xt P.K h t + (h + P.W q - xt P.K h t) = _; omega, xlt h t ht,
      xt_dig (by omega) hWK h5⟩
  obtain ⟨e₀, he₀⟩ := P.ne
  have b0 := P.bip e₀ he₀
  have n0 := ends he₀
  let tM (p : Bool × (V → Fin (P.N q))) : Tile V := (p.1, univ, P.pos p.1 p.2)
  let tF (h : ℕ) : Tile V := (true, {e₀.1, e₀.2}, fun v => if v = e₀.1 then (g h).1 else (g h).2)
  have f1 (h : ℕ) : (tF h).2.2 e₀.1 = (g h).1 := if_pos rfl
  have f2 (h : ℕ) : (tF h).2.2 e₀.2 = (g h).2 := if_neg n0.symm
  have s1 (h : ℕ) : P.side (tF h) e₀.1 = true := decide_eq_true b0.1
  have s2 (h : ℕ) : P.side (tF h) e₀.2 = false := by
    refine decide_eq_false fun h4 => ?_
    rw [b0.2] at h4; exact Bool.noConfusion h4
  have oF {h : ℕ} {e : V × V} (he : e ∈ P.Ed) (h4 : e.1 ∈ (tF h).2.1) (h5 : e.2 ∈ (tF h).2.1) : e = e₀ := by
    have b1 := P.bip e he
    have h4 : e.1 = e₀.1 ∨ e.1 = e₀.2 := by simpa [tF] using h4
    have h5 : e.2 = e₀.1 ∨ e.2 = e₀.2 := by simpa [tF] using h5
    rcases h4 with h4 | h4
    · rcases h5 with h5 | h5
      · rw [h5, b0.1] at b1; exact Bool.noConfusion b1.2
      · exact Prod.ext h4 h5
    · rw [h4, b0.2] at b1; exact Bool.noConfusion b1.1
  -- digits of labels
  have dM (p : Bool × (V → Fin (P.N q))) (v : V) : P.bs (P.cl v) ≤ dig P.K (P.side (tM p) v) ((tM p).2.2 v) ∧
      dig P.K (P.side (tM p) v) ((tM p).2.2 v) < P.bs (P.cl v) + P.l (P.cl v) := dig_enc p.1 (P.cl v) _
  have dF {h : ℕ} (hh : h ∈ F) {v : V} (hv : v ∈ (tF h).2.1) :
      dig P.K (P.side (tF h) v) ((tF h).2.2 v) + 1 = P.K := by
    obtain ⟨_, _, h4, h5⟩ := gs h hh
    have h6 : v = e₀.1 ∨ v = e₀.2 := by simpa [tF] using hv
    rcases h6 with rfl | rfl
    · rw [s1, f1]; exact h4
    · rw [s2, f2]; exact h5
  have dsh (s : Bool) (x k : ℕ) (β : Bool) : dig P.K s (x + k*P.st q β) = dig P.K s x := by
    rw [st_eq, show k*(P.K*(P.K*(P.c β*q))) = P.K*(P.K*(k*(P.c β*q))) by ring]; exact dig_add hK0 _ _ _
  refine ⟨M.image tM ∪ F.image tF, ?_, ?_, ?_, ?_, ?_⟩
  · -- labels
    have mf {p : Bool × (V → Fin (P.N q))} {h : ℕ} (hh : h ∈ F) {v v' : V} (hv' : v' ∈ (tF h).2.1)
        (hs : P.side (tM p) v = P.side (tF h) v') {k k' : ℕ}
        (he : (tM p).2.2 v + k*P.st q (P.cl v) = (tF h).2.2 v' + k'*P.st q (P.cl v')) : False := by
      have h4 := congrArg (dig P.K (P.side (tM p) v)) he
      rw [dsh, dsh] at h4
      have h5 := dM p v
      have h6 := dF hh hv'
      rw [← hs, ← h4] at h6
      have h7 := P.bs_le (P.cl v)
      omega
    intro τ hτ τ' hτ' v hv v' hv' hs k k' he
    rcases mem_union.1 hτ with hτ | hτ <;> rcases mem_union.1 hτ' with hτ' | hτ' <;>
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hτ <;> obtain ⟨p', hp', rfl⟩ := mem_image.1 hτ'
    · by_cases hc : P.cl v = P.cl v'
      · obtain ⟨h4, h5⟩ := tk hp hp' (tok_lab hq hs hc he)
        exact ⟨by rw [h4], Sum.inl.inj h5⟩
      · exfalso
        have h4 := congrArg (dig P.K (P.side (tM p) v)) he
        rw [dsh, dsh] at h4
        have h5 := dM p v
        have h6 := dM p' v'
        rw [← hs, ← h4] at h6
        have h7 : P.bs true = 0 := rfl
        have h8 : P.bs false = P.l true := rfl
        rcases hb : P.cl v with _ | _ <;> rcases hb' : P.cl v' with _ | _
        · exact hc (hb.trans hb'.symm)
        · rw [hb] at h5; rw [hb'] at h6; omega
        · rw [hb] at h5; rw [hb'] at h6; omega
        · exact hc (hb.trans hb'.symm)
    · exact (mf hp' hv' hs he).elim
    · exact (mf hp hv hs.symm he.symm).elim
    · have h6 : v = e₀.1 ∨ v = e₀.2 := by simpa [tF] using hv
      have h6' : v' = e₀.1 ∨ v' = e₀.2 := by simpa [tF] using hv'
      by_cases hpp : p = p'
      · subst hpp
        refine ⟨rfl, ?_⟩
        rcases h6 with rfl | rfl <;> rcases h6' with rfl | rfl
        · rfl
        · rw [s1, s2] at hs; exact Bool.noConfusion hs
        · rw [s1, s2] at hs; exact Bool.noConfusion hs
        · rfl
      · exfalso
        have h7 := hg2 p hp p' hp' hpp
        rw [not_or] at h7
        rcases h6 with rfl | rfl <;> rcases h6' with rfl | rfl
        · rw [f1, f1, b0.1] at he
          have h8 := congrArg (· % P.st q true) he
          simp only at h8
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (gs p hp).2.1,
            Nat.mod_eq_of_lt (gs p' hp').2.1] at h8
          exact h7.1 h8
        · rw [s1, s2] at hs; exact Bool.noConfusion hs
        · rw [s1, s2] at hs; exact Bool.noConfusion hs
        · rw [f2, f2, b0.2] at he
          have h8 := congrArg (· % P.st q false) he
          simp only at h8
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h8
          exact h7.2 h8
  · -- deficits
    have rF {h : ℕ} (hh : h ∈ F) : ((tF h).2.2 e₀.1 + (tF h).2.2 e₀.2) % P.W q = h := by
      rw [f1, f2, (gs h hh).1, Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.1 (mem_sdiff.1 hh).1)]
    have mf {p : Bool × (V → Fin (P.N q))} (hp : p ∈ M) {h : ℕ} (hh : h ∈ F) {e e' : V × V} (he : e ∈ P.Ed)
        (he' : e' ∈ P.Ed) (h1 : e'.1 ∈ (tF h).2.1) (h2 : e'.2 ∈ (tF h).2.1)
        (hr : ((tM p).2.2 e.1 + (tM p).2.2 e.2) % P.W q = ((tF h).2.2 e'.1 + (tF h).2.2 e'.2) % P.W q) : False := by
      rw [oF he' h1 h2, rF hh] at hr
      refine (mem_sdiff.1 hh).2 (mem_image.2 ⟨(p, ⟨e, he⟩), mem_product.2 ⟨hp, mem_univ _⟩, hr⟩)
    intro τ hτ τ' hτ' e he e' he' a1 a2 a3 a4 hr
    rcases mem_union.1 hτ with hτ | hτ <;> rcases mem_union.1 hτ' with hτ' | hτ' <;>
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hτ <;> obtain ⟨p', hp', rfl⟩ := mem_image.1 hτ'
    · obtain ⟨h4, h5⟩ := ln hp hp' (e:=⟨e, he⟩) (e':=⟨e', he'⟩) hr
      exact ⟨by rw [h4], congrArg Subtype.val h5⟩
    · exact (mf hp hp' he he' a3 a4 hr).elim
    · exact (mf hp' hp he' he a1 a2 hr.symm).elim
    · rw [oF he a1 a2, oF he' a3 a4, rF hp, rF hp'] at hr
      exact ⟨by rw [hr], (oF he a1 a2).trans (oF he' a3 a4).symm⟩
  · -- coverage
    intro d hd
    by_cases h4 : d ∈ D
    · obtain ⟨⟨p, e⟩, hz, rfl⟩ := mem_image.1 h4
      exact ⟨tM p, mem_union_left _ (mem_image_of_mem _ (mem_product.1 hz).1), e.1, e.2, mem_univ _, mem_univ _, rfl⟩
    · have h5 : d ∈ F := mem_sdiff.2 ⟨mem_range.2 hd, h4⟩
      refine ⟨tF d, mem_union_right _ (mem_image_of_mem _ h5), e₀, he₀, by simp [tF], by simp [tF], ?_⟩
      rw [f1, f2, (gs d h5).1, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · intro τ hτ
    rcases mem_union.1 hτ with hτ | hτ <;> obtain ⟨p, hp, rfl⟩ := mem_image.1 hτ
    · exact Or.inl rfl
    · exact Or.inr ⟨e₀, he₀, rfl⟩
  · intro τ hτ v hv
    rcases mem_union.1 hτ with hτ | hτ <;> obtain ⟨p, hp, rfl⟩ := mem_image.1 hτ
    · right
      have h4 := dM p v
      have h5 := P.l_sum
      have h7 : P.bs true = 0 := rfl
      have h8 : P.bs false = P.l true := rfl
      have h9 := P.l0 false
      rcases hb : P.cl v with _ | _ <;> rw [hb] at h4 <;> omega
    · exact Or.inl (dF hp hv)

end Shape
end LargeTrees.Start
