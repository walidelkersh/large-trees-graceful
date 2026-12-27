import LargeTrees.Start.TileTree

/-!
# What the periodic start leaves free

`TileStart.spare`: spare vertices repair every missing length. `TileStart.free`: later tiles do not meet the start.
-/

noncomputable section

namespace LargeTrees.Start
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding Function LargeTrees.Place
open scoped Classical

variable {m : ℕ} {V Cx : Type} [Fintype V] [DecidableEq V] [Fintype Cx] [DecidableEq Cx]
  {G : SimpleGraph (Fin (m+1))} {S : Finset (Fin (m+1))} {fS : Fin (m+1) → Fin (m+1)} {P : Shape V}
  {t : ℕ} {T : Finset (Shape.Tile V)} {e₀ : V × V} {M N k₁ I₀ A J : ℕ} {z ℓ : ℕ → Fin (m+1)} {e : Cx → V → Fin (m+1)}
  {B F : Finset ℕ} {x X : ℕ → ℕ} {Is : Finset (Itm V)} {c : Itm V → Cx} {Y : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)}

/-- Spare vertex number `i, j`. -/
def spr (V : Type) (K N M i j : ℕ) : Itm V := .inr (.inr (K*(K*(N + 2*M + 1 + i) + (K-4)) + j))

omit [Fintype V] [DecidableEq V] in
theorem spr_inj {K i j i' j' : ℕ} (hj : j < K) (hj' : j' < K) (h : spr V K N M i j = spr V K N M i' j') : i = i' ∧ j = j' := by
  have h1 : K*(K*(N + 2*M + 1 + i) + (K-4)) + j = K*(K*(N + 2*M + 1 + i') + (K-4)) + j' := Sum.inr.inj (Sum.inr.inj h)
  have hK : 0 < K := by omega
  have h2 := congrArg (· % K) h1
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
  subst h2
  have h3 := Nat.eq_of_mul_eq_mul_left hK (Nat.add_right_cancel h1)
  have h4 := Nat.eq_of_mul_eq_mul_left hK (Nat.add_right_cancel h3)
  exact ⟨by omega, rfl⟩

omit [Fintype Cx] [DecidableEq Cx] in
theorem TileStart.spare (h : TileStart G S fS P t T e₀ M N k₁ I₀ z ℓ e F x X Is c Y f)
    (hI : Items P t T e₀ M N k₁ I₀ B F x X Is) (hK : P.K ∣ N) (hSN : ∀ y ∈ S, (fS y).val % P.K = P.K - 4)
    (hJ : N + max (2*N + 2*M + k₁*P.W t) (P.K*(P.K*(N + 2*M + 2 + I₀))) < J)
    (hKI : N + P.K*(P.K*(N + 2*M + 2 + I₀)) ≤ k₁*P.W t) {d : ℕ} (hd : d + (2*N + k₁*P.W t) ≤ m) (hd2 : J ≤ d) {i : ℕ}
    (hi : i < I₀) : ∃ j < P.K, ∃ y : Fin (m+1), 1 ≤ y.val ∧ y ∉ Y.image f ∧
      distLabel y (f (e (c (spr V P.K N M i j)) e₀.1)) = d := by
  have hK8 := K_ge P
  have hK0 : 0 < P.K := P.K0
  obtain ⟨h', hh'⟩ : ∃ h', h' = m - d := ⟨_, rfl⟩
  have hj : (h'+2) % P.K < P.K := Nat.mod_lt _ hK0
  obtain ⟨j, hj'⟩ : ∃ j, j = (h'+2) % P.K := ⟨_, rfl⟩
  rw [← hj'] at hj
  have h1 : spr V P.K N M i j ∈ Is := hI.spare i hi j hj
  obtain ⟨s, hs⟩ : ∃ s, s = P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4)) + j := ⟨_, rfl⟩
  have h2 : (f (e (c (spr V P.K N M i j)) e₀.1)).val = m - (N + s) := by
    rw [hs]; exact h.eqi _ h1 e₀.1 (mem_singleton_self _)
  have h3 : s ≤ P.K*(P.K*(N + 2*M + 2 + I₀)) := by
    have h4 : P.K*(P.K*(N + 2*M + 1 + i) + P.K) ≤ P.K*(P.K*(N + 2*M + 2 + I₀)) := by
      refine Nat.mul_le_mul_left _ ?_
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have h5 : P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4)) + P.K ≤ P.K*(P.K*(N + 2*M + 1 + i) + P.K) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨u, hu⟩ : ∃ u, u = h' - (N + s) := ⟨_, rfl⟩
  have huK : u % P.K = P.K - 2 := by
    obtain ⟨ν, hν⟩ := hK
    have h4 := Nat.div_add_mod (h'+2) P.K
    rw [← hj'] at h4
    generalize (h'+2)/P.K = v at h4
    have h5 : N + s = P.K*(ν + (P.K*(N + 2*M + 1 + i) + (P.K-4))) + j := by
      rw [hs, Nat.mul_add P.K ν, ← hν]; exact (Nat.add_assoc _ _ _).symm
    generalize ν + (P.K*(N + 2*M + 1 + i) + (P.K-4)) = r at h5
    have h6 : P.K*r < P.K*v := by omega
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_mul_lt_mul_left h6)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h4
    rw [show u = P.K*g + (P.K-2) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨j, hj, ⟨u, by omega⟩, ?_, fun h4 => ?_, ?_⟩
  · show 1 ≤ u
    refine Nat.pos_of_ne_zero fun h4 => ?_
    rw [h4, Nat.zero_mod] at huK; omega
  · obtain ⟨y, hy, he⟩ := mem_image.1 h4
    have he : (f y).val = u := congrArg Fin.val he
    rcases (h.mem y).1 hy with h5 | ⟨i', hi', rfl⟩ | ⟨g, hg, rfl⟩ | ⟨i', hi', v, hv, rfl⟩
    · rw [h.eqS y h5] at he
      have := hSN y h5; rw [he] at this; omega
    · rw [h.eqz i' hi'] at he
      unfold atd at he
      split at he <;> omega
    · have := h.eql g hg
      omega
    · rw [h.eqi i' hi' v hv] at he
      have h6 := (hI.bd i' hi' v hv).2
      have h7 := (hI.dg i' hi' v hv).1
      cases h8 : i'.sd P v
      · rw [h8] at he
        simp only [atd, Bool.false_eq_true, if_false] at he
        omega
      · rw [h8] at he h7
        simp only [atd, if_true] at he
        have h7 : i'.ps P t N X v % P.K ≠ P.K - 2 := h7
        rw [he] at h7; exact h7 huK
  · unfold distLabel
    rw [h2]
    show ((u : ℤ) - ((m - (N + s) : ℕ) : ℤ)).natAbs = d
    omega

omit [Fintype Cx] [DecidableEq Cx] in
/-- Later tiles and edges do not meet the start. -/
theorem TileStart.free (h : TileStart G S fS P t T e₀ M N k₁ I₀ z ℓ e F x X Is c Y f)
    (hI : Items P t T e₀ M N k₁ I₀ B F x X Is) (hA : ∀ y ∈ S, (fS y).val ≤ A) (hAJ : A < J) {k₀ : ℕ} (hk : 2*N + 2*M + k₁ + A < k₀)
    (hJ : N + max (2*N + 2*M + k₁*P.W t) (P.K*(P.K*(N + 2*M + 2 + I₀))) < J) (hm : A + 2*J ≤ m) :
    ∀ y ∈ Y, ∀ β u, (f y).val = atd m β u → 2*u < m → u < k₀ ∨ Shape.dig P.K β u ≠ P.K - 2 ∧
      ∀ τ ∈ T, ∀ v ∈ τ.2.1, P.side τ v = β → ∀ k ≥ k₀, u ≠ τ.2.2 v + k*P.st t (P.cl v) := by
  intro y hy β u he hu
  have key {β' : Bool} {u' : ℕ} (h1 : atd m β' u' = atd m β u) (h2 : 2*u' < m) : β' = β ∧ u' = u := by
    unfold atd at h1
    cases β' <;> cases β <;> simp only [Bool.false_eq_true, if_true, if_false, true_and, false_and] at h1 ⊢ <;> omega
  rcases (h.mem y).1 hy with h5 | ⟨i, hi, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨i, hi, v, hv, rfl⟩
  · have := hA y h5
    rw [h.eqS y h5] at he
    have h6 := key (β':=true) (u':=(fS y).val) (by rw [← he]; rfl) (by omega)
    omega
  · rw [h.eqz i hi] at he
    have := key he (by omega)
    omega
  · obtain ⟨h6, h7⟩ := h.eql g hg
    have h8 := key (β':=false) (u':=g - x g) (by rw [← he, h6]; rfl) (by omega)
    omega
  · rw [h.eqi i hi v hv] at he
    have h6 := (hI.bd i hi v hv).2
    obtain ⟨rfl, rfl⟩ := key he (by omega)
    exact .inr ⟨(hI.dg i hi v hv).1, fun τ hτ v' hv' hs k hk' => hI.slot i hi v hv τ hτ v' hv' hs k (by omega)⟩

omit [Fintype Cx] [DecidableEq Cx] in
/-- Labels of the start are near both ends. -/
theorem TileStart.lab (h : TileStart G S fS P t T e₀ M N k₁ I₀ z ℓ e F x X Is c Y f)
    (hI : Items P t T e₀ M N k₁ I₀ B F x X Is) (hA : ∀ y ∈ S, (fS y).val ≤ A) (hAJ : A < J)
    (hJ : N + max (2*N + 2*M + k₁*P.W t) (P.K*(P.K*(N + 2*M + 2 + I₀))) < J) :
    ∀ y ∈ Y, (f y).val < J ∨ m < (f y).val + J := by
  intro y hy
  rcases (h.mem y).1 hy with h5 | ⟨i, hi, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨i, hi, v, hv, rfl⟩
  · have := hA y h5
    rw [h.eqS y h5]; omega
  · rw [h.eqz i hi]; unfold atd; split <;> omega
  · have := h.eql g hg; omega
  · rw [h.eqi i hi v hv]
    have h6 := (hI.bd i hi v hv).2
    unfold atd; split <;> omega

end LargeTrees.Start
