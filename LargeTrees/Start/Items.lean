import LargeTrees.Start.Tiling

/-!
# Exact periodic start: arithmetic

A path with labels `0, m, 1, m-1, ...` uses the deficits below `2N-1`; branch leaves at some of its vertices use a finite set
`F`; shifted tiles use the rest. The few tiles that meet a branch leaf are replaced by single edges. `items` lists the pieces.
-/

noncomputable section

namespace LargeTrees.Start
open Finset Function LargeTrees.Place
open scoped Classical

/-- Both digits equal to `δ`. -/
theorem two_dig {K δ h : ℕ} (hδ : δ < K) (hh : K*K ≤ h) : ∃ x₀ < K*K, ∀ j, x₀ + K*(K*j) ≤ h →
    Shape.dig K true (x₀ + K*(K*j)) = δ ∧ Shape.dig K false (h - (x₀ + K*(K*j))) = δ := by
  have hK0 : 0 < K := by omega
  have hKh : K ≤ h := (Nat.le_mul_of_pos_left K hK0).trans hh
  obtain ⟨u, hu⟩ : ∃ u, u = (h - δ)/K := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (u + K - δ)%K := ⟨_, rfl⟩
  have ha1 : a < K := by rw [ha]; exact Nat.mod_lt _ hK0
  have h2 : K*(a+1) ≤ K*K := Nat.mul_le_mul_left _ ha1
  rw [Nat.mul_add, Nat.mul_one] at h2
  refine ⟨K*a + δ, by omega, fun j hj => ⟨?_, ?_⟩⟩
  · show (K*a + δ + K*(K*j))%K = _
    rw [show K*a + δ + K*(K*j) = K*(a + K*j) + δ by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hδ]
  · show (h - (K*a + δ + K*(K*j)))/K%K = _
    rw [show h - (K*a + δ + K*(K*j)) = h - δ - K*(a + K*j) by rw [Nat.mul_add]; omega, Nat.sub_mul_div _ _ _ (by rw [Nat.mul_add]; omega), ← hu]
    have h3 : a + K*j ≤ u := by
      rw [hu, Nat.le_div_iff_mul_le hK0, mul_comm, Nat.mul_add]; omega
    have h4 := Nat.div_add_mod (u + K - δ) K
    rw [← ha] at h4
    generalize (u + K - δ)/K = v at h4
    have h5 : K*j < K*v := by omega
    have h6 : j < v := Nat.lt_of_mul_lt_mul_left h5
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h6
    rw [Nat.mul_add, Nat.mul_succ] at h4
    rw [show u - (a + K*j) = K*i + δ by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hδ]

/-- Decreasing choice. -/
theorem anti_choice (F : Finset ℕ) : ∀ B : Finset ℕ, F.card ≤ B.card →
    ∃ x : ℕ → ℕ, (∀ h ∈ F, x h ∈ B) ∧ ∀ h ∈ F, ∀ h' ∈ F, h < h' → x h' < x h := by
  induction F using Finset.induction_on_max with
  | h0 => exact fun _ _ => ⟨id, by simp, by simp⟩
  | step a F ha ih =>
    intro B hB
    have haF : a ∉ F := fun h => lt_irrefl _ (ha a h)
    rw [card_insert_of_not_mem haF] at hB
    have hne : B.Nonempty := card_pos.1 (by omega)
    obtain ⟨x, h1, h2⟩ := ih (B.erase (B.min' hne)) (by rw [card_erase_of_mem (B.min'_mem hne)]; omega)
    refine ⟨update x a (B.min' hne), fun h hh => ?_, fun h hh h' hh' hlt => ?_⟩
    · by_cases h3 : h = a
      · rw [h3, update_self]; exact B.min'_mem hne
      · rw [update_of_ne h3]
        exact mem_of_mem_erase (h1 h ((mem_insert.1 hh).resolve_left h3))
    · have h4 : h ≠ a := fun h4 => by
        rcases mem_insert.1 hh' with h5 | h5
        · omega
        · have := ha h' h5; omega
      have h5 := (mem_insert.1 hh).resolve_left h4
      rw [update_of_ne h4]
      by_cases h6 : h' = a
      · rw [h6, update_self]
        have h7 := mem_erase.1 (h1 h h5)
        exact lt_of_le_of_ne (B.min'_le _ h7.2) (Ne.symm h7.1)
      · rw [update_of_ne h6]
        exact h2 h h5 h' ((mem_insert.1 hh').resolve_left h6) hlt

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pieces in cells: tiles, single edges, spare vertices. -/
abbrev Itm (V : Type) := (Shape.Tile V × ℕ) ⊕ ℕ ⊕ ℕ

namespace Itm
def sub (e₀ : V × V) : Itm V → Finset V
  | .inl z => z.1.2.1
  | .inr (.inl _) => {e₀.1, e₀.2}
  | .inr (.inr _) => {e₀.1}
def sd (P : Shape V) : Itm V → V → Bool
  | .inl z, v => P.side z.1 v
  | .inr (.inl _), v => P.cl v
  | .inr (.inr _), _ => false
def ps (P : Shape V) (t N : ℕ) (X : ℕ → ℕ) : Itm V → V → ℕ
  | .inl z, v => N + (z.1.2.2 v + z.2*P.st t (P.cl v))
  | .inr (.inl h), v => N + if P.cl v then X h else h - X h
  | .inr (.inr s), _ => N + s
end Itm

/-- Result of the arithmetic. `F`: deficits of the branch leaves, `x`: labels of their neighbours. -/
structure Items (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) (e₀ : V × V) (M N k₁ I₀ : ℕ) (B F : Finset ℕ)
    (x X : ℕ → ℕ) (Is : Finset (Itm V)) : Prop where
  xB : ∀ h ∈ F, x h ∈ B
  xx : ∀ h ∈ F, ∀ h' ∈ F, h < h' → x h' < x h
  F1 : ∀ h ∈ F, 2*N ≤ h + 1 ∧ h < 2*N + 2*M
  lab : ∀ i ∈ Is, ∀ i' ∈ Is, ∀ v ∈ i.sub e₀, ∀ v' ∈ i'.sub e₀, i.sd P v = i'.sd P v' →
    i.ps P t N X v = i'.ps P t N X v' → i = i' ∧ v = v'
  leaf : ∀ i ∈ Is, ∀ v ∈ i.sub e₀, i.sd P v = false → ∀ h ∈ F, i.ps P t N X v ≠ h - x h
  dg : ∀ i ∈ Is, ∀ v ∈ i.sub e₀, Shape.dig P.K (i.sd P v) (i.ps P t N X v) ≠ P.K - 2 ∧
    (i.sd P v = true → i.ps P t N X v % P.K ≠ P.K - 4)
  slot : ∀ i ∈ Is, ∀ v ∈ i.sub e₀, ∀ τ ∈ T, ∀ v' ∈ τ.2.1, P.side τ v' = i.sd P v → ∀ k ≥ N + k₁,
    i.ps P t N X v ≠ τ.2.2 v' + k*P.st t (P.cl v')
  len : ∀ i ∈ Is, ∀ i' ∈ Is, ∀ f ∈ P.Ed, ∀ f' ∈ P.Ed, f.1 ∈ i.sub e₀ → f.2 ∈ i.sub e₀ → f'.1 ∈ i'.sub e₀ →
    f'.2 ∈ i'.sub e₀ → i.ps P t N X f.1 + i.ps P t N X f.2 = i'.ps P t N X f'.1 + i'.ps P t N X f'.2 → i = i' ∧ f = f'
  lenF : ∀ i ∈ Is, ∀ f ∈ P.Ed, f.1 ∈ i.sub e₀ → f.2 ∈ i.sub e₀ → i.ps P t N X f.1 + i.ps P t N X f.2 ∉ F ∧
    2*N ≤ i.ps P t N X f.1 + i.ps P t N X f.2 ∧ i.ps P t N X f.1 + i.ps P t N X f.2 < 2*N + 2*M + k₁*P.W t
  opp : ∀ i ∈ Is, ∀ f ∈ P.Ed, f.1 ∈ i.sub e₀ → f.2 ∈ i.sub e₀ → i.sd P f.1 ≠ i.sd P f.2
  cov : ∀ h, 2*N ≤ h + 1 → h < 2*N + k₁*P.W t → h ∈ F ∨ ∃ i ∈ Is, ∃ f ∈ P.Ed, f.1 ∈ i.sub e₀ ∧ f.2 ∈ i.sub e₀ ∧
    i.ps P t N X f.1 + i.ps P t N X f.2 = h
  bd : ∀ i ∈ Is, ∀ v ∈ i.sub e₀, N ≤ i.ps P t N X v ∧
    i.ps P t N X v ≤ N + max (2*N + 2*M + k₁*P.W t) (P.K*(P.K*(N + 2*M + 2 + I₀)))
  spare : ∀ i < I₀, ∀ j < P.K, (.inr (.inr (P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4)) + j)) : Itm V) ∈ Is
  spare' : ∀ s, (.inr (.inr s) : Itm V) ∈ Is → ∃ i < I₀, ∃ j < P.K, s = P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4)) + j
  card : Is.card ≤ T.card*k₁ + (2*M+1)*P.Ed.card + I₀*P.K
  mem : ∀ z, (.inl z : Itm V) ∈ Is → z.1 ∈ T

theorem K_ge (P : Shape V) : 8 ≤ P.K := by
  have h1 := P.e0
  have h2 := Nat.mul_pos (P.cpos true) (P.cpos false)
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  unfold Shape.K; omega

set_option maxHeartbeats 1000000 in
theorem items {P : Shape V} {t : ℕ} {T : Finset (Shape.Tile V)} {e₀ : V × V} {M N : ℕ} (hT : P.Tiling t T) (ht : 0 < t)
    (he₀ : e₀ ∈ P.Ed) (hM : ∀ τ ∈ T, ∀ v ∈ τ.2.1, τ.2.2 v ≤ M) (hNK : P.K*P.K*(P.c true*P.c false*t) ∣ N)
    (hN : 2*(P.K*(P.K*(2*((2*M+1)*P.Ed.card) + 2*M + 4))) + 2*M + 2 ≤ N) {B : Finset ℕ} (hB : ∀ x ∈ B, 2*x ≤ N)
    (hBc : 2*M + 1 ≤ B.card) (k₁ I₀ : ℕ) : ∃ F x X Is, Items P t T e₀ M N k₁ I₀ B F x X Is := by
  have hK8 := K_ge P
  have hK0 : 0 < P.K := P.K0
  have W0 := P.W0 ht
  have st0 (β) : 0 < P.st t β := Nat.mul_pos (P.cpos β) (Nat.mul_pos hK0 (Nat.mul_pos hK0 ht))
  have stW (β) : P.st t β ≤ P.W t := by
    have : P.st t true + P.st t false = P.W t := by unfold Shape.W Shape.st Shape.cc; ring
    cases β <;> omega
  have stadd : P.st t true + P.st t false = P.W t := by unfold Shape.W Shape.st Shape.cc; ring
  obtain ⟨ν, hν⟩ := hNK
  have hN1 (β) : ∃ j, N = j*P.st t β := by
    cases β
    · exact ⟨P.c true*ν, by rw [hν]; unfold Shape.st; ring⟩
    · exact ⟨P.c false*ν, by rw [hν]; unfold Shape.st; ring⟩
  have digN (s : Bool) (y j : ℕ) (β) : Shape.dig P.K s (N + (y + j*P.st t β)) = Shape.dig P.K s y := by
    rw [show N + (y + j*P.st t β) = y + P.K*(P.K*(P.c true*P.c false*t*ν + j*(P.c β*t))) by
      rw [hν]; unfold Shape.st; ring]
    exact Shape.dig_add hK0 s y _
  have digN' (s : Bool) (y : ℕ) : Shape.dig P.K s (N + y) = Shape.dig P.K s y := by
    have := digN s y 0 true
    rwa [Nat.zero_mul, Nat.add_zero] at this
  -- representable deficits
  let rp (h : ℕ) : Prop := ∃ τ ∈ T, ∃ k, ∃ f ∈ P.Ed, f.1 ∈ τ.2.1 ∧ f.2 ∈ τ.2.1 ∧ τ.2.2 f.1 + τ.2.2 f.2 + k*P.W t = h
  have uniq {τ τ' : Shape.Tile V} (hτ : τ ∈ T) (hτ' : τ' ∈ T) {k k' : ℕ} {f f' : V × V} (hf : f ∈ P.Ed) (hf' : f' ∈ P.Ed)
      (h1 : f.1 ∈ τ.2.1) (h2 : f.2 ∈ τ.2.1) (h1' : f'.1 ∈ τ'.2.1) (h2' : f'.2 ∈ τ'.2.1)
      (he : τ.2.2 f.1 + τ.2.2 f.2 + k*P.W t = τ'.2.2 f'.1 + τ'.2.2 f'.2 + k'*P.W t) : τ = τ' ∧ k = k' ∧ f = f' := by
    have h3 := congrArg (· % P.W t) he
    simp only [Nat.add_mul_mod_self_right] at h3
    obtain ⟨h4, h5⟩ := hT.len τ hτ τ' hτ' f hf f' hf' h1 h2 h1' h2' h3
    subst h4; subst h5
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right W0 (Nat.add_left_cancel he), rfl⟩
  have big {h} (hh : 2*M ≤ h) : rp h := by
    obtain ⟨τ, hτ, f, hf, h1, h2, h3⟩ := hT.cov (h % P.W t) (Nat.mod_lt _ W0)
    have h4 := hM τ hτ _ h1
    have h5 := hM τ hτ _ h2
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (show τ.2.2 f.1 + τ.2.2 f.2 ≤ h by omega)).1 h3
    exact ⟨τ, hτ, k, f, hf, h1, h2, by rw [mul_comm k]; omega⟩
  let F := ((range (2*M+1)).filter fun r => r = 0 ∨ ¬ rp (r-1)).image fun r => 2*N - 1 + r
  have N0 : 2 ≤ N := by omega
  have hF {h} : h ∈ F ↔ ∃ r ≤ 2*M, (r = 0 ∨ ¬ rp (r-1)) ∧ 2*N - 1 + r = h := by
    simp only [F, mem_image, mem_filter, mem_range, and_assoc, Nat.lt_succ_iff]
  have Fc : F.card ≤ 2*M+1 := card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)
  have F1 {h} (hh : h ∈ F) : 2*N ≤ h + 1 ∧ h < 2*N + 2*M := by
    obtain ⟨r, h1, _, rfl⟩ := hF.1 hh; omega
  have FN {h} (hh : 2*N + h ∈ F) : ¬ rp h := by
    obtain ⟨r, _, h2, h3⟩ := hF.1 hh
    have h4 : r = h + 1 := by omega
    rw [h4] at h2
    exact h2.resolve_left (by omega)
  obtain ⟨x, hx1, hx2⟩ := anti_choice F B (Fc.trans hBc)
  have xN {h} (hh : h ∈ F) : 2*x h ≤ N := hB _ (hx1 h hh)
  -- tiles that meet a branch leaf
  let hit (z : Shape.Tile V × ℕ) : Prop := ∃ h ∈ F, ∃ v ∈ z.1.2.1, P.side z.1 v = false ∧
    N + (z.1.2.2 v + z.2*P.st t (P.cl v)) = h - x h
  let Tk := T ×ˢ range k₁
  let Hit := Tk.filter hit
  have hTk {z} : z ∈ Tk ↔ z.1 ∈ T ∧ z.2 < k₁ := by rw [mem_product, mem_range]
  have Hc : Hit.card ≤ 2*M+1 := by
    refine le_trans ?_ Fc
    choose! hh h1 v h2 h3 h4 using fun z (hz : z ∈ Hit) => (mem_filter.1 hz).2
    refine card_le_card_of_injOn hh (fun z hz => h1 z hz) fun z hz z' hz' he => ?_
    have h5 := h4 z hz
    rw [he, ← h4 z' hz'] at h5
    have a1 := hTk.1 (mem_filter.1 hz).1
    have a2 := hTk.1 (mem_filter.1 hz').1
    have h6 := Nat.add_left_cancel h5
    obtain ⟨h7, h8⟩ := hT.lab z.1 a1.1 z'.1 a2.1 _ (h2 z hz) _ (h2 z' hz') ((h3 z hz).trans (h3 z' hz').symm) _ _ h6
    rw [← h7, ← h8] at h6
    exact Prod.ext h7 (Nat.eq_of_mul_eq_mul_right (st0 _) (Nat.add_left_cancel h6))
  let Dr := (Hit ×ˢ P.Ed).filter fun z => z.2.1 ∈ z.1.1.2.1 ∧ z.2.2 ∈ z.1.1.2.1
  let Dh := Dr.image fun z => z.1.1.2.2 z.2.1 + z.1.1.2.2 z.2.2 + z.1.2*P.W t
  have hDh {h} : h ∈ Dh ↔ ∃ τ k, (τ, k) ∈ Hit ∧ ∃ f ∈ P.Ed, f.1 ∈ τ.2.1 ∧ f.2 ∈ τ.2.1 ∧
      τ.2.2 f.1 + τ.2.2 f.2 + k*P.W t = h := by
    constructor
    · intro hh
      obtain ⟨⟨⟨τ, k⟩, f⟩, h1, rfl⟩ := mem_image.1 hh
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 h1
      obtain ⟨h5, h6⟩ := mem_product.1 h2
      exact ⟨τ, k, h5, f, h6, h3, h4, rfl⟩
    · rintro ⟨τ, k, h1, f, h2, h3, h4, rfl⟩
      exact mem_image.2 ⟨((τ, k), f), mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, h3, h4⟩, rfl⟩
  have Dc : Dh.card ≤ (2*M+1)*P.Ed.card := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_product]; exact Nat.mul_le_mul_right _ Hc
  have Drp {h} (hh : h ∈ Dh) : rp h ∧ h < 2*M + k₁*P.W t := by
    obtain ⟨τ, k, h1, f, h2, h3, h4, h5⟩ := hDh.1 hh
    have h6 := hTk.1 (mem_filter.1 h1).1
    have h7 := hM τ h6.1 _ h3
    have h8 := hM τ h6.1 _ h4
    have h9 : (k+1)*P.W t ≤ k₁*P.W t := Nat.mul_le_mul_right _ h6.2
    rw [Nat.add_mul, Nat.one_mul] at h9
    exact ⟨⟨τ, h6.1, k, f, h2, h3, h4, h5⟩, by omega⟩
  have Dlow {h} (hh : h ∈ Dh) : N ≤ 2*h + 2*M + 2 := by
    obtain ⟨τ, k, h1, f, h2, h3, h4, h5⟩ := hDh.1 hh
    obtain ⟨h6, h', h7, v, h8, h9, h10⟩ := mem_filter.1 h1
    have h11 := hM τ (hTk.1 h6).1 v h8
    have h12 := xN h7
    have h13 := F1 h7
    have h14 : k*P.st t (P.cl v) ≤ k*P.W t := Nat.mul_le_mul_left _ (stW _)
    have h10 : N + (τ.2.2 v + k*P.st t (P.cl v)) = h' - x h' := h10
    omega
  -- single edges
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2*((2*M+1)*P.Ed.card) + 2*M + 2 := ⟨_, rfl⟩
  have hDK {h} (hh : h ∈ Dh) : P.K*(P.K*(Q+2)) ≤ h := by
    have h1 := Dlow hh
    have h2 : 2*(P.K*(P.K*(Q+2))) + 2*M + 2 ≤ N := by rw [hQ]; exact hN
    omega
  choose! x₀ hx₀ hx₀' using fun h (hh : h ∈ Dh) => two_dig (K:=P.K) (δ:=P.K-3) (h:=h) (by omega)
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))) (hDK hh))
  let cd (h j : ℕ) : ℕ × ℕ := (x₀ h + P.K*(P.K*j), h - (x₀ h + P.K*(P.K*j)))
  let fr (z : ℕ × ℕ) : Prop := ∀ h' ∈ F, N + z.2 ≠ h' - x h'
  let Kd (h : ℕ) : Finset (ℕ × ℕ) := ((range Q).image (cd h)).filter fr
  have cdle {h j} (hh : h ∈ Dh) (hj : j < Q) : x₀ h + P.K*(P.K*j) ≤ h := by
    have h1 := hx₀ h hh
    have h2 := hDK hh
    have h3 : P.K*(P.K*(j+1)) ≤ P.K*(P.K*(Q+2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h4 : P.K*(P.K*(j+1)) = P.K*(P.K*j) + P.K*P.K := by ring
    omega
  have hKd {h z} (hh : h ∈ Dh) (hz : z ∈ Kd h) : z.1 + z.2 = h ∧ Shape.dig P.K true z.1 = P.K-3 ∧
      Shape.dig P.K false z.2 = P.K-3 ∧ ∀ h' ∈ F, N + z.2 ≠ h' - x h' := by
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    obtain ⟨j, hj, rfl⟩ := mem_image.1 h1
    have h3 := cdle hh (mem_range.1 hj)
    obtain ⟨h4, h5⟩ := hx₀' h hh j h3
    exact ⟨Nat.add_sub_cancel' h3, h4, h5, h2⟩
  have Kdc {h} (hh : h ∈ Dh) : 2*((2*M+1)*P.Ed.card) < (Kd h).card := by
    have h1 : ((range Q).image (cd h)).card = Q := by
      rw [card_image_of_injOn, card_range]
      intro j _ j' _ he
      have h2 := Nat.add_left_cancel (Prod.mk.inj he).1
      exact Nat.eq_of_mul_eq_mul_left hK0 (Nat.eq_of_mul_eq_mul_left hK0 h2)
    have h2 : (((range Q).image (cd h)).filter fun z => ¬ fr z).card ≤ F.card := by
      choose! g h3 h4 using fun z (hz : z ∈ ((range Q).image (cd h)).filter fun z => ¬ fr z) =>
        (show ∃ h' ∈ F, N + z.2 = h' - x h' by
          have h5 : ¬ ∀ h' ∈ F, N + z.2 ≠ h' - x h' := (mem_filter.1 hz).2
          push_neg at h5; exact h5)
      refine card_le_card_of_injOn g (fun z hz => h3 z hz) fun z hz z' hz' he => ?_
      have h5 := h4 z hz
      rw [he, ← h4 z' hz'] at h5
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_filter.1 hz).1
      obtain ⟨j', hj', rfl⟩ := mem_image.1 (mem_filter.1 hz').1
      have h6 := cdle hh (mem_range.1 hj)
      have h7 := cdle hh (mem_range.1 hj')
      have h8 : h - (x₀ h + P.K*(P.K*j)) = h - (x₀ h + P.K*(P.K*j')) := Nat.add_left_cancel h5
      exact Prod.ext (show x₀ h + P.K*(P.K*j) = x₀ h + P.K*(P.K*j') by omega) h8
    have h3 := filter_card_add_filter_neg_card_eq_card (s:=(range Q).image (cd h)) fr
    have h4 : (Kd h).card = (((range Q).image (cd h)).filter fr).card := rfl
    omega
  obtain ⟨g, hg1, hg2⟩ := greedy (fun a b : ℕ × ℕ => a.1 = b.1 ∨ a.2 = b.2) (fun a b h => h.imp Eq.symm Eq.symm) 2 Dh Kd
    (fun h hh => (Nat.mul_le_mul_left 2 ((card_le_card (filter_subset _ _)).trans Dc)).trans_lt (Kdc hh))
    fun h hh b => ⟨{(b.1, h - b.1), (h - b.2, b.2)}, card_le_two, fun a ha hab => by
      have h1 := (hKd hh ha).1
      rw [mem_insert, mem_singleton]
      rcases hab with h2 | h2
      · exact .inl (Prod.ext h2 (by show a.2 = h - b.1; omega))
      · exact .inr (Prod.ext (by show a.1 = h - b.2; omega) h2)⟩
  let X (h : ℕ) : ℕ := (g h).1
  have gX {h} (hh : h ∈ Dh) : h - X h = (g h).2 ∧ X h ≤ h := by
    have := (hKd hh (hg1 h hh)).1
    show h - (g h).1 = _ ∧ (g h).1 ≤ h
    omega
  let sp (z : ℕ × ℕ) : ℕ := P.K*(P.K*(N + 2*M + 1 + z.1) + (P.K-4)) + z.2
  let Is : Finset (Itm V) := (Tk.filter fun z => ¬ hit z).image Sum.inl ∪
    (Dh.image fun h => .inr (.inl h)) ∪ ((range I₀ ×ˢ range P.K).image fun z => .inr (.inr (sp z)))
  have i1 {z} : (.inl z : Itm V) ∈ Is ↔ (z.1 ∈ T ∧ z.2 < k₁) ∧ ¬ hit z := by
    simp only [Is, mem_union, mem_image, mem_filter, hTk, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, or_false]
  have i2 {h} : (.inr (.inl h) : Itm V) ∈ Is ↔ h ∈ Dh := by
    simp only [Is, mem_union, mem_image (f:=Sum.inl), mem_image (f:=fun h : ℕ => (.inr (.inl h) : Itm V)),
      mem_image (f:=fun z => (.inr (.inr (sp z)) : Itm V)), Sum.inr.injEq, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false, false_or]
  have i3 {s} : (.inr (.inr s) : Itm V) ∈ Is ↔ ∃ i < I₀, ∃ j < P.K, s = sp (i, j) := by
    constructor
    · intro hs
      rcases mem_union.1 hs with hs | hs
      · rcases mem_union.1 hs with hs | hs
        · obtain ⟨_, _, h⟩ := mem_image.1 hs; cases h
        · obtain ⟨_, _, h⟩ := mem_image.1 hs; cases h
      · obtain ⟨⟨i, j⟩, h1, h2⟩ := mem_image.1 hs
        obtain ⟨h3, h4⟩ := mem_product.1 h1
        exact ⟨i, mem_range.1 h3, j, mem_range.1 h4, (Sum.inr.inj (Sum.inr.inj h2)).symm⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact mem_union_right _ (mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩, rfl⟩)
  -- digits
  have d1 {τ : Shape.Tile V} (hτ : τ ∈ T) {v} (hv : v ∈ τ.2.1) (k : ℕ) :
      Shape.dig P.K (P.side τ v) (N + (τ.2.2 v + k*P.st t (P.cl v))) + 1 = P.K ∨
        Shape.dig P.K (P.side τ v) (N + (τ.2.2 v + k*P.st t (P.cl v))) + 4 < P.K := by
    rw [digN]; exact hT.free τ hτ v hv
  have d1' {τ : Shape.Tile V} (hτ : τ ∈ T) {v} (hv : v ∈ τ.2.1) (k : ℕ) :
      Shape.dig P.K (P.side τ v) (τ.2.2 v + k*P.st t (P.cl v)) + 1 = P.K ∨
        Shape.dig P.K (P.side τ v) (τ.2.2 v + k*P.st t (P.cl v)) + 4 < P.K := by
    rw [← digN']; exact d1 hτ hv k
  have d2 {h} (hh : h ∈ Dh) (v : V) : Shape.dig P.K (P.cl v) (N + if P.cl v then X h else h - X h) = P.K - 3 := by
    obtain ⟨_, h1, h2, _⟩ := hKd hh (hg1 h hh)
    rw [digN']
    cases P.cl v
    · rw [if_neg Bool.false_ne_true, (gX hh).1]; exact h2
    · rw [if_pos rfl]; exact h1
  have d3 {i j : ℕ} (hj : j < P.K) : Shape.dig P.K false (N + sp (i, j)) = P.K - 4 := by
    rw [digN']
    show (P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4)) + j)/P.K%P.K = _
    rw [Nat.mul_add_div hK0, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have spb {i j : ℕ} (hi : i < I₀) (hj : j < P.K) : N + 2*M + 1 ≤ sp (i, j) ∧ sp (i, j) ≤ P.K*(P.K*(N + 2*M + 2 + I₀)) := by
    constructor
    · have h1 : N + 2*M + 1 + i ≤ P.K*(P.K*(N + 2*M + 1 + i)) :=
        (Nat.le_mul_of_pos_left _ hK0).trans (Nat.le_mul_of_pos_left _ hK0)
      show _ ≤ P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4)) + j
      rw [Nat.mul_add]; omega
    · show P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4)) + j ≤ _
      have h1 : P.K*(P.K*(N + 2*M + 1 + i) + (P.K-4) + 1) ≤ P.K*(P.K*(N + 2*M + 2 + I₀)) := by
        refine Nat.mul_le_mul_left _ ?_
        have h2 : P.K*(N + 2*M + 1 + i + 1) ≤ P.K*(N + 2*M + 2 + I₀) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add _ _ 1, Nat.mul_one] at h2
        omega
      rw [Nat.mul_add _ _ 1, Nat.mul_one] at h1
      omega
  have e0c := P.bip _ he₀
  have mem2 {v : V} (hv : v ∈ ({e₀.1, e₀.2} : Finset V)) : v = e₀.1 ∨ v = e₀.2 := by
    rwa [mem_insert, mem_singleton] at hv
  have cl2 {v v' : V} (hv : v ∈ ({e₀.1, e₀.2} : Finset V)) (hv' : v' ∈ ({e₀.1, e₀.2} : Finset V))
      (h : P.cl v = P.cl v') : v = v' := by
    rcases mem2 hv with rfl | rfl <;> rcases mem2 hv' with rfl | rfl
    · rfl
    · rw [e0c.1, e0c.2] at h; exact (Bool.false_ne_true h.symm).elim
    · rw [e0c.1, e0c.2] at h; exact (Bool.false_ne_true h).elim
    · rfl
  have edg {f : V × V} (hf : f ∈ P.Ed) (h1 : f.1 ∈ ({e₀.1, e₀.2} : Finset V)) (h2 : f.2 ∈ ({e₀.1, e₀.2} : Finset V)) :
      f = e₀ := by
    have h3 := P.bip _ hf
    exact Prod.ext (cl2 h1 (mem_insert_self _ _) (h3.1.trans e0c.1.symm))
      (cl2 h2 (mem_insert_of_mem (mem_singleton_self _)) (h3.2.trans e0c.2.symm))
  have noe {f : V × V} (hf : f ∈ P.Ed) (h1 : f.1 ∈ ({e₀.1} : Finset V)) (h2 : f.2 ∈ ({e₀.1} : Finset V)) : False := by
    have h3 := P.bip _ hf
    rw [mem_singleton.1 h1, ← mem_singleton.1 h2, h3.2] at h3
    exact Bool.false_ne_true h3.1
  have sum1 {τ : Shape.Tile V} {k} {f : V × V} (hf : f ∈ P.Ed) : N + (τ.2.2 f.1 + k*P.st t (P.cl f.1)) +
      (N + (τ.2.2 f.2 + k*P.st t (P.cl f.2))) = 2*N + (τ.2.2 f.1 + τ.2.2 f.2 + k*P.W t) := by
    rw [(P.bip _ hf).1, (P.bip _ hf).2, ← stadd]; ring
  have sum2 {h} (hh : h ∈ Dh) : (N + if P.cl e₀.1 then X h else h - X h) + (N + if P.cl e₀.2 then X h else h - X h) = 2*N + h := by
    rw [e0c.1, e0c.2, if_pos rfl, if_neg Bool.false_ne_true]
    have := (gX hh).2; omega
  refine ⟨F, x, X, Is, ⟨hx1, hx2, fun h hh => F1 hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z hz => (i1.1 hz).1.1⟩⟩
  · -- lab
    rintro (⟨τ, k⟩ | h | s) hi (⟨τ', k'⟩ | h' | s') hi' v hv v' hv' hs hp
    · obtain ⟨⟨a1, a2⟩, _⟩ := i1.1 hi
      obtain ⟨⟨a1', a2'⟩, _⟩ := i1.1 hi'
      have hp : N + (τ.2.2 v + k*P.st t (P.cl v)) = N + (τ'.2.2 v' + k'*P.st t (P.cl v')) := hp
      have h6 := Nat.add_left_cancel hp
      obtain ⟨h7, h8⟩ := hT.lab τ a1 τ' a1' v hv v' hv' hs k k' h6
      subst h7; subst h8
      rw [Nat.eq_of_mul_eq_mul_right (st0 _) (Nat.add_left_cancel h6)]
      exact ⟨rfl, rfl⟩
    · exfalso
      have a1 := d1 (τ:=τ) (i1.1 hi).1.1 hv k
      have a2 := d2 (i2.1 hi') v'
      have hs : P.side τ v = P.cl v' := hs
      have hp : N + (τ.2.2 v + k*P.st t (P.cl v)) = N + if P.cl v' then X h' else h' - X h' := hp
      rw [hs, hp, a2] at a1; omega
    · exfalso
      have a1 := d1 (τ:=τ) (i1.1 hi).1.1 hv k
      obtain ⟨i, _, j, hj, rfl⟩ := i3.1 hi'
      have a2 := d3 (i:=i) hj
      have hs : P.side τ v = false := hs
      have hp : N + (τ.2.2 v + k*P.st t (P.cl v)) = N + sp (i, j) := hp
      rw [hs, hp, a2] at a1; omega
    · exfalso
      have a1 := d1 (τ:=τ') (i1.1 hi').1.1 hv' k'
      have a2 := d2 (i2.1 hi) v
      have hs : P.cl v = P.side τ' v' := hs
      have hp : (N + if P.cl v then X h else h - X h) = N + (τ'.2.2 v' + k'*P.st t (P.cl v')) := hp
      rw [← hs, ← hp, a2] at a1; omega
    · have a1 := i2.1 hi
      have a1' := i2.1 hi'
      have hs : P.cl v = P.cl v' := hs
      have hp : (N + if P.cl v then X h else h - X h) = N + if P.cl v' then X h' else h' - X h' := hp
      have hp := Nat.add_left_cancel hp
      rw [← hs] at hp
      have h2 : h = h' := Classical.byContradiction fun hne => hg2 h a1 h' a1' hne (by
        cases hc : P.cl v
        · rw [hc, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, (gX a1).1, (gX a1').1] at hp
          exact .inr hp
        · rw [hc, if_pos rfl, if_pos rfl] at hp
          exact .inl hp)
      subst h2
      exact ⟨rfl, cl2 hv hv' hs⟩
    · exfalso
      obtain ⟨i, _, j, hj, rfl⟩ := i3.1 hi'
      have a1 := d3 (i:=i) hj
      have a2 := d2 (i2.1 hi) v
      have hs : P.cl v = false := hs
      have hp : (N + if P.cl v then X h else h - X h) = N + sp (i, j) := hp
      rw [hp, hs, a1] at a2; omega
    · exfalso
      have a1 := d1 (τ:=τ') (i1.1 hi').1.1 hv' k'
      obtain ⟨i, _, j, hj, rfl⟩ := i3.1 hi
      have a2 := d3 (i:=i) hj
      have hs : false = P.side τ' v' := hs
      have hp : N + sp (i, j) = N + (τ'.2.2 v' + k'*P.st t (P.cl v')) := hp
      rw [← hs, ← hp, a2] at a1; omega
    · exfalso
      obtain ⟨i, _, j, hj, rfl⟩ := i3.1 hi
      have a1 := d3 (i:=i) hj
      have a2 := d2 (i2.1 hi') v'
      have hs : false = P.cl v' := hs
      have hp : N + sp (i, j) = N + if P.cl v' then X h' else h' - X h' := hp
      rw [← hp, ← hs, a1] at a2; omega
    · have hp : N + s = N + s' := hp
      rw [Nat.add_left_cancel hp]
      exact ⟨rfl, (mem_singleton.1 hv).trans (mem_singleton.1 hv').symm⟩
  · -- branch leaves
    rintro (⟨τ, k⟩ | h | s) hi v hv hs h' hh' hp
    · exact (i1.1 hi).2 ⟨h', hh', v, hv, hs, hp⟩
    · have a1 := i2.1 hi
      have hs : P.cl v = false := hs
      have hp : (N + if P.cl v then X h else h - X h) = h' - x h' := hp
      rw [hs, if_neg Bool.false_ne_true, (gX a1).1] at hp
      exact (hKd a1 (hg1 h a1)).2.2.2 h' hh' hp
    · obtain ⟨i, hi0, j, hj, rfl⟩ := i3.1 hi
      have hp : N + sp (i, j) = h' - x h' := hp
      have h1 := (spb hi0 hj).1; have h2 := F1 hh'; omega
  · -- digits
    rintro (⟨τ, k⟩ | h | s) hi v hv
    · have a1 := d1 (τ:=τ) (i1.1 hi).1.1 hv k
      show Shape.dig P.K (P.side τ v) (N + (τ.2.2 v + k*P.st t (P.cl v))) ≠ _ ∧
        (P.side τ v = true → (N + (τ.2.2 v + k*P.st t (P.cl v))) % P.K ≠ _)
      refine ⟨by omega, fun hs => ?_⟩
      rw [hs] at a1
      have a1 : (N + (τ.2.2 v + k*P.st t (P.cl v))) % P.K + 1 = P.K ∨ (N + (τ.2.2 v + k*P.st t (P.cl v))) % P.K + 4 < P.K := a1
      omega
    · have a2 := d2 (i2.1 hi) v
      show Shape.dig P.K (P.cl v) (N + if P.cl v then X h else h - X h) ≠ _ ∧
        (P.cl v = true → (N + if P.cl v then X h else h - X h) % P.K ≠ _)
      refine ⟨by omega, fun hs => ?_⟩
      rw [hs] at a2 ⊢
      have a2 : (N + if true then X h else h - X h) % P.K = P.K - 3 := a2
      omega
    · obtain ⟨i, _, j, hj, rfl⟩ := i3.1 hi
      have a1 := d3 (i:=i) hj
      show Shape.dig P.K false (N + sp (i, j)) ≠ _ ∧ (false = true → _)
      exact ⟨by omega, fun h => (Bool.false_ne_true h).elim⟩
  · -- slots of later tiles
    rintro (⟨τ, k⟩ | h | s) hi v hv τ' hτ' v' hv' hs k' hk' hp
    · obtain ⟨⟨a1, a2⟩, _⟩ := i1.1 hi
      have a2 : k < k₁ := a2
      have hp : N + (τ.2.2 v + k*P.st t (P.cl v)) = τ'.2.2 v' + k'*P.st t (P.cl v') := hp
      obtain ⟨j, hj⟩ := hN1 (P.cl v)
      have h1 : τ.2.2 v + (j + k)*P.st t (P.cl v) = τ'.2.2 v' + k'*P.st t (P.cl v') := by
        rw [← hp, Nat.add_mul, ← hj]; ring
      obtain ⟨h2, h3⟩ := hT.lab τ a1 τ' hτ' v hv v' hv' hs.symm _ _ h1
      subst h2; subst h3
      have h4 := Nat.eq_of_mul_eq_mul_right (st0 _) (Nat.add_left_cancel h1)
      have h5 : j ≤ N := by
        have := Nat.le_mul_of_pos_right j (st0 (P.cl v)); omega
      omega
    · have a1 := d1' hτ' hv' k'
      have a2 := d2 (i2.1 hi) v
      have hs : P.side τ' v' = P.cl v := hs
      have hp : (N + if P.cl v then X h else h - X h) = τ'.2.2 v' + k'*P.st t (P.cl v') := hp
      rw [hs, ← hp, a2] at a1; omega
    · have a1 := d1' hτ' hv' k'
      obtain ⟨i, _, j, hj, rfl⟩ := i3.1 hi
      have a2 := d3 (i:=i) hj
      have hs : P.side τ' v' = false := hs
      have hp : N + sp (i, j) = τ'.2.2 v' + k'*P.st t (P.cl v') := hp
      rw [hs, ← hp, a2] at a1; omega
  · -- lengths
    have tr {τ : Shape.Tile V} {k h} (hi : (.inl (τ, k) : Itm V) ∈ Is) (hh : h ∈ Dh) {f : V × V} (hf : f ∈ P.Ed)
        (h1 : f.1 ∈ τ.2.1) (h2 : f.2 ∈ τ.2.1) (he : τ.2.2 f.1 + τ.2.2 f.2 + k*P.W t = h) : False := by
      obtain ⟨τ', k', h3, f', h4, h5, h6, h7⟩ := hDh.1 hh
      have h8 := hTk.1 (mem_filter.1 h3).1
      obtain ⟨h9, h10, _⟩ := uniq (i1.1 hi).1.1 h8.1 hf h4 h1 h2 h5 h6 (he.trans h7.symm)
      subst h9; subst h10
      exact (i1.1 hi).2 (mem_filter.1 h3).2
    rintro (⟨τ, k⟩ | h | s) hi (⟨τ', k'⟩ | h' | s') hi' f hf f' hf' h1 h2 h1' h2' he
    · have he : N + (τ.2.2 f.1 + k*P.st t (P.cl f.1)) + (N + (τ.2.2 f.2 + k*P.st t (P.cl f.2))) =
        N + (τ'.2.2 f'.1 + k'*P.st t (P.cl f'.1)) + (N + (τ'.2.2 f'.2 + k'*P.st t (P.cl f'.2))) := he
      rw [sum1 hf, sum1 hf'] at he
      obtain ⟨h3, h4, h5⟩ := uniq (i1.1 hi).1.1 (i1.1 hi').1.1 hf hf' h1 h2 h1' h2' (Nat.add_left_cancel he)
      subst h3; subst h4; exact ⟨rfl, h5⟩
    · exfalso
      have he : N + (τ.2.2 f.1 + k*P.st t (P.cl f.1)) + (N + (τ.2.2 f.2 + k*P.st t (P.cl f.2))) =
        (N + if P.cl f'.1 then X h' else h' - X h') + (N + if P.cl f'.2 then X h' else h' - X h') := he
      rw [edg hf' h1' h2', sum1 hf, sum2 (i2.1 hi')] at he
      exact tr hi (i2.1 hi') hf h1 h2 (Nat.add_left_cancel he)
    · exact (noe hf' h1' h2').elim
    · exfalso
      have he : (N + if P.cl f.1 then X h else h - X h) + (N + if P.cl f.2 then X h else h - X h) =
        N + (τ'.2.2 f'.1 + k'*P.st t (P.cl f'.1)) + (N + (τ'.2.2 f'.2 + k'*P.st t (P.cl f'.2))) := he
      rw [edg hf h1 h2, sum1 hf', sum2 (i2.1 hi)] at he
      exact tr hi' (i2.1 hi) hf' h1' h2' (Nat.add_left_cancel he).symm
    · have he : (N + if P.cl f.1 then X h else h - X h) + (N + if P.cl f.2 then X h else h - X h) =
        (N + if P.cl f'.1 then X h' else h' - X h') + (N + if P.cl f'.2 then X h' else h' - X h') := he
      rw [edg hf h1 h2, edg hf' h1' h2', sum2 (i2.1 hi), sum2 (i2.1 hi')] at he
      rw [Nat.add_left_cancel he, edg hf h1 h2, edg hf' h1' h2']
      exact ⟨rfl, rfl⟩
    · exact (noe hf' h1' h2').elim
    · exact (noe hf h1 h2).elim
    · exact (noe hf h1 h2).elim
    · exact (noe hf h1 h2).elim
  · -- lengths and branch leaves
    rintro (⟨τ, k⟩ | h | s) hi f hf h1 h2
    · obtain ⟨⟨a1, a2⟩, _⟩ := i1.1 hi
      have a2 : k < k₁ := a2
      show N + (τ.2.2 f.1 + k*P.st t (P.cl f.1)) + (N + (τ.2.2 f.2 + k*P.st t (P.cl f.2))) ∉ F ∧ _ ≤ N +
        (τ.2.2 f.1 + k*P.st t (P.cl f.1)) + (N + (τ.2.2 f.2 + k*P.st t (P.cl f.2))) ∧ N +
        (τ.2.2 f.1 + k*P.st t (P.cl f.1)) + (N + (τ.2.2 f.2 + k*P.st t (P.cl f.2))) < _
      rw [sum1 hf]
      refine ⟨fun h3 => FN h3 ⟨τ, a1, k, f, hf, h1, h2, rfl⟩, Nat.le_add_right _ _, ?_⟩
      have h7 := hM τ a1 _ h1
      have h8 := hM τ a1 _ h2
      have h9 : (k+1)*P.W t ≤ k₁*P.W t := Nat.mul_le_mul_right _ a2
      rw [Nat.add_mul, Nat.one_mul] at h9
      omega
    · have a1 := i2.1 hi
      rw [edg hf h1 h2]
      show (N + if P.cl e₀.1 then X h else h - X h) + (N + if P.cl e₀.2 then X h else h - X h) ∉ F ∧ _ ≤
        (N + if P.cl e₀.1 then X h else h - X h) + (N + if P.cl e₀.2 then X h else h - X h) ∧
        (N + if P.cl e₀.1 then X h else h - X h) + (N + if P.cl e₀.2 then X h else h - X h) < _
      rw [sum2 a1]
      exact ⟨fun h3 => FN h3 (Drp a1).1, Nat.le_add_right _ _, by have := (Drp a1).2; omega⟩
    · exact (noe hf h1 h2).elim
  · -- sides
    rintro (⟨τ, k⟩ | h | s) hi f hf h1 h2
    · show P.side τ f.1 ≠ P.side τ f.2
      unfold Shape.side
      rw [(P.bip _ hf).1, (P.bip _ hf).2]
      cases τ.1 <;> decide
    · show P.cl f.1 ≠ P.cl f.2
      rw [(P.bip _ hf).1, (P.bip _ hf).2]; decide
    · exact (noe hf h1 h2).elim
  · -- cover
    intro h h1 h2
    by_cases h3 : h + 1 = 2*N
    · exact .inl (hF.2 ⟨0, Nat.zero_le _, .inl rfl, by omega⟩)
    obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le (show 2*N ≤ h by omega)
    by_cases h4 : rp h'
    · right
      obtain ⟨τ, hτ, k, f, hf, h5, h6, h7⟩ := id h4
      have hk : k < k₁ := Nat.lt_of_mul_lt_mul_right (a:=P.W t) (by omega)
      by_cases h8 : hit (τ, k)
      · have h9 : h' ∈ Dh := hDh.2 ⟨τ, k, mem_filter.2 ⟨hTk.2 ⟨hτ, hk⟩, h8⟩, f, hf, h5, h6, h7⟩
        exact ⟨.inr (.inl h'), i2.2 h9, e₀, he₀, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), sum2 h9⟩
      · exact ⟨.inl (τ, k), i1.2 ⟨⟨hτ, hk⟩, h8⟩, f, hf, h5, h6, (sum1 hf).trans (by rw [h7])⟩
    · left
      have h5 : h' < 2*M := not_le.1 fun h5 => h4 (big h5)
      exact hF.2 ⟨h'+1, h5, .inr h4, by omega⟩
  · -- bounds
    rintro (⟨τ, k⟩ | h | s) hi v hv
    · obtain ⟨⟨a1, a2⟩, _⟩ := i1.1 hi
      have a2 : k < k₁ := a2
      have h7 := hM τ a1 _ hv
      have h9 : k*P.st t (P.cl v) ≤ k₁*P.W t := Nat.mul_le_mul a2.le (stW _)
      show N ≤ N + (τ.2.2 v + k*P.st t (P.cl v)) ∧ N + (τ.2.2 v + k*P.st t (P.cl v)) ≤ _
      omega
    · have h1 := (gX (i2.1 hi)).2
      have h2 := (Drp (i2.1 hi)).2
      show N ≤ (N + if P.cl v then X h else h - X h) ∧ (N + if P.cl v then X h else h - X h) ≤ _
      split <;> omega
    · obtain ⟨i, hi0, j, hj, rfl⟩ := i3.1 hi
      have h1 := (spb hi0 hj).2
      show N ≤ N + sp (i, j) ∧ N + sp (i, j) ≤ _
      omega
  · exact fun i hi j hj => i3.2 ⟨i, hi, j, hj, rfl⟩
  · exact fun s hs => i3.1 hs
  · refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
    · refine card_image_le.trans ((card_filter_le _ _).trans ?_)
      rw [card_product, card_range]
    · exact card_image_le.trans Dc
    · refine card_image_le.trans ?_
      rw [card_product, card_range, card_range]

end LargeTrees.Start
