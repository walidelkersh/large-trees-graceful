import LargeTrees.ManyLeaves.Placement
import LargeTrees.ManyLeaves.PortCore
import LargeTrees.ManyLeaves.PortStep
import LargeTrees.ManyLeaves.RowState

/-!
# Class 2, large sites: placement and port step for one tree

`Placed`: what `State.finish` needs to know about the core. **`one_tree`**: the core `C` of a rooted tree with anchors `u`, `v`, bare
sections `y` and sites `N ∪ Sp ∪ K` gets, after some leaves `Wl` at the sites are added, a `State` that is `Placed`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

/-- The labelled core, as `State.finish` needs it. `Xs`: sites, `Xc`: exceptional labels, `t`: label of the tag. -/
structure Placed (p : Fin n → Fin n) (u v : Fin n) (C Wl Xs : Finset (Fin n)) (P Bd : ℕ) (φ : Fin n → ℕ) (Δ : Finset ℕ) (lab lg : ℕ → ℕ)
    (H : Multiset ℕ) (g : Fin n → ℤ) (Xc : Finset ℕ) {L₁ q : ℕ} (D1 Z1 : Finset (ZMod L₁)) (D2 : Finset (ZMod q)) (Zn : ℤ → Prop)
    (t e₁ : ℕ) : Prop where
  st : State p u v (C ∪ Wl) P φ Δ lab lg H
  wl : ∀ y ∈ Wl, y ∉ C ∧ p y ∈ Xs
  sg : ∀ m ∈ Xs, (0 < g m ∧ (φ m : ℤ) = g m) ∨ (g m < 0 ∧ (φ m : ℤ) = P + g m)
  gb : ∀ m ∈ Xs, |g m| ≤ Bd
  d1 : ∀ m ∈ Xs, demand p C m ≤ demand p (C ∪ Wl) m + (C.filter fun c => p c = m).card + e₁
  d2 : ∀ x ∈ C, x ∉ Xs → demand p (C ∪ Wl) x = demand p C x
  d3 : ∀ x ∈ Wl, demand p (C ∪ Wl) x = 0
  xc : ∀ m ∈ Xc, (m : ZMod L₁) ∈ D1
  cl : ∀ z ∈ C ∪ Wl, z ≠ u → z ≠ v → φ z ∈ Xc ∨ ((φ z : ZMod L₁) ∈ D1 ∧ (φ z : ZMod q) ∈ D2) ∨
      ((φ z : ZMod L₁) ∈ Z1 ∧ (φ z : ZMod q) ≠ 0 ∧ Zn (φ z))
  dl : ∀ d ∈ Δ, (d ∈ Xc ∧ P - d ∈ Xc) ∨ ((d : ZMod L₁) ∈ D1 ∧ (d : ZMod q) ∈ D2)
  lgt : ∀ d ∈ Δ, lg d = P + d → d ≤ t
  le : ∀ y ∈ C ∪ Wl, φ y ≤ P + t
  hf : ∀ x ∈ Xs, 2 * L₁ ∣ φ x ∧ 0 < φ x ∧ φ x < P ∧ (φ x ≤ Bd ∨ P ≤ φ x + Bd) ∧ φ x / 2 ∈ Xc ∧
      (∀ y ∈ C ∪ Wl, 2 * φ y ≠ φ x ∧ 2 * len s(φ y, φ (p y)) ≠ φ x) ∧ ∀ d ∈ Δ, 2 * d ≠ φ x ∧ 2 * (P - d) ≠ φ x

set_option maxHeartbeats 2000000 in
theorem one_tree {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v) {u : Fin n} (huv : u ≠ v)
    {C X₀ S T : Finset (Fin n)} {tag : Fin n} {P : ℕ} {xl : ℕ → Fin n → ℕ} (hu : u ∈ C) (hv : v ∈ C) (hcl : ∀ x, T₀.p x ∈ C)
    (PD : PortData T₀.p u v C X₀ S T tag P xl)
    -- the sites
    {N Sp K : Finset (Fin n)} {o₁ o₂ : Fin n → Fin n} {x₀ : Fin n} {vec : Fin n → Fin n → ℤ} {wt : Fin n → ℤ}
    (hXs : ∀ m ∈ N ∪ Sp ∪ K, m ∈ C ∧ m ∉ X₀ ∧ m ≠ v ∧ m ≠ u)
    (St : Sites N Sp K (if tag = v then ∅ else {tag}) T₀.p o₁ o₂ x₀ vec wt)
    -- moduli and sections
    {L₁ q M w r : ℕ} (hL₁ : 0 < L₁) (hq : 0 < q) (hcop : Nat.Coprime 12 q) {R1 Z1 : Finset (ZMod L₁)} {D2 : Finset (ZMod q)}
    (h0 : 0 ∈ D2) (h2 : ∀ x, 2 * x ∈ D2 → x ∈ D2) (hn2 : ∀ x ∈ D2, -x ∈ D2)
    (hLM : L₁ * q ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w) {R Z : Finset (ZMod (L₁ * q))}
    (hRm : ∀ x ∈ R, ZMod.castHom (Dvd.intro _ rfl) (ZMod L₁) x ∈ R1 ∧ ZMod.castHom (Dvd.intro_left _ rfl) (ZMod q) x ∈ D2)
    (hZm : ∀ x ∈ Z, ZMod.castHom (Dvd.intro _ rfl) (ZMod L₁) x ∈ Z1 ∧ ZMod.castHom (Dvd.intro_left _ rfl) (ZMod q) x ≠ 0)
    (hR0 : 0 ∉ R1) (hZ0 : 0 ∉ Z1)
    (hR : ∀ V S : ZMod (L₁ * q), ∃ Y : ZMod (L₁ * q),
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hRZ : Disjoint R Z) (hZ2 : ∀ z ∈ Z, 2 * z ∈ Z) (hZn : ∀ z ∈ Z, -z ∈ Z)
    {a : ℕ → ℕ} (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod (L₁ * q)) ∈ Z)
    (hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    {Zn : ℤ → Prop} (hOcc : ∀ i < r, ∀ y : ℤ, Occ w M (a i) y → Zn y)
    (y : ℕ → ℕ → Fin n) (hy : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ u ∧ y i k ∉ X₀ ∧ y i k ≠ v ∧ y i k ∉ N ∪ Sp ∪ K)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20, y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → T₀.p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x, x ≠ v → T₀.p x = y i k → x = y i (k + 1))
    -- ordinary labels
    {Wb Tb s₀ : ℕ} (hs₀ : C.card ≤ s₀ + r * (2 * w + 18)) (Yr : Fin n → ZMod q) (hYr : ∀ s, Yr s ∈ D2) {b t' : ℤ} (ht4 : 4 ∣ t')
    (ht3 : ¬ 3 ∣ t') (ht0 : 0 < t') (htb : 2 * t' ≤ b) (htD : (t' : ZMod q) ∈ D2) (hbT : b ≤ q * Tb)
    (hTb : 4 * (s₀ + Wb * (2 * (N ∪ Sp ∪ K).card + 1)) ≤ Tb)
    -- scales, digits, converters
    {M₀ Q Yy Mv : ℤ} (hM₀ : 0 < M₀) (hQ : 0 < Q) (hMv : 0 < Mv) (hYM₀ : Yy ∣ M₀) (hYM : Yy ∣ Mv) (hMQ : ((M₀ * Q : ℤ) : ZMod q) = 1)
    (hqM : (q : ℤ) ∣ Mv) (h4M₀ : (4 * L₁ : ℤ) ∣ M₀) (h4Mv : (4 * L₁ : ℤ) ∣ Mv)
    {h : ℕ → ℕ} {ch rc Km : ℕ} (hh0 : h 0 = 1) (hpos : ∀ i, 0 < h i) (hchh : ∀ i, h (i + 1) ≤ ch * h i)
    (hbig : 14000 * (q * (q * Tb)) * Q < (ch * h rc : ℤ)) (hKm : 2 * (ch * (rc + 1)) + 4 ≤ Km)
    (conv : ℕ → Fin n) (hcv : ∀ i ≤ rc + 1, conv i ∈ K) (hcv0 : conv 0 = x₀) (η : Fin n → ℕ) (hη0 : ∀ m, m ∉ K → η m = 0) (hηx : η x₀ = 0)
    (hηc : ∀ i ≤ rc, η (conv (i + 1)) = h i) (hηi : ∀ x ∈ K, ∀ y ∈ K, Q ∣ (η x : ℤ) - η y → x = y)
    -- the values of the variables
    (ρ : Fin n → ℤ) (h4ρ : ∀ i ∈ vars N Sp x₀, (4 * L₁ : ℤ) ∣ ρ i) {Kx nY : ℕ} (hnY : (N ∪ Sp ∪ K).card + 1 ≤ nY)
    (hKx : 2 * (nY * (Km + 2) + 2) ^ 2 ≤ Kx) {S₀ : ℕ}
    (hS₀ : ∀ x : Fin n → ℤ, (∀ i ∈ vars N Sp x₀, ∃ k : ℕ, k ≤ Kx ∧ x i = ρ i + Mv * k) →
      ∀ m ∈ N ∪ Sp ∪ K, |M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i| ≤ S₀ ∧
        (0 < M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i → ¬ (8 * L₁ : ℤ) ∣ M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i))
    (hSb : 2 * S₀ + M₀ * Q * t' ≤ M₀ * Q * b) (hSW : 2 * S₀ < M₀ * Q * (12 * (q * Wb)))
    (hYr' : ∀ m ∈ N ∪ Sp ∪ K, ((M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * ρ i : ℤ) : ZMod q) - Yr m ∈ D2)
    (hR1 : ∀ m ∈ N ∪ Sp ∪ K, ¬ Yy ∣ ∑ i ∈ vars N Sp x₀, vec m i * ρ i)
    (hR2 : ∀ m ∈ N ∪ Sp ∪ K ∪ (if tag = v then ∅ else {tag}), ∀ k, 1 ≤ k → k ≤ 3 →
      ¬ Yy ∣ ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m k i * ρ i ∧ ∀ s ∈ N ∪ Sp ∪ K,
        ((m ∈ (if tag = v then ∅ else {tag} : Finset (Fin n)) → k = 1 → s ≠ o₁ m) →
          ¬ Yy ∣ ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m k i * ρ i - ∑ i ∈ vars N Sp x₀, vec s i * ρ i) ∧
        ¬ Yy ∣ ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m k i * ρ i + ∑ i ∈ vars N Sp x₀, vec s i * ρ i)
    (hcap : ∀ m ∈ N ∪ Sp ∪ K, (C.filter fun c => T₀.p c = m).card + nY * (Km + 1) ≤ demand T₀.p C m)
    -- sizes
    {s Wd t : ℕ} (ht : (t : ℤ) = M₀ * Q * t') (h4t : 4 * t < P) (htW : 4 * t ≤ Wd) (hs : 2 * s₀ + nY * (nY * (Km + 1)) ≤ s)
    (hG : 4 * (M₀ * Q * (14000 * (q * (q * Tb)) + t') + 4 * S₀) ≤ Wd) (hPL : 4 * (L₁ * q) ∣ P)
    (hW : L₁ * q * (1000 * (s + 6 * r + 1)) ≤ Wd) (hWP : 8 * Wd < P) (hU : (w + 9) * M + L₁ * q * (400 * (r + 1)) + 2 * Wd ≤ P)
    (hc : 2 * Wd + L₁ * q * (400 * (r + 1)) ≤ (w + 1) * M) :
    ∃ (x g : Fin n → ℤ) (Wl : Finset (Fin n)) (φ : Fin n → ℕ) (Δ : Finset ℕ) (lab lg : ℕ → ℕ) (H : Multiset ℕ) (Xc : Finset ℕ),
      Placed T₀.p u v C Wl (N ∪ Sp ∪ K) P S₀ φ Δ lab lg H g Xc (insert 0 R1) Z1 D2 Zn t (nY * (Km + 1)) ∧
      (∀ i ∈ vars N Sp x₀, ∃ k : ℕ, k ≤ Kx ∧ x i = ρ i + Mv * k) ∧
      (∀ m ∈ N ∪ Sp ∪ K, g m = M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i) ∧
      Xc.card ≤ 3 * (nY + nY * (Km + 1)) ∧
      r * (2 * w + 2) ≤ ((C ∪ Wl).filter fun x => (φ x : ZMod L₁) ∈ Z1).card := by
  classical
  obtain ⟨κ, hκ, hκp⟩ := exists_key T₀
  obtain ⟨X, hX⟩ : ∃ X, X = N ∪ Sp ∪ K := ⟨_, rfl⟩
  obtain ⟨Tg, hTg⟩ : ∃ Tg : Finset (Fin n), Tg = if tag = v then ∅ else {tag} := ⟨_, rfl⟩
  have mTg : ∀ x, x ∈ Tg ↔ x = tag ∧ tag ≠ v := fun x => by
    rw [hTg]; split_ifs with h1 <;> simp [h1]
  rw [← hTg] at St hR2
  have hTv : ∀ x ∈ T, x ≠ v := fun x hx e => by
    have := (PD.tagv ((PD.T1 x hx).symm.trans e)).2
    rw [this] at hx; exact not_mem_empty x hx
  have hTC : T ⊆ C := fun x hx => by rw [PD.T1 x hx]; exact PD.tagC
  have hXs' : ∀ m ∈ X, m ∈ C ∧ m ∉ X₀ ∧ m ≠ v ∧ m ≠ u := by rw [hX]; exact hXs
  have XS : ∀ m ∈ X, m ∉ S := fun m hm h1 => (hXs' m hm).2.1 (PD.SX h1)
  have Xtag : ∀ m ∈ X, m ≠ tag := fun m hm e => by
    by_cases h1 : tag = v
    · exact (hXs' m hm).2.2.1 (e.trans h1)
    · exact (hXs' m hm).2.1 (e ▸ PD.tagX h1)
  have XT : ∀ m ∈ X, m ∉ T := fun m hm h1 => Xtag m hm (PD.T1 m h1)
  have ytag : ∀ i < r, ∀ k < 2 * w + 20, y i k ≠ tag := fun i hi k hk e => by
    obtain ⟨-, -, h3, h4, -⟩ := hy i hi k hk
    by_cases h1 : tag = v
    · exact h4 (e.trans h1)
    · exact h3 (e ▸ PD.tagX h1)
  have yT : ∀ i < r, ∀ k < 2 * w + 20, y i k ∉ T := fun i hi k hk e => ytag i hi k hk (PD.T1 _ e)
  have yS : ∀ i < r, ∀ k < 2 * w + 20, y i k ∉ S := fun i hi k hk e => (hy i hi k hk).2.2.1 (PD.SX e)
  -- the reduced parent functions
  obtain ⟨p₁, p1, p2, p3, p4⟩ : ∃ p₁ : Fin n → Fin n, (∀ x ∈ T, p₁ x = v) ∧
      (∀ x, x ∉ T → T₀.p x = u → p₁ x = v) ∧ (∀ x, x ∉ T → T₀.p x ∈ S → p₁ x = tag) ∧
      ∀ x, x ∉ T → T₀.p x ≠ u → T₀.p x ∉ S → p₁ x = T₀.p x := by
    refine ⟨fun x => if x ∈ T then v else if T₀.p x = u then v else if T₀.p x ∈ S then tag else T₀.p x,
      fun x hx => if_pos hx, fun x hx e => ?_, fun x hx e => ?_, fun x hx e e' => ?_⟩
    · simp only; rw [if_neg hx, if_pos e]
    · simp only; rw [if_neg hx, if_neg fun e' : T₀.p x = u => PD.uS (e' ▸ e), if_pos e]
    · simp only; rw [if_neg hx, if_neg e, if_neg e']
  have p₁c : ∀ x, p₁ x = v ∨ p₁ x = tag ∨ (p₁ x = T₀.p x ∧ x ∉ T ∧ T₀.p x ≠ u ∧ T₀.p x ∉ S) := fun x => by
    by_cases h1 : x ∈ T
    · exact Or.inl (p1 x h1)
    by_cases h3 : T₀.p x = u
    · exact Or.inl (p2 x h1 h3)
    by_cases h4 : T₀.p x ∈ S
    · exact Or.inr (Or.inl (p3 x h1 h4))
    · exact Or.inr (Or.inr ⟨p4 x h1 h3 h4, h1, h3, h4⟩)
  obtain ⟨p₂, q1, q2⟩ : ∃ p₂ : Fin n → Fin n, (∀ i < r, p₂ (y i (2 * w + 19)) = v) ∧ ∀ x, (∀ i < r, x ≠ y i (2 * w + 19)) → p₂ x = p₁ x :=
    ⟨fun x => if ∃ i < r, x = y i (2 * w + 19) then v else p₁ x, fun i hi => if_pos ⟨i, hi, rfl⟩,
      fun x hx => if_neg fun ⟨i, hi, e⟩ => hx i hi e⟩
  have p₂c : ∀ x, p₂ x = v ∨ p₂ x = tag ∨ (p₂ x = T₀.p x ∧ T₀.p x ≠ u ∧ T₀.p x ∉ S) := fun x => by
    by_cases h1 : ∃ i < r, x = y i (2 * w + 19)
    · obtain ⟨i, hi, rfl⟩ := h1; exact Or.inl (q1 i hi)
    · rw [q2 x fun i hi e => h1 ⟨i, hi, e⟩]
      exact (p₁c x).imp id (Or.imp id fun h3 => ⟨h3.1, h3.2.2⟩)
  -- a child of a site keeps its parent
  have p₂X : ∀ x, x ∉ T → (∀ i < r, x ≠ y i (2 * w + 19)) → T₀.p x ∈ X → p₂ x = T₀.p x := fun x h1 h3 h4 => by
    rw [q2 x h3, p4 x h1 (hXs' _ h4).2.2.2 (XS _ h4)]
  have p₂X' : ∀ x, p₂ x ∈ X → T₀.p x = p₂ x := fun x h1 => by
    rcases p₂c x with h3 | h3 | h3
    · exact absurd h3 (hXs' _ h1).2.2.1
    · exact absurd h3 (Xtag _ h1)
    · exact h3.1.symm
  -- the tree without sections
  obtain ⟨C₂, mC₂⟩ : ∃ C₂ : Finset (Fin n), ∀ x, x ∈ C₂ ↔ (x ∈ C ∧ x ≠ u ∧ x ∉ S) ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1) :=
    ⟨C.filter fun x => (x ≠ u ∧ x ∉ S) ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1), fun x => by rw [mem_filter, and_assoc, and_assoc, and_assoc]⟩
  have C₂C : C₂ ⊆ C := fun x hx => ((mC₂ x).1 hx).1.1
  have vC₂ : v ∈ C₂ := (mC₂ v).2 ⟨⟨hv, huv.symm, PD.vS⟩, fun i hi k hk e => (hy i hi (k + 1) (by omega)).2.2.2.1 e.symm⟩
  have tagC₂ : tag ∈ C₂ := (mC₂ tag).2 ⟨⟨PD.tagC, PD.tagu, PD.tagS⟩, fun i hi k hk e => ytag i hi (k + 1) (by omega) e.symm⟩
  have XC₂ : X ⊆ C₂ := fun m hm => (mC₂ m).2 ⟨⟨(hXs' m hm).1, (hXs' m hm).2.2.2, XS m hm⟩, fun i hi k hk e =>
    (hy i hi (k + 1) (by omega)).2.2.2.2 (by rw [← e, ← hX]; exact hm)⟩
  have bare₁ : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x, x ≠ v → p₁ x = y i k → x = y i (k + 1) := fun i hi k hk x hxv e => by
    rcases p₁c x with h1 | h1 | ⟨h1, -⟩
    · exact absurd (e.symm.trans h1) (hy i hi k (by omega)).2.2.2.1
    · exact absurd (e.symm.trans h1) (ytag i hi k (by omega))
    · exact hbare i hi k hk x hxv (h1.symm.trans e)
  have hin₂ : ∀ x ∈ C₂, x ≠ v → p₂ x ∈ C₂ := fun x hx hxv => by
    rcases p₂c x with h1 | h1 | ⟨h1, h3, h4⟩
    · rw [h1]; exact vC₂
    · rw [h1]; exact tagC₂
    · by_cases h5 : ∃ i < r, x = y i (2 * w + 19)
      · obtain ⟨i, hi, rfl⟩ := h5; rw [q1 i hi]; exact vC₂
      refine (mC₂ _).2 ⟨⟨by rw [h1]; exact hcl x, by rw [h1]; exact h3, by rw [h1]; exact h4⟩, fun i hi k hk e => ?_⟩
      have h6 := hbare i hi (k + 1) (by omega) x hxv (h1.symm.trans e)
      by_cases h7 : k + 1 < 2 * w + 18
      · exact ((mC₂ x).1 hx).2 i hi (k + 1) h7 h6
      · exact h5 ⟨i, hi, by rw [h6]; congr 1; omega⟩
  -- the order of the reduced tree
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : Fin n → ℕ, κ₂ = fun x => if x = v then 0 else if x ∈ T then 1 else κ x + 2 := ⟨_, rfl⟩
  have κ₂i : Function.Injective κ₂ := fun x z e => by
    rw [hκ₂] at e
    simp only at e
    by_cases h1 : x = v <;> by_cases h2 : z = v
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at e; split_ifs at e
    · rw [if_neg h1, if_pos h2] at e; split_ifs at e
    · rw [if_neg h1, if_neg h2] at e
      by_cases h3 : x ∈ T <;> by_cases h4 : z ∈ T
      · rw [PD.T1 x h3, PD.T1 z h4]
      · rw [if_pos h3, if_neg h4] at e; omega
      · rw [if_neg h3, if_pos h4] at e; omega
      · rw [if_neg h3, if_neg h4] at e; exact hκ (by omega)
  have κ₂d : ∀ x, x ≠ v → κ₂ (p₂ x) < κ₂ x := fun x hxv => by
    have pos : 0 < κ₂ x := by rw [hκ₂]; simp only; rw [if_neg hxv]; split_ifs <;> omega
    have zv : κ₂ v = 0 := by rw [hκ₂]; simp
    by_cases h5 : ∃ i < r, x = y i (2 * w + 19)
    · obtain ⟨i, hi, rfl⟩ := h5; rw [q1 i hi, zv]; exact pos
    rw [q2 x fun i hi e => h5 ⟨i, hi, e⟩]
    by_cases hxT : x ∈ T
    · rw [p1 x hxT, zv]; exact pos
    have hκx := hκp x hxv
    by_cases h1 : T₀.p x = u
    · rw [p2 x hxT h1, zv]; exact pos
    rw [hκ₂]; simp only; rw [if_neg hxv, if_neg hxT]
    by_cases h2 : T₀.p x ∈ S
    · rw [p3 x hxT h2]
      rcases PD.ord _ h2 with h3 | h3
      · split_ifs <;> omega
      · have := hκp _ (fun e => PD.vS (e ▸ h2) : T₀.p x ≠ v)
        rw [← h3] at this
        split_ifs <;> omega
    · rw [p4 x hxT h1 h2]
      split_ifs <;> omega
  -- the sites with the reduced parents
  have St₂ : Sites N Sp K Tg p₂ o₁ o₂ x₀ vec wt :=
    { St with
      pS := fun m hm h1 => by
        have := p₂X' m (by rw [hX]; simp [h1]); rw [← this] at h1; exact St.pS m hm h1
      pK := fun m hm h1 => by
        have := p₂X' m (by rw [hX]; simp [h1]); rw [← this] at h1; exact St.pK m hm h1 }
  -- leaves at the sites
  obtain ⟨Lv, hLv⟩ : ∃ Lv : Fin n → Finset (Fin n), ∀ m, Lv m = if m ∈ X then univ.filter fun x => x ∉ C ∧ T₀.p x = m else ∅ := ⟨_, fun _ => rfl⟩
  have mLv : ∀ m x, x ∈ Lv m ↔ m ∈ X ∧ x ∉ C ∧ T₀.p x = m := fun m x => by rw [hLv]; split_ifs with h1 <;> simp [h1]
  have p₂L : ∀ x, x ∉ C → T₀.p x ∈ X → p₂ x = T₀.p x := fun x h1 h3 =>
    p₂X x (fun h4 => h1 (hTC h4)) (fun i hi e => h1 (e ▸ (hy i hi _ (by omega)).1)) h3
  have cY : (X ∪ Tg).card ≤ nY := by
    refine (card_union_le _ _).trans (le_trans (Nat.add_le_add_left ?_ _) (hX ▸ hnY))
    rw [hTg]; split_ifs <;> simp
  -- number of vertices outside the sections
  have cC₂ : C₂.card ≤ s₀ := by
    obtain ⟨In, hIn⟩ : ∃ In, In = (range r ×ˢ range (2 * w + 18)).image fun ik => y ik.1 (ik.2 + 1) := ⟨_, rfl⟩
    have h1 : In.card = r * (2 * w + 18) := by
      rw [hIn, card_image_of_injOn, card_product, card_range, card_range]
      rintro ⟨i, k⟩ hi ⟨i', k'⟩ hi' e
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hi hi'
      obtain ⟨e1, e2⟩ := hyinj i hi.1 (k + 1) (by omega) i' hi'.1 (k' + 1) (by omega) e
      rw [e1, Nat.succ_injective e2]
    have h3 : Disjoint C₂ In := disjoint_left.2 fun x hx h4 => by
      rw [hIn] at h4
      obtain ⟨⟨i, k⟩, h5, e⟩ := mem_image.1 h4
      simp only [mem_product, mem_range] at h5
      exact ((mC₂ x).1 hx).2 i h5.1 k h5.2 e.symm
    have h4 : C₂ ∪ In ⊆ C := union_subset C₂C fun x hx => by
      rw [hIn] at hx
      obtain ⟨⟨i, k⟩, h5, e⟩ := mem_image.1 hx
      simp only [mem_product, mem_range] at h5
      rw [← e]; exact (hy i h5.1 (k + 1) (by omega)).1
    have := card_le_card h4
    rw [card_union_of_disjoint h3, h1] at this
    omega
  have D0 : 0 < M₀ * Q := mul_pos hM₀ hQ
  have chC : ∀ m ∈ X, ((C₂ \ X).filter fun c => p₂ c = m).card ≤ (C.filter fun c => T₀.p c = m).card := fun m hm =>
    card_le_card fun c hc => by
      obtain ⟨h1, h3⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨C₂C (mem_sdiff.1 h1).1, by rw [p₂X' c (h3 ▸ hm), h3]⟩
  subst hX
  have cYK := Nat.mul_le_mul_right (Km + 1) cY
  have hTb' := le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right cC₂ (Wb * (2 * (N ∪ Sp ∪ K).card + 1)))) hTb
  have hKx' := le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right (Km + 2) cY) 2) 2)) hKx
  obtain ⟨x, g, f, Wl, Exc, x1, g1, g2, g3, g4, g5, g6, e1, e2, e3, e4, e5, e6⟩ := placement vC₂ hin₂ κ₂ κ₂i (fun x _ hx => κ₂d x hx) XC₂
    (fun h1 => (hXs v h1).2.2.1 rfl)
    (fun m hm => by obtain ⟨rfl, h1⟩ := (mTg m).1 hm; exact ⟨tagC₂, fun h3 => Xtag _ h3 rfl, h1⟩) St₂ hq hcop D2 h0 h2 Yr hYr ht4 ht3 ht0
    htb htD hbT hTb' hM₀ hQ hMv hYM₀ hYM hh0 hpos hchh hbig hKm conv hcv hcv0 η hη0 hηx hηc hηi ρ
    hKx' (S₀ := (S₀ : ℤ)) (fun x hx m hm => (hS₀ x hx m hm).1) hSb hSW hR1 (fun m hm _ _ => hR2 m hm) Lv
    (fun m x hx => by obtain ⟨h1, h3, h4⟩ := (mLv m x).1 hx; exact ⟨fun h5 => h3 (C₂C h5), by rw [p₂L x h3 (h4.symm ▸ h1), h4]⟩)
    (fun m hm => by
      have h1 : Lv m = univ.filter fun x => x ∉ C ∧ T₀.p x = m := by rw [hLv, if_pos hm]
      rw [h1]; exact (Nat.add_le_add (chC m hm) cYK).trans (hcap m hm))
  have cExc : Exc.card ≤ nY * (Km + 1) := e2.trans cYK
  have Wl1 : ∀ z ∈ Wl, z ∉ C ∧ T₀.p z ∈ N ∪ Sp ∪ K ∧ p₂ z = T₀.p z := fun z hz => by
    obtain ⟨h1, h3, h4⟩ := (mLv _ z).1 (g2 z hz).1; exact ⟨h3, h4 ▸ h1, h4.symm⟩
  have PD' := PD.extend (F := Wl) fun z hz => XS _ (Wl1 z hz).2.1
  have hS₁ : ∀ m ∈ N ∪ Sp ∪ K, |g m| ≤ S₀ ∧ (0 < g m → ¬ (8 * L₁ : ℤ) ∣ g m) := fun m hm => by rw [g3 m hm]; exact hS₀ x x1 m hm
  have WlT : ∀ z ∈ Wl, z ∉ T := fun z hz h1 => (Wl1 z hz).1 (hTC h1)
  -- casts
  have cL : ∀ m : ℕ, ZMod.castHom (Dvd.intro _ rfl : L₁ ∣ L₁ * q) (ZMod L₁) (m : ZMod (L₁ * q)) = m := fun m => map_natCast _ _
  have cq : ∀ m : ℕ, ZMod.castHom (Dvd.intro_left _ rfl : q ∣ L₁ * q) (ZMod q) (m : ZMod (L₁ * q)) = m := fun m => map_natCast _ _
  have h₁ : ∀ m : ℕ, (m : ZMod (L₁ * q)) ∈ R ∪ Z → ¬ L₁ ∣ m := fun m hm hd => by
    have h1 := (ZMod.natCast_zmod_eq_zero_iff_dvd m L₁).2 hd
    rcases mem_union.1 hm with h3 | h3
    · have := (hRm _ h3).1; rw [cL, h1] at this; exact hR0 this
    · have := (hZm _ h3).1; rw [cL, h1] at this; exact hZ0 this
  have g4L : ∀ z ∈ C₂ ∪ Wl, (4 * L₁ : ℤ) ∣ g z := e6 _ h4M₀ h4Mv h4ρ
  have tdvd : (4 * L₁ : ℤ) ∣ t := by rw [ht, mul_assoc]; exact h4M₀.mul_right _
  have tpos : 0 < t := by have := mul_pos D0 ht0; rw [← ht] at this; exact_mod_cast this
  have gord : ∀ z ∈ C₂ \ (N ∪ Sp ∪ K), (g z : ZMod q) ∈ D2 := fun z hz => by
    obtain ⟨h1, h3⟩ := g4 z hz
    rw [h1, Int.cast_mul, hMQ, one_mul]; exact h3
  have gtag : tag ≠ v → g tag = t := fun h1 => by
    rw [(g4 tag (mem_sdiff.2 ⟨tagC₂, fun h3 => Xtag _ h3 rfl⟩)).1, g5 tag ((mTg tag).2 ⟨rfl, h1⟩), ht]
  have g4W : ∀ z ∈ C₂ ∪ Wl, 4 * |g z| ≤ Wd := fun z hz => (mul_le_mul_of_nonneg_left (e5 z hz) (by norm_num)).trans hG
  -- the reduced core
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (C ∪ Wl) \ insert u S := ⟨_, rfl⟩
  have m₁ : ∀ x, x ∈ C₁ ↔ x ∈ C ∪ Wl ∧ x ≠ u ∧ x ∉ S := fun x => by
    rw [hC₁, mem_sdiff, mem_insert, not_or]
  have hins : insert u S ⊆ C ∪ Wl := insert_subset (mem_union_left _ hu) PD'.SC
  have hCC : (C ∪ Wl) \ C₁ = insert u S := by rw [hC₁, sdiff_sdiff_eq_self hins]
  have hv₁ : v ∈ C₁ := (m₁ v).2 ⟨mem_union_left _ hv, huv.symm, PD.vS⟩
  have htag₁ : tag ∈ C₁ := (m₁ tag).2 ⟨mem_union_left _ PD.tagC, PD.tagu, PD.tagS⟩
  have mC₂' : ∀ x, x ∈ C₂ ∪ Wl ↔ x ∈ C₁ ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1) := fun x => by
    rw [mem_union, mC₂, m₁, mem_union]
    constructor
    · rintro (⟨⟨h1, h3, h4⟩, h5⟩ | h1)
      · exact ⟨⟨Or.inl h1, h3, h4⟩, h5⟩
      · have h3 := (Wl1 x h1).1
        exact ⟨⟨Or.inr h1, fun e => h3 (e ▸ hu), fun e => h3 (PD.SC e)⟩, fun i hi k hk e => h3 (e ▸ (hy i hi _ (by omega)).1)⟩
    · rintro ⟨⟨h1 | h1, h3, h4⟩, h5⟩
      · exact Or.inl ⟨⟨h1, h3, h4⟩, h5⟩
      · exact Or.inr h1
  have cWl : Wl.card ≤ s₀ + nY * (nY * (Km + 1)) := by
    have h1 : Wl.card = ∑ m ∈ N ∪ Sp ∪ K, (Wl.filter fun z => p₂ z = m).card := card_eq_sum_card_fiberwise fun z hz => (g2 z hz).2
    have h3 : ∑ m ∈ N ∪ Sp ∪ K, ((C₂ \ (N ∪ Sp ∪ K)).filter fun c => p₂ c = m).card ≤ C₂.card := by
      rw [← card_biUnion fun a _ b _ hab => disjoint_left.2 fun z h1 h3 => hab ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h3).2)]
      exact card_le_card fun z hz => by
        obtain ⟨m, -, h1⟩ := mem_biUnion.1 hz
        exact (mem_sdiff.1 (mem_filter.1 h1).1).1
    have h4 := sum_le_sum e4
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h4
    have h5 : (N ∪ Sp ∪ K).card * ((N ∪ Sp ∪ K ∪ Tg).card * (Km + 1)) ≤ nY * (nY * (Km + 1)) := Nat.mul_le_mul (by omega) cYK
    omega
  have cC₁ : C₁.card ≤ s + r * (2 * w + 18) := by
    have h1 : C₁.card ≤ (C ∪ Wl).card := card_le_card fun z hz => ((m₁ z).1 hz).1
    have h3 := card_union_le C Wl
    omega
  have hE := PD'.lab t tpos h4t
  obtain ⟨φ, Δ, lab, lg, H, st, f1, f2, f3, f4, f5, f6⟩ := port_core T₀ u (C ∪ Wl) C₁ T p₁ tag (xl t) (mem_union_left _ hu)
    (fun e => ((m₁ u).1 e).2.1 rfl) hv₁ (fun x hx => ((m₁ x).1 hx).1) (fun x => mem_union_left _ (hcl x)) (fun x hx hxv => by
      rcases p₁c x with h1 | h1 | ⟨h1, -, h3, h4⟩
      · rw [h1]; exact hv₁
      · rw [h1]; exact htag₁
      · rw [h1]; exact (m₁ _).2 ⟨mem_union_left _ (hcl x), h3, h4⟩)
    (Nat.mul_pos hL₁ hq) rfl D2 h0 h2 hn2 hLM hM hw hw5 R Z hR hRZ hZ2 hZn h₁ a ha hainj hcls y
    (fun i hi k hk => by obtain ⟨h1, h3, -, h4, -⟩ := hy i hi k hk; exact ⟨(m₁ _).2 ⟨mem_union_left _ h1, h3, yS i hi k hk⟩, h4⟩) hyinj
    (fun i hi k hk => by
      obtain ⟨-, h3, h4, -⟩ := hy i hi k (by omega)
      rw [p4 _ (yT i hi _ hk) (by rw [hch i hi k hk]; exact h3) (by rw [hch i hi k hk]; exact yS i hi k (by omega)), hch i hi k hk])
    (fun i hi k hk x _ hxv e => bare₁ i hi k hk x hxv e) mC₂' ⟨q1, q2⟩ g1 g4L
    (fun i hi => by
      have key : ∀ k < 2 * w + 20, (∀ k' < 2 * w + 18, k ≠ k' + 1) → y i k ∈ C₂ \ (N ∪ Sp ∪ K) := fun k hk h1 => by
        obtain ⟨b1, b2, b3, b4, b5⟩ := hy i hi k hk
        exact mem_sdiff.2 ⟨(mC₂ _).2 ⟨⟨b1, b2, yS i hi k hk⟩, fun i' hi' k' hk' e =>
          h1 k' hk' (hyinj i hi k hk i' hi' (k' + 1) (by omega) e).2⟩, b5⟩
      exact ⟨gord _ (key 0 (by omega) fun _ _ => by omega), gord _ (key (2 * w + 19) (by omega) fun _ _ => by omega)⟩)
    g4W tpos h4t (by have : (L₁ : ℤ) ∣ t := (Dvd.intro_left _ rfl).trans tdvd; exact_mod_cast this)
    (fun _ h1 => ⟨mem_union_left _ tagC₂, gtag h1⟩) (fun x hx => ⟨PD.T1 x hx, PD.T1 x hx ▸ htag₁, hTv x hx, p1 x hx⟩)
    hE.1 (by rw [hCC]; exact hE.2.1) (fun x hx hxu => by
      rw [hCC] at hx
      have hxS := (mem_insert.1 hx).resolve_left hxu
      exact ⟨htag₁, fun e => by rw [(PD.tagv e).1] at hxS; exact not_mem_empty x hxS, hE.2.2 x hxS⟩)
    (fun x hx hxv hxT => by
      obtain ⟨h1, h2, h3⟩ := (m₁ x).1 hx
      by_cases h4 : T₀.p x = u
      · exact Or.inr (Or.inl ⟨h4, p2 x hxT h4⟩)
      by_cases h5 : T₀.p x ∈ S
      · refine Or.inr (Or.inr ⟨?_, h4, p3 x hxT h5, PD'.par x h1 hxv h2 h3 hxT h5 t⟩)
        rw [hCC]; exact mem_insert_of_mem h5
      · exact Or.inl ⟨(m₁ _).2 ⟨mem_union_left _ (hcl x), h4, h5⟩, p4 x hxT h4 h5⟩)
    (fun φ f1 f2 f3 => by
      rw [hCC] at f3 ⊢
      rw [erase_insert PD.uS]
      exact PD'.bal t tpos h4t φ f1 (f2 htag₁) f3)
    cC₁ hPL hW hWP hU hc
  -- sizes and residues of the labels
  have P4 : 4 * L₁ ∣ P := (Dvd.intro q (by ring)).trans hPL
  have PL : (P : ZMod L₁) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 ((Dvd.intro_left _ rfl).trans P4)
  have Pq : (P : ZMod q) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 ((Dvd.intro_left (4 * L₁) (by ring)).trans hPL)
  have t4 : 4 * L₁ ∣ t := by exact_mod_cast tdvd
  have S16 : 16 * S₀ ≤ Wd := by
    have h1 : (0:ℤ) ≤ M₀ * Q * (14000 * (q * (q * Tb)) + t') := mul_nonneg D0.le (by positivity)
    have : (16 * S₀ : ℤ) ≤ Wd := by linarith
    exact_mod_cast this
  have nat4 : ∀ z ∈ C₂ ∪ Wl, 4 * L₁ ∣ (g z).natAbs := fun z hz => Int.natCast_dvd.1 (by push_cast; exact g4L z hz)
  have fg : ∀ z ∈ C₂ ∪ Wl, z ≠ v → (φ z = (g z).natAbs ∨ φ z + (g z).natAbs = P) ∧ 4 * (g z).natAbs ≤ Wd ∧ 0 < (g z).natAbs := fun z hz hzv => by
    have h1 := g4W z hz
    rw [Int.abs_eq_natAbs] at h1
    rcases f1 z hz hzv with h3 | h3 <;> omega
  have XC : ∀ z ∈ N ∪ Sp ∪ K, z ∈ C₂ ∪ Wl ∧ z ≠ v := fun z hz => ⟨mem_union_left _ (XC₂ hz), (hXs z hz).2.2.1⟩
  have EC : ∀ z ∈ N ∪ Sp ∪ K ∪ Exc, z ∈ C₂ ∪ Wl ∧ z ≠ v := fun z hz => (mem_union.1 hz).elim (XC z) fun h1 =>
    ⟨mem_union_right _ (e1 h1), fun e => (Wl1 z (e1 h1)).1 (e ▸ hv)⟩
  have nD : ∀ z, (g z : ZMod q) ∈ D2 → ((g z).natAbs : ZMod q) ∈ D2 := fun z hz => by
    rcases Int.natAbs_eq (g z) with h1 | h1
    · rw [h1, Int.cast_natCast] at hz; exact hz
    · rw [h1, Int.cast_neg, Int.cast_natCast] at hz; have := hn2 _ hz; rwa [neg_neg] at this
  have pD : ∀ m k : ℕ, m = k ∨ m + k = P → (k : ZMod q) ∈ D2 → (m : ZMod q) ∈ D2 := fun m k h1 h3 => by
    rcases h1 with rfl | h1
    · exact h3
    · have : (m : ZMod q) + k = 0 := by rw [← Pq, ← h1, Nat.cast_add]
      rw [eq_neg_of_add_eq_zero_left this]; exact hn2 _ h3
  have pL : ∀ m k : ℕ, m = k ∨ m + k = P → L₁ ∣ k → (m : ZMod L₁) = 0 := fun m k h1 h3 => by
    have h3 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 h3
    rcases h1 with rfl | h1
    · exact h3
    · rw [← PL, ← h1, Nat.cast_add, h3, add_zero]
  have L4 : ∀ {k : ℕ}, 4 * L₁ ∣ k → L₁ ∣ k := fun h1 => (Dvd.intro_left _ rfl).trans h1
  have tD : (t : ZMod q) ∈ D2 := by
    have : ((t : ℤ) : ZMod q) = t' := by rw [ht, Int.cast_mul, hMQ, one_mul]
    rw [← Int.cast_natCast, this]; exact htD
  have gD : ∀ z ∈ C₂ ∪ Wl, z ∉ N ∪ Sp ∪ K ∪ Exc → (g z : ZMod q) ∈ D2 := fun z hz hzE => by
    rw [mem_union (s := N ∪ Sp ∪ K), not_or] at hzE
    rcases mem_union.1 hz with h1 | h1
    · exact gord z (mem_sdiff.2 ⟨h1, hzE.1⟩)
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := e3 z h1 hzE.2
    have hp := (g2 z h1).2
    have h3 : (g c : ZMod q) = Yr (p₂ z) := by
      rw [(g4 c c1).1, Int.cast_mul, hMQ, one_mul, g6 c c1 c2 c3 (c4 ▸ hp), c4]
    have h4 : (g (p₂ z) : ZMod q) = ((M₀ * η (p₂ z) - ∑ i ∈ vars N Sp x₀, vec (p₂ z) i * ρ i : ℤ) : ZMod q) := by
      rw [g3 _ hp, ZMod.intCast_eq_intCast_iff_dvd_sub]
      have h5 : M₀ * η (p₂ z) - ∑ i ∈ vars N Sp x₀, vec (p₂ z) i * ρ i - (M₀ * η (p₂ z) - ∑ i ∈ vars N Sp x₀, vec (p₂ z) i * x i) =
          ∑ i ∈ vars N Sp x₀, vec (p₂ z) i * (x i - ρ i) := by
        simp only [mul_sub, sum_sub_distrib]; ring
      rw [h5]
      refine dvd_sum fun i hi => ?_
      obtain ⟨k, -, h6⟩ := x1 i hi
      rw [h6, add_sub_cancel_left]; exact (hqM.mul_right _).mul_left _
    rw [c5, Int.cast_sub, h3, h4]; exact hYr' _ hp
  -- no label is half of a site label
  obtain ⟨Gd, hGd⟩ : ∃ Gd : ℕ → Prop, ∀ m, Gd m ↔ ((4 * L₁ ∣ m ∧ (4 * m ≤ Wd ∨ 4 * P ≤ 4 * m + Wd)) ∨
      (∃ d, (m = d ∨ m + d = P) ∧ Wd ≤ 4 * d ∧ 4 * d < P) ∨ ¬ L₁ ∣ m) := ⟨_, fun _ => Iff.rfl⟩
  have site : ∀ z ∈ N ∪ Sp ∪ K, 4 * L₁ ∣ φ z ∧ 0 < φ z ∧ φ z < P ∧ (φ z ≤ S₀ ∨ P ≤ φ z + S₀) := fun z hz => by
    obtain ⟨h1, h3⟩ := XC z hz
    obtain ⟨a1, a2, a3⟩ := fg z h1 h3
    have a4 := (hS₁ z hz).1
    rw [Int.abs_eq_natAbs] at a4
    have a5 := nat4 z h1
    refine ⟨?_, by omega, by omega, by omega⟩
    rcases a1 with e | e
    · rw [e]; exact a5
    · exact (Nat.dvd_add_left a5).1 (e ▸ P4)
  have gd : ∀ m, Gd m → ∀ z ∈ N ∪ Sp ∪ K, 2 * m ≠ φ z := fun m hm z hz e => by
    obtain ⟨h1, h3⟩ := XC z hz
    obtain ⟨b1, b2, b3, b4⟩ := site z hz
    obtain ⟨a4, a5⟩ := hS₁ z hz
    rw [Int.abs_eq_natAbs] at a4
    rcases (hGd m).1 hm with ⟨c1, c2⟩ | ⟨d, d1, d2, d3⟩ | c1
    · rcases f1 z h1 h3 with ⟨a6, a7⟩ | ⟨a6, a7⟩
      · obtain ⟨c, rfl⟩ := c1
        refine a5 a6 ⟨c, ?_⟩
        rw [← a7, ← e]; push_cast; ring
      · omega
    · rcases f1 z h1 h3 with ⟨a6, a7⟩ | ⟨a6, a7⟩ <;> omega
    · refine c1 (Nat.dvd_of_mul_dvd_mul_left two_pos ?_)
      rw [e]; exact (Dvd.intro_left 2 (by ring)).trans b1
  have hSt : ∀ z ∈ S, φ z = P + t ∨ φ z + t = P := fun z hz => by
    rw [f2 z (by rw [hCC]; exact mem_insert_of_mem hz)]
    exact (hE.2.2 z hz).imp id fun h1 => h1.2
  have cR : ∀ m : ℕ, (m : ZMod (L₁ * q)) ∈ R → (m : ZMod L₁) ∈ R1 ∧ (m : ZMod q) ∈ D2 := fun m hm => by
    have := hRm _ hm; rwa [cL, cq] at this
  have cZ : ∀ m : ℕ, (m : ZMod (L₁ * q)) ∈ Z → (m : ZMod L₁) ∈ Z1 ∧ (m : ZMod q) ≠ 0 := fun m hm => by
    have := hZm _ hm; rwa [cL, cq] at this
  have lG : ∀ z ∈ C ∪ Wl, z ≠ u → Gd (φ z) := fun z hz hzu => by
    rw [hGd]
    by_cases hzv : z = v
    · rw [hzv, st.φv]; exact Or.inl ⟨P4, Or.inr (by omega)⟩
    by_cases hzS : z ∈ S
    · refine Or.inl ⟨?_, ?_⟩
      · rcases hSt z hzS with e | e
        · rw [e]; exact dvd_add P4 t4
        · exact (Nat.dvd_add_left t4).1 (e ▸ P4)
      · rcases hSt z hzS with e | e <;> omega
    rcases f5 z ((m₁ z).2 ⟨hz, hzu, hzS⟩) hzv with h1 | ⟨d, d1, -, -, d4, d5⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · obtain ⟨a1, a2, a3⟩ := fg z h1 hzv
      refine Or.inl ⟨?_, by omega⟩
      rcases a1 with e | e
      · rw [e]; exact nat4 z h1
      · exact (Nat.dvd_add_left (nat4 z h1)).1 (e ▸ P4)
    · exact Or.inr (Or.inl ⟨d, d1, d4, d5⟩)
    · exact Or.inr (Or.inr (h₁ _ (mem_union_left _ h1)))
    · exact Or.inr (Or.inr (h₁ _ (mem_union_right _ h1)))
  have dG : ∀ d ∈ Δ, Gd d ∧ Gd (P - d) := fun d hd => by
    obtain ⟨d0, d1, -, -, d5⟩ := f4 d hd
    rw [hGd, hGd]
    rcases d5 with ⟨z, h1, h3, rfl⟩ | ⟨-, h1⟩
    · obtain ⟨-, a2, a3⟩ := fg z h1 h3
      exact ⟨Or.inl ⟨nat4 z h1, Or.inl a2⟩, Or.inl ⟨Nat.dvd_sub P4 (nat4 z h1), Or.inr (by omega)⟩⟩
    · exact ⟨Or.inr (Or.inl ⟨d, Or.inl rfl, h1, d1⟩), Or.inr (Or.inl ⟨d, Or.inr (by omega), h1, d1⟩)⟩
  -- exceptional labels
  obtain ⟨Xc, hXc⟩ : ∃ Xc : Finset ℕ, Xc = ((N ∪ Sp ∪ K ∪ Exc).image fun z => (g z).natAbs) ∪ ((N ∪ Sp ∪ K ∪ Exc).image fun z => P - (g z).natAbs) ∪
      (N ∪ Sp ∪ K).image fun z => φ z / 2 := ⟨_, rfl⟩
  have mE : ∀ z ∈ N ∪ Sp ∪ K ∪ Exc, (g z).natAbs ∈ Xc ∧ P - (g z).natAbs ∈ Xc := fun z hz => by
    rw [hXc]
    exact ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hz)), mem_union_left _ (mem_union_right _ (mem_image.2 ⟨z, hz, rfl⟩))⟩
  have cnt : ∀ m ∈ N ∪ Sp ∪ K, demand T₀.p C m ≤ demand T₀.p (C ∪ Wl) m + (Wl.filter fun z => p₂ z = m).card := fun m _ => by
    unfold demand
    refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
    obtain ⟨-, h1, h3⟩ := mem_filter.1 hz
    by_cases h4 : z ∈ Wl
    · exact mem_union_right _ (mem_filter.2 ⟨h4, by rw [(Wl1 z h4).2.2, h3]⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun h5 => (mem_union.1 h5).elim h1 h4, h3⟩)
  have z0 : ((0 : ℕ) : ZMod L₁) ∈ insert 0 R1 := by rw [Nat.cast_zero]; exact mem_insert_self _ _
  refine ⟨x, g, Wl, φ, Δ, lab, lg, H, Xc, ⟨st, fun z hz => ⟨(Wl1 z hz).1, (Wl1 z hz).2.1⟩, fun m hm => f1 m (XC m hm).1 (XC m hm).2, fun m hm => (hS₁ m hm).1, fun m hm => ?_,
    fun z hz hzX => ?_, fun z hz => ?_, fun m hm => ?_, fun z hz hzu hzv => ?_, fun d hd => ?_, fun d hd e => ((f4 d hd).2.2.2.1 e).le, fun z hz => ?_,
    fun z hz => ?_⟩, x1, g3, ?_, ?_⟩
  · have h1 := cnt m hm
    have h3 := e4 m hm
    have h4 := chC m hm
    omega
  · unfold demand
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_union, not_or]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, fun h4 => hzX (h3 ▸ (Wl1 c h4).2.1)⟩, h3⟩⟩
  · unfold demand
    rw [filter_eq_empty_iff.2 fun c _ ⟨_, h1⟩ => (Wl1 z hz).1 (h1 ▸ hcl c), card_empty]
  · rw [hXc, mem_union, mem_union] at hm
    have : (m : ZMod L₁) = 0 := by
      rcases hm with (h1 | h1) | h1
      · obtain ⟨z, h3, rfl⟩ := mem_image.1 h1
        exact pL _ _ (Or.inl rfl) (L4 (nat4 z (EC z h3).1))
      · obtain ⟨z, h3, rfl⟩ := mem_image.1 h1
        have := (fg z (EC z h3).1 (EC z h3).2).2.1
        exact pL _ _ (Or.inr (by omega)) (L4 (nat4 z (EC z h3).1))
      · obtain ⟨z, h3, rfl⟩ := mem_image.1 h1
        obtain ⟨c, hc⟩ := (site z h3).1
        rw [show φ z / 2 = L₁ * (2 * c) by rw [hc]; exact Nat.div_eq_of_eq_mul_right two_pos (by ring)]
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [this]; exact mem_insert_self _ _
  · by_cases hzS : z ∈ S
    · have h1 : (φ z : ZMod L₁) = 0 ∧ (φ z : ZMod q) ∈ D2 := by
        rcases hSt z hzS with e | e
        · rw [e, Nat.cast_add, Nat.cast_add, PL, Pq, zero_add, zero_add]
          exact ⟨(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 (L4 t4), tD⟩
        · exact ⟨pL _ _ (Or.inr e) (L4 t4), pD _ _ (Or.inr e) tD⟩
      exact Or.inr (Or.inl ⟨by rw [h1.1]; exact mem_insert_self _ _, h1.2⟩)
    rcases f5 z ((m₁ z).2 ⟨hz, hzu, hzS⟩) hzv with h1 | ⟨d, d1, d2, d3, -, -⟩ | ⟨h1, -⟩ | ⟨h1, -, -, i, hi, h3⟩
    · obtain ⟨a1, -, -⟩ := fg z h1 hzv
      by_cases hzE : z ∈ N ∪ Sp ∪ K ∪ Exc
      · left
        rcases a1 with e | e
        · rw [e]; exact (mE z hzE).1
        · rw [show φ z = P - (g z).natAbs by omega]; exact (mE z hzE).2
      · exact Or.inr (Or.inl ⟨by rw [pL _ _ a1 (L4 (nat4 z h1))]; exact mem_insert_self _ _, pD _ _ a1 (nD z (gD z h1 hzE))⟩)
    · exact Or.inr (Or.inl ⟨by rw [pL _ _ d1 ((Dvd.intro_left _ rfl).trans d2)]; exact mem_insert_self _ _, pD _ _ d1 d3⟩)
    · exact Or.inr (Or.inl ⟨mem_insert_of_mem (cR _ h1).1, (cR _ h1).2⟩)
    · exact Or.inr (Or.inr ⟨(cZ _ h1).1, (cZ _ h1).2, hOcc i hi _ h3⟩)
  · obtain ⟨-, -, d3, -, d5⟩ := f4 d hd
    have h1 : (d : ZMod L₁) ∈ insert 0 R1 := by rw [pL d d (Or.inl rfl) ((Dvd.intro_left _ rfl).trans d3)]; exact mem_insert_self _ _
    rcases d5 with ⟨z, h3, h4, rfl⟩ | ⟨h3, -⟩
    · by_cases hzE : z ∈ N ∪ Sp ∪ K ∪ Exc
      · exact Or.inl (mE z hzE)
      · exact Or.inr ⟨h1, nD z (gD z h3 hzE)⟩
    · exact Or.inr ⟨h1, h3⟩
  · by_cases hzu : z = u
    · rw [hzu, st.φu]; exact Nat.zero_le _
    by_cases hzv : z = v
    · rw [hzv, st.φv]; exact Nat.le_add_right _ _
    by_cases hzS : z ∈ S
    · rcases hSt z hzS with e | e <;> omega
    rcases f5 z ((m₁ z).2 ⟨hz, hzu, hzS⟩) hzv with h1 | ⟨d, d1, -, -, d4, d5⟩ | ⟨-, -, h1⟩ | ⟨-, -, h1, -⟩
    · obtain ⟨a1, a2, a3⟩ := fg z h1 hzv; omega
    · omega
    · omega
    · omega
  · obtain ⟨b1, b2, b3, b4⟩ := site z hz
    refine ⟨(Dvd.intro_left 2 (by ring)).trans b1, b2, b3, b4, by rw [hXc]; exact mem_union_right _ (mem_image_of_mem _ hz), fun c hc => ⟨?_, ?_⟩,
      fun d hd => ⟨gd _ (dG d hd).1 z hz, gd _ (dG d hd).2 z hz⟩⟩
    · by_cases hcu : c = u
      · rw [hcu, st.φu]; omega
      · exact gd _ (lG c hc hcu) z hz
    · by_cases hcv : c = v
      · rw [hcv, T₀.top, len_mk]; omega
      rcases (st.mem_len _).1 (Multiset.mem_map.2 ⟨c, mem_erase.2 ⟨hcv, hc⟩, rfl⟩) with h1 | ⟨d, h1, h3⟩
      · obtain ⟨c', h3, h4⟩ := (st.mem_rank _).2 (Or.inl h1)
        rw [← h4]; exact gd _ (lG c' (mem_of_mem_erase h3) (ne_of_mem_erase h3)) z hz
      · rw [← h3]
        rcases st.hlg d h1 with e | e | e <;> rw [e]
        · exact gd _ (dG d h1).1 z hz
        · exact gd _ (dG d h1).2 z hz
        · omega
  · have c1 : (N ∪ Sp ∪ K ∪ Exc).card ≤ nY + nY * (Km + 1) := (card_union_le _ _).trans (Nat.add_le_add (by omega) cExc)
    rw [hXc]
    refine (card_union_le _ _).trans ?_
    have c2 := card_union_le ((N ∪ Sp ∪ K ∪ Exc).image fun z => (g z).natAbs) ((N ∪ Sp ∪ K ∪ Exc).image fun z => P - (g z).natAbs)
    have c3 := card_image_le (s := N ∪ Sp ∪ K ∪ Exc) (f := fun z => (g z).natAbs)
    have c4 := card_image_le (s := N ∪ Sp ∪ K ∪ Exc) (f := fun z => P - (g z).natAbs)
    have c5 := card_image_le (s := N ∪ Sp ∪ K) (f := fun z => φ z / 2)
    omega
  · refine f6.trans (card_le_card fun z hz => ?_)
    obtain ⟨h1, -, h3⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨((m₁ z).1 h1).1, (cZ _ h3).1⟩

end LargeTrees.ManyLeaves
