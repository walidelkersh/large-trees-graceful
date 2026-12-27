import LargeTrees.ManyLeaves.FinishState
import LargeTrees.ManyLeaves.OneLargeTree

/-!
# Class 2, large sites: the row system of a placed core

`Batches`: every batch `k < K` has seven sites for each class of `D2`, one normal site and three surplus sites, with the vectors of
their labels. **`Placed.graceful`**: a placed core with batches and enough leaves gives a graceful tree.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

theorem sum_single_mul {I : Finset (Fin n)} {a : Fin n} (ha : a ∈ I) (c : ℤ) (x : Fin n → ℤ) :
    ∑ i ∈ I, (Pi.single a c : Fin n → ℤ) i * x i = c * x a := by
  rw [sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) fun h => absurd ha h, Pi.single_eq_same]

/-- The batches of sites. `ow`: batch and type of a site. `ρ`: start values of the variables, `V`: bound for the variables. -/
structure Batches (N Sp : Finset (Fin n)) (vec : Fin n → Fin n → ℤ) (ρ : Fin n → ℤ) {q : ℕ} (K : ℕ) (D2 : Finset (ZMod q)) (τ : ZMod q → ZMod q)
    (ref : ZMod q → ℕ → Fin 7 → Fin n) (nor : ℕ → Fin n) (sur : ℕ → Fin 3 → Fin n) (ow : Fin n → ℕ × Option (Option (ZMod q)))
    (R V : ℤ) : Prop where
  refS : ∀ k < K, ∀ c ∈ D2, ∀ j, ref c k j ∈ Sp ∧ ow (ref c k j) = (k, some (some c))
  norN : ∀ k < K, nor k ∈ N ∧ ow (nor k) = (k, none)
  surS : ∀ k < K, ∀ j, sur k j ∈ Sp ∧ ow (sur k j) = (k, some none)
  r0 : ∀ k < K, ∀ c ∈ D2, vec (ref c k 0) = Pi.single (ref c k 0) (-1)
  r1 : ∀ k < K, ∀ c ∈ D2, vec (ref c k 1) = Pi.single (ref c k 1) 1
  r2 : ∀ k < K, ∀ c ∈ D2, vec (ref c k 2) = Pi.single (ref c k 2) 1
  r3 : ∀ k < K, ∀ c ∈ D2, vec (ref c k 3) = Pi.single (ref c k 1) 1 + Pi.single (ref c k 2) 1
  r4 : ∀ k < K, ∀ c ∈ D2, vec (ref c k 4) = Pi.single (ref c k 1) 1 + Pi.single (ref c k 2) 1 + Pi.single (ref c k 0) (-1)
  r5 : ∀ k < K, ∀ c ∈ D2, vec (ref c k 5) = Pi.single (ref c k 1) 1 + Pi.single (ref c k 2) 1 + Pi.single (ref c k 0) 1
  r6 : ∀ k < K, ∀ c ∈ D2, vec (ref c k 6) = Pi.single (ref c k 6) 1
  s0 : ∀ k < K, vec (sur k 0) = Pi.single (sur k 0) (-1)
  s1 : ∀ k < K, vec (sur k 1) = Pi.single (sur k 1) 1
  s2 : ∀ k < K, vec (sur k 2) = Pi.single (sur k 1) 1 + Pi.single (sur k 0) ((q : ℤ) - 1)
  nv : ∀ k < K, vec (nor k) = Pi.single (nor k) 1
  c0 : ∀ k < K, ∀ c ∈ D2, (ρ (ref c k 0) : ZMod q) = τ c ∧ (ρ (ref c k 1) : ZMod q) = 2 * τ c ∧ (ρ (ref c k 2) : ZMod q) = 2 * τ c ∧
    (ρ (ref c k 6) : ZMod q) = -4 * τ c
  c1 : ∀ k < K, (ρ (nor k) : ZMod q) = 0 ∧ (ρ (sur k 1) : ZMod q) = 1 ∧ (ρ (sur k 0) : ZMod q) = 1
  pos : ∀ i ∈ N ∪ Sp, 0 < ρ i ∧ ρ i + R ≤ V
  big : ∀ k < K, ∀ c ∈ D2, ρ (ref c k 0) + R < ρ (ref c k 1)

set_option maxHeartbeats 2000000 in
theorem Placed.graceful {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v) {u : Fin n} (huv : u ≠ v)
    {C Wl N Sp Kv : Finset (Fin n)} {P Bd : ℕ} {φ : Fin n → ℕ} {Δ : Finset ℕ} {lab lg : ℕ → ℕ} {H : Multiset ℕ} {g : Fin n → ℤ} {Xc : Finset ℕ}
    {L₁ q : ℕ} {R1 Z1 : Finset (ZMod L₁)} {D2 : Finset (ZMod q)} {Zn : ℤ → Prop} {t e₁ : ℕ}
    (pl : Placed T₀.p u v C Wl (N ∪ Sp ∪ Kv) P Bd φ Δ lab lg H g Xc (insert 0 R1) Z1 D2 Zn t e₁)
    (hu : u ∈ C) (hv : v ∈ C) (hXs : ∀ m ∈ N ∪ Sp ∪ Kv, m ∈ C ∧ m ≠ v ∧ m ≠ u) (hd0 : ∀ x ∈ C, x ∉ N ∪ Sp ∪ Kv → x ≠ u → x ≠ v → demand T₀.p C x = 0)
    -- moduli
    (hL₁ : 0 < L₁) (hq : 2 ≤ q) (hcop : Nat.Coprime L₁ q) (hP4 : 4 * L₁ ∣ P) (hPq : q ∣ P) (hR1Z : Disjoint R1 Z1) (hZ0 : 0 ∉ Z1)
    (hR1n : ∀ x ∈ R1, -x ∈ R1) (hZ1n : ∀ x ∈ Z1, -x ∈ Z1) (hD2n : ∀ x ∈ D2, -x ∈ D2) {τ : ZMod q → ZMod q} (hτn : ∀ c, τ (-c) = τ c)
    (hτ1 : ∀ c ∈ D2, ∀ j : ℤ, |j| ≤ 3 → j ≠ 0 → c + j * τ c ∉ D2)
    (hτ2 : ∀ c ∈ D2, ∀ c' ∈ D2, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → c + j * τ c = c' + j' * τ c' → c = c' ∧ j = j')
    -- the variables
    {x₀ : Fin n} {vec : Fin n → Fin n → ℤ} {x ρ : Fin n → ℤ} {Mv V : ℤ} {Kx : ℕ} (hMv : 0 < Mv) (hqM : (q : ℤ) ∣ Mv) (h4Mv : (4 * L₁ : ℤ) ∣ Mv)
    (h4ρ : ∀ i ∈ vars N Sp x₀, (4 * L₁ : ℤ) ∣ ρ i) (hx : ∀ i ∈ vars N Sp x₀, ∃ k : ℕ, k ≤ Kx ∧ x i = ρ i + Mv * k)
    (hg : ∀ m ∈ N ∪ Sp, g m = -∑ i ∈ vars N Sp x₀, vec m i * x i)
    -- the batches and the schedule
    {K : ℕ} {ref : ZMod q → ℕ → Fin 7 → Fin n} {nor : ℕ → Fin n} {sur : ℕ → Fin 3 → Fin n} {ow : Fin n → ℕ × Option (Option (ZMod q))}
    (Ba : Batches N Sp vec ρ K D2 τ ref nor sur ow (Mv * Kx) V) (hK : 0 < K) {A E : ℤ} {κ : ℕ → ℕ} {g₀ : ℕ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hg₀ : 4 * (q + 2) * V ≤ g₀) (htg : t ≤ g₀) (m1 : 28 * (insert 0 R1).card * A ≤ L₁ * q) (m2 : 8 * (insert 0 R1).card * A ≤ L₁) (m3 : 8 * A ≤ q)
    (hκ : ∀ k, 28 * (q + 1) * L₁ ≤ κ k) (hsum : cost A E P < A * ∑ i ∈ range K, (κ i : ℤ))
    (hκd : ∀ m ∈ N ∪ Sp, 2 * κ (ow m).1 + 2 + (C.filter fun c => T₀.p c = m).card + e₁ ≤ demand T₀.p C m)
    (hXd : ∀ m ∈ N ∪ Sp ∪ Kv, 2 + (C.filter fun c => T₀.p c = m).card + e₁ ≤ demand T₀.p C m)
    -- the zone of the sections
    {Ed : Finset ℤ} (hEd : ∀ x x', 4 ∣ x' - x → (∀ e ∈ Ed, x ≤ e ↔ x' ≤ e) → (Zn (P - x') ↔ Zn (P - x)))
    (hZl : ∀ y : ℤ, 0 < y → 2 * y < P → Zn y) (hZE : ∀ y : ℤ, y < P - E → Zn y) {e₀ rw₀ : ℕ}
    (hrw : rw₀ ≤ ((C ∪ Wl).filter fun x => (φ x : ZMod L₁) ∈ Z1).card)
    (hZc : ∀ Z : Finset ℕ, (∀ y ∈ Z, 0 < y ∧ y < P ∧ (y : ZMod L₁) ∈ Z1 ∧ (y : ZMod q) ≠ 0 ∧ Zn y) → Z.card ≤ rw₀ + e₀)
    -- the anchors and the balance
    (hLB : L₁ ≤ Bd) (hBP : 2 * Bd < P) (hPn : P + t < n) {cX Er dm : ℕ} (hcX : Xc.card ≤ cX)
    (hEr : Er = (4 * g₀ + 1) * (K + Ed.card + 2) + (2 * g₀ + 1) * cX) (hdm : dm = cX + Er) (hdv : 2 * dm + 1 ≤ demand T₀.p C v)
    (hdu : n + e₀ + 2 * Er + 2 + 540 * (Bd + (2 * dm + 1) + L₁) ≤ P + demand T₀.p C u)
    (Lw : Finset (Fin n)) (hLw : ∀ m ∈ N ∪ Sp ∪ Kv, m ∉ Lw → g m < 0)
    (hav : ∑ m ∈ Lw, demand T₀.p C m + 2 * (2 * dm + 1) + ∑ m ∈ N ∪ Sp ∪ Kv, ((C.filter fun c => T₀.p c = m).card + e₁) ≤
      ∑ m ∈ (N ∪ Sp ∪ Kv) \ Lw, demand T₀.p C m + demand T₀.p C v) : Graceful G := by
  classical
  haveI : NeZero L₁ := ⟨hL₁.ne'⟩
  -- the values of the variables
  have vI : ∀ i ∈ N ∪ Sp, i ∈ vars N Sp x₀ := fun i hi => mem_insert_of_mem hi
  have val : ∀ i ∈ N ∪ Sp, (4 * L₁ : ℤ) ∣ x i ∧ (x i : ZMod q) = ρ i ∧ ρ i ≤ x i ∧ x i ≤ ρ i + Mv * Kx ∧ 0 < x i ∧ x i ≤ V := fun i hi => by
    obtain ⟨k, hk, e⟩ := hx i (vI i hi)
    obtain ⟨p1, p2⟩ := Ba.pos i hi
    have h1 : Mv * k ≤ Mv * Kx := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hMv.le
    have h2 : 0 ≤ Mv * k := mul_nonneg hMv.le (Nat.cast_nonneg _)
    refine ⟨by rw [e]; exact dvd_add (h4ρ i (vI i hi)) (h4Mv.mul_right _), ?_, by linarith, by linarith, by linarith, by linarith⟩
    rw [e, Int.cast_add, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hqM, zero_mul, add_zero]
  obtain ⟨cl, hcl, hcl'⟩ : ∃ cl : ℕ → ℕ, (∀ k, cl k < K) ∧ ∀ k < K, cl k = k :=
    ⟨fun k => if k < K then k else 0, fun k => by simp only; split_ifs with h1; exacts [h1, hK], fun k hk => if_pos hk⟩
  have V0 : 0 < V := by
    have := (val _ (mem_union_left _ (Ba.norN 0 hK).1)).2.2.2.2; linarith
  have q0 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  -- the row system
  obtain ⟨Far, hFar⟩ : ∃ Far : ℤ → Prop, ∀ y, Far y ↔ ((g₀ : ℤ) < y ∧ 2 * y + 2 * g₀ < P ∧ (∀ y', |y' - y| ≤ g₀ → batch A E κ K y' = batch A E κ K y) ∧
      ∀ y', |y' - y| ≤ g₀ → 4 ∣ y' - y → (¬ Zn (P - y') ↔ ¬ Zn (P - y))) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : RowData L₁ q, D =
      { P := P, G := g₀, D1 := insert 0 R1, Z1 := Z1, D2 := D2, τ := τ, Su := fun y => ¬ Zn (P - y), Op := fun _ => False,
        k := batch A E κ K, Far := Far, t := fun c k => x (ref c (cl k) 0), s₁ := fun c k => x (ref c (cl k) 1), s₂ := fun c k => x (ref c (cl k) 2),
        ψ := fun c k => x (ref c (cl k) 6), σ := fun k => x (nor (cl k)), s := fun k => x (sur (cl k) 1), p := fun k => x (sur (cl k) 0) } := ⟨_, rfl⟩
  have refV : ∀ c ∈ D2, ∀ k j, ref c (cl k) j ∈ N ∪ Sp := fun c hc k j => mem_union_right _ (Ba.refS _ (hcl k) c hc j).1
  have surV : ∀ k j, sur (cl k) j ∈ N ∪ Sp := fun k j => mem_union_right _ (Ba.surS _ (hcl k) j).1
  have norV : ∀ k, nor (cl k) ∈ N ∪ Sp := fun k => mem_union_left _ (Ba.norN _ (hcl k)).1
  have qV : (q : ℤ) * V ≥ 2 * V := mul_le_mul_of_nonneg_right q0 V0.le
  have ok : D.Ok := by
    rw [hD]
    exact
    { hL := hL₁, hq := by omega
      dP := by show (4 * L₁ : ℤ) ∣ P; exact_mod_cast hP4
      dPq := by show (q : ℤ) ∣ P; exact_mod_cast hPq
      disj := disjoint_insert_left.2 ⟨hZ0, hR1Z⟩
      D1n := fun y hy => by
        rcases mem_insert.1 hy with rfl | h1
        · rw [neg_zero]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (hR1n y h1)
      Z1n := hZ1n, D2n := hD2n, τn := hτn, τ1 := hτ1, τ2 := hτ2
      d7 := fun c hc k => ⟨(val _ (refV c hc k 0)).1, (val _ (refV c hc k 1)).1, (val _ (refV c hc k 2)).1, (val _ (refV c hc k 6)).1⟩
      r7 := fun c hc k => by
        obtain ⟨a1, a2, a3, a4⟩ := Ba.c0 _ (hcl k) c hc
        exact ⟨(val _ (refV c hc k 0)).2.1.trans a1, (val _ (refV c hc k 1)).2.1.trans a2, (val _ (refV c hc k 2)).2.1.trans a3,
          (val _ (refV c hc k 6)).2.1.trans a4⟩
      p7 := fun c hc k => by
        obtain ⟨-, -, -, -, a1, a2⟩ := val _ (refV c hc k 0)
        obtain ⟨-, -, -, -, b1, b2⟩ := val _ (refV c hc k 1)
        obtain ⟨-, -, -, -, c1, c2⟩ := val _ (refV c hc k 2)
        obtain ⟨-, -, -, -, d1, d2⟩ := val _ (refV c hc k 6)
        exact ⟨a1, b1, c1, d1, by simp only; linarith⟩
      d3 := fun k => ⟨(val _ (norV k)).1, (val _ (surV k 1)).1, (val _ (surV k 0)).1⟩
      r3 := fun k => by
        obtain ⟨a1, a2, a3⟩ := Ba.c1 _ (hcl k)
        exact ⟨(val _ (norV k)).2.1.trans a1, (val _ (surV k 1)).2.1.trans a2, (val _ (surV k 0)).2.1.trans a3⟩
      p3 := fun k => by
        obtain ⟨-, -, -, -, a1, a2⟩ := val _ (norV k)
        obtain ⟨-, -, -, -, b1, b2⟩ := val _ (surV k 1)
        obtain ⟨-, -, -, -, c1, c2⟩ := val _ (surV k 0)
        have := mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ q)
        exact ⟨a1, b1, c1, by simp only; linarith⟩
      far := fun y hy => ⟨((hFar y).1 hy).1, ((hFar y).1 hy).2.1⟩
      kc := fun y y' hy h1 => ((hFar y).1 hy).2.2.1 y' h1
      os := fun _ h1 => h1.elim
      Oc := fun _ _ _ _ _ => Iff.rfl
      Sc := fun y y' hy h1 h2 => ((hFar y).1 hy).2.2.2 y' h1 h2 }
  -- labels of the sites
  have hi : ∀ m ∈ N ∪ Sp, g m < 0 → (φ m : ℤ) = P + g m := fun m hm h1 =>
    ((pl.sg m (mem_union_left _ hm)).resolve_left fun h2 => absurd h2.1 (not_lt.2 h1.le)).2
  have lo : ∀ m ∈ N ∪ Sp, 0 < g m → (φ m : ℤ) = g m := fun m hm h1 =>
    ((pl.sg m (mem_union_left _ hm)).resolve_right fun h2 => absurd h2.1 (not_lt.2 h1.le)).2
  have sg1 : ∀ a ∈ N ∪ Sp, ∀ c : ℤ, ∑ i ∈ vars N Sp x₀, (Pi.single a c : Fin n → ℤ) i * x i = c * x a := fun a ha c => sum_single_mul (vI a ha) c x
  have sadd : ∀ f f' : Fin n → ℤ, ∑ i ∈ vars N Sp x₀, (f + f') i * x i = ∑ i ∈ vars N Sp x₀, f i * x i + ∑ i ∈ vars N Sp x₀, f' i * x i := fun f f' => by
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  have lab7 : ∀ k < K, ∀ c ∈ D2, ∀ j, (φ (ref c k j) : ℤ) = site7 P (x (ref c k 0)) (x (ref c k 1)) (x (ref c k 2)) (x (ref c k 6)) j := fun k hk c hc j => by
    have mem : ∀ j, ref c k j ∈ N ∪ Sp := fun j => mem_union_right _ (Ba.refS k hk c hc j).1
    obtain ⟨-, -, -, a3, a1, a2⟩ := val _ (mem 0)
    obtain ⟨-, -, b3, -, b1, b2⟩ := val _ (mem 1)
    obtain ⟨-, -, -, -, c1, c2⟩ := val _ (mem 2)
    obtain ⟨-, -, -, -, d1, d2⟩ := val _ (mem 6)
    have hb := Ba.big k hk c hc
    have g0 := hg _ (mem 0); rw [Ba.r0 k hk c hc, sg1 _ (mem 0)] at g0
    have g1 := hg _ (mem 1); rw [Ba.r1 k hk c hc, sg1 _ (mem 1)] at g1
    have g2 := hg _ (mem 2); rw [Ba.r2 k hk c hc, sg1 _ (mem 2)] at g2
    have g3 := hg _ (mem 3); rw [Ba.r3 k hk c hc, sadd, sg1 _ (mem 1), sg1 _ (mem 2)] at g3
    have g4 := hg _ (mem 4); rw [Ba.r4 k hk c hc, sadd, sadd, sg1 _ (mem 1), sg1 _ (mem 2), sg1 _ (mem 0)] at g4
    have g5 := hg _ (mem 5); rw [Ba.r5 k hk c hc, sadd, sadd, sg1 _ (mem 1), sg1 _ (mem 2), sg1 _ (mem 0)] at g5
    have g6 := hg _ (mem 6); rw [Ba.r6 k hk c hc, sg1 _ (mem 6)] at g6
    fin_cases j
    · show (φ (ref c k 0) : ℤ) = x (ref c k 0); rw [lo _ (mem 0) (by linarith), g0]; ring
    · show (φ (ref c k 1) : ℤ) = P - x (ref c k 1); rw [hi _ (mem 1) (by linarith), g1]; ring
    · show (φ (ref c k 2) : ℤ) = P - x (ref c k 2); rw [hi _ (mem 2) (by linarith), g2]; ring
    · show (φ (ref c k 3) : ℤ) = P - (x (ref c k 1) + x (ref c k 2)); rw [hi _ (mem 3) (by linarith), g3]; ring
    · show (φ (ref c k 4) : ℤ) = P - (x (ref c k 1) + x (ref c k 2) - x (ref c k 0)); rw [hi _ (mem 4) (by linarith), g4]; ring
    · show (φ (ref c k 5) : ℤ) = P - (x (ref c k 1) + x (ref c k 2) + x (ref c k 0)); rw [hi _ (mem 5) (by linarith), g5]; ring
    · show (φ (ref c k 6) : ℤ) = P - x (ref c k 6); rw [hi _ (mem 6) (by linarith), g6]; ring
  have labN : ∀ k < K, (φ (nor k) : ℤ) = P - x (nor k) := fun k hk => by
    have mem := mem_union_left Sp (Ba.norN k hk).1
    have g0 := hg _ mem; rw [Ba.nv k hk, sg1 _ mem] at g0
    have := (val _ mem).2.2.2.2.1
    rw [hi _ mem (by linarith), g0]; ring
  have labS : ∀ k < K, (φ (sur k 1) : ℤ) = P - x (sur k 1) ∧ (φ (sur k 0) : ℤ) = x (sur k 0) ∧
      (φ (sur k 2) : ℤ) = P - (x (sur k 1) + (q - 1) * x (sur k 0)) := fun k hk => by
    have mem : ∀ j, sur k j ∈ N ∪ Sp := fun j => mem_union_right _ (Ba.surS k hk j).1
    have a1 := (val _ (mem 0)).2.2.2.2.1
    have b1 := (val _ (mem 1)).2.2.2.2.1
    have g0 := hg _ (mem 0); rw [Ba.s0 k hk, sg1 _ (mem 0)] at g0
    have g1 := hg _ (mem 1); rw [Ba.s1 k hk, sg1 _ (mem 1)] at g1
    have g2 := hg _ (mem 2); rw [Ba.s2 k hk, sadd, sg1 _ (mem 1), sg1 _ (mem 0)] at g2
    have : 0 < ((q : ℤ) - 1) * x (sur k 0) := mul_pos (by linarith) a1
    exact ⟨by rw [hi _ (mem 1) (by linarith), g1]; ring, by rw [lo _ (mem 0) (by linarith), g0]; ring, by rw [hi _ (mem 2) (by linarith), g2]; ring⟩
  -- the owner of a site label
  obtain ⟨own, hown⟩ : ∃ own : ℤ → ℕ × Option (Option (ZMod q)), ∀ z ∈ N ∪ Sp, own (φ z) = ow z := by
    refine ⟨fun l => if h : ∃ z ∈ N ∪ Sp, (φ z : ℤ) = l then ow h.choose else (0, none), fun z hz => ?_⟩
    have h : ∃ z' ∈ N ∪ Sp, (φ z' : ℤ) = φ z := ⟨z, hz, rfl⟩
    have h1 := h.choose_spec
    have inC : ∀ m ∈ N ∪ Sp, m ∈ C ∪ Wl := fun m hm => mem_union_left _ (hXs m (mem_union_left _ hm)).1
    simp only
    rw [dif_pos h]
    exact congrArg ow (pl.st.inj (inC _ h1.1) (inC _ hz) (by exact_mod_cast h1.2))
  have Sc : D.Sched P g₀ A E κ K own Zn Ed := by
    subst hD
    exact
    { ok := ok, cop := hcop, P_eq := rfl, G_eq := rfl, A1 := hA, E0 := hE, K0 := hK, k_eq := rfl, noOp := fun _ h => h, q2 := hq
      zD1 := mem_insert_self _ _, m1 := m1, m2 := m2, m3 := m3, κ1 := hκ
      o1 := fun k hk c hc j => by
        show own (site7 P (x (ref c (cl k) 0)) (x (ref c (cl k) 1)) (x (ref c (cl k) 2)) (x (ref c (cl k) 6)) j) = _
        rw [hcl' k hk, ← lab7 k hk c hc j, hown _ (mem_union_right _ (Ba.refS k hk c hc j).1), (Ba.refS k hk c hc j).2]
      o2 := fun k hk => by
        show own (P - x (nor (cl k))) = _
        rw [hcl' k hk, ← labN k hk, hown _ (mem_union_left _ (Ba.norN k hk).1), (Ba.norN k hk).2]
      o3 := fun k hk => by
        show own (P - x (sur (cl k) 1)) = _ ∧ own (x (sur (cl k) 0)) = _ ∧ own (P - (x (sur (cl k) 1) + (q - 1) * x (sur (cl k) 0))) = _
        obtain ⟨a1, a2, a3⟩ := labS k hk
        rw [hcl' k hk, ← a3, ← a1, ← a2]
        exact ⟨(hown _ (mem_union_right _ (Ba.surS k hk 1).1)).trans (Ba.surS k hk 1).2,
          (hown _ (mem_union_right _ (Ba.surS k hk 0).1)).trans (Ba.surS k hk 0).2,
          (hown _ (mem_union_right _ (Ba.surS k hk 2).1)).trans (Ba.surS k hk 2).2⟩
      sum := hsum
      far := fun y h1 h2 h3 h4 => (hFar y).2 ⟨h1, h2, h3, h4⟩
      su := fun _ => Iff.rfl
      ed := fun y y' h1 h2 => not_congr (hEd y y' h1 h2)
      zlow := hZl, zE := hZE }
  -- leaves at the sites
  have hvX : v ∉ N ∪ Sp ∪ Kv := fun h => (hXs v h).2.1 rfl
  have huX : u ∉ N ∪ Sp ∪ Kv := fun h => (hXs u h).2.2 rfl
  have dmono : ∀ m, demand T₀.p (C ∪ Wl) m ≤ demand T₀.p C m := fun m => card_le_card fun z hz => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨h1, fun h4 => h2 (mem_union_left _ h4), h3⟩
  have dne : ∀ z ∈ C ∪ Wl, z ≠ u → z ≠ v → demand T₀.p (C ∪ Wl) z ≠ 0 → z ∈ N ∪ Sp ∪ Kv := fun z hz hzu hzv h0 =>
    Classical.byContradiction fun h1 => by
      rcases mem_union.1 hz with h2 | h2
      · exact h0 (by rw [pl.d2 z h2 h1]; exact hd0 z h2 h1 hzu hzv)
      · exact h0 (pl.d3 z h2)
  have sit : ∀ z ∈ N ∪ Sp, ∀ l : ℤ, (φ z : ℤ) = l → ∃ z ∈ C ∪ Wl, z ≠ u ∧ z ≠ v ∧ (φ z : ℤ) = l ∧
      2 * κ (own l).1 + 2 ≤ demand T₀.p (C ∪ Wl) z := fun z hz l e => by
    obtain ⟨h1, h2, h3⟩ := hXs z (mem_union_left _ hz)
    refine ⟨z, mem_union_left _ h1, h3, h2, e, ?_⟩
    have h4 := hκd z hz
    have h5 := pl.d1 z (mem_union_left _ hz)
    rw [← e, hown z hz]; omega
  have hEr' : (4 * g₀ + 1) * (K + Ed.card + 2) + (2 * g₀ + 1) * Xc.card ≤ Er := by
    rw [hEr]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcX) _
  have dv := pl.d2 v hv hvX
  have du := pl.d2 u hu huX
  refine pl.st.finish T₀ huv Sc hLB (by omega) (by omega) Xc (fun m hm => by rw [hD]; exact pl.xc m hm) (fun z hz h1 h2 => by rw [hD]; exact pl.cl z hz h1 h2)
    (fun d hd => by rw [hD]; exact pl.dl d hd) (fun d hd e => by have := pl.lgt d hd e; omega) (fun z hz => by have := pl.le z hz; omega)
    (e₀ := e₀) (fun Z hZ => by rw [hD] at hZ ⊢; exact (hZc Z hZ).trans (Nat.add_le_add_right hrw _)) (fun y l hl => ?_) (fun z hz hzu hzv h0 => ?_)
    rfl rfl (by omega) (by omega) ?_
  · rw [hD] at hl
    rcases hl with ⟨h1, j, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl | rfl | rfl⟩
    · exact sit _ (refV _ h1.2 _ j) _ (lab7 _ (hcl _) _ h1.2 j)
    · exact sit _ (norV _) _ (labN _ (hcl _))
    · exact sit _ (surV _ 1) _ (labS _ (hcl _)).1
    · exact sit _ (surV _ 0) _ (labS _ (hcl _)).2.1
    · exact sit _ (surV _ 2) _ (labS _ (hcl _)).2.2
  · have h1 := dne z hz hzu hzv h0
    have h2 := hXd z h1
    have h3 := pl.d1 z h1
    exact ⟨by omega, pl.hf z h1⟩
  · -- the balance of the anchors
    have low : ∑ z ∈ ((C ∪ Wl).erase u).filter (fun z => φ z ≤ Bd), demand T₀.p (C ∪ Wl) z ≤ ∑ m ∈ Lw, demand T₀.p C m := by
      refine le_trans (sum_le_sum_of_ne_zero fun z hz h0 => ?_) (sum_le_sum fun m _ => dmono m)
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      obtain ⟨h3, h4⟩ := mem_erase.1 h1
      have hzv : z ≠ v := fun e => by rw [e, pl.st.φv] at h2; omega
      have h5 := dne z h4 h3 hzv h0
      refine Classical.byContradiction fun h6 => ?_
      have h7 := hLw z h5 h6
      have h8 := (abs_le.1 (pl.gb z h5)).1
      rcases pl.sg z h5 with h9 | h9 <;> omega
    have high : ∑ m ∈ (N ∪ Sp ∪ Kv) \ Lw, demand T₀.p (C ∪ Wl) m + demand T₀.p C v ≤
        ∑ z ∈ ((C ∪ Wl).erase u).filter (fun z => ¬ φ z ≤ Bd), demand T₀.p (C ∪ Wl) z := by
      rw [← dv, add_comm, ← sum_insert (f := demand T₀.p (C ∪ Wl)) fun h => hvX (mem_sdiff.1 h).1]
      refine sum_le_sum_of_subset fun z hz => ?_
      rcases mem_insert.1 hz with rfl | h1
      · exact mem_filter.2 ⟨mem_erase.2 ⟨huv.symm, mem_union_left _ hv⟩, by rw [pl.st.φv]; omega⟩
      · obtain ⟨h1, h2⟩ := mem_sdiff.1 h1
        have h7 := hLw z h1 h2
        have h8 := (abs_le.1 (pl.gb z h1)).1
        refine mem_filter.2 ⟨mem_erase.2 ⟨(hXs z h1).2.2, mem_union_left _ (hXs z h1).1⟩, ?_⟩
        rcases pl.sg z h1 with h9 | h9 <;> omega
    have h1 : ∑ m ∈ (N ∪ Sp ∪ Kv) \ Lw, demand T₀.p C m ≤ ∑ m ∈ (N ∪ Sp ∪ Kv) \ Lw, demand T₀.p (C ∪ Wl) m +
        ∑ m ∈ (N ∪ Sp ∪ Kv) \ Lw, ((C.filter fun c => T₀.p c = m).card + e₁) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun m hm => by have := pl.d1 m (mem_sdiff.1 hm).1; omega
    have h2 : ∑ m ∈ (N ∪ Sp ∪ Kv) \ Lw, ((C.filter fun c => T₀.p c = m).card + e₁) ≤ ∑ m ∈ N ∪ Sp ∪ Kv, ((C.filter fun c => T₀.p c = m).card + e₁) :=
      sum_le_sum_of_subset sdiff_subset
    omega

end LargeTrees.ManyLeaves
