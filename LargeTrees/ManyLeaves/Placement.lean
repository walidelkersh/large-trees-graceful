import LargeTrees.ManyLeaves.FreeLabels
import LargeTrees.ManyLeaves.SmallLabels
import LargeTrees.ManyLeaves.WalkTwo

/-!
# Class 2, large sites: the placement theorem

**`placement`**: a rooted tree `C` with sites `X = N ∪ S ∪ K` (normal, special, converters) and at most one tag. The ordinary vertices get
multiples of `D = M₀ Q` from `free_labels`, the sites small labels from `Fam.exists_vals`, and leaves at the sites balance the tree:
one for every child of a site and one walk for every site (and the tag) below an ordinary vertex.
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

/-- The choice of the sites, their vectors and offsets (the part of `Fam` that does not mention labels). -/
structure Sites (N S K Tg : Finset V) (p o₁ o₂ : V → V) (x₀ : V) (vec : V → V → ℤ) (w : V → ℤ) : Prop where
  dNS : Disjoint N S
  dNK : Disjoint N K
  dNT : Disjoint N Tg
  dSK : Disjoint S K
  dST : Disjoint S Tg
  dKT : Disjoint K Tg
  x0 : x₀ ∈ K
  vN : ∀ m ∈ N, vec m = Pi.single m 1
  vK : ∀ m ∈ K, vec m = Pi.single x₀ 1
  vT : ∀ m ∈ Tg, vec m = 0
  vS : ∀ m ∈ S, ∀ i, i ∉ S → vec m i = 0
  iS : ∀ m ∈ S, ∀ m' ∈ S, vec m = vec m' → m = m'
  r0 : ∀ m ∈ S, 0 < ∑ i ∈ S, w i * vec m i
  r2 : ∀ m ∈ S, ∀ m' ∈ S, ∑ i ∈ S, w i * vec m i ≠ 2 * ∑ i ∈ S, w i * vec m' i
  r3 : ∀ m ∈ S, ∀ m' ∈ S, ∑ i ∈ S, w i * vec m i ≠ 3 * ∑ i ∈ S, w i * vec m' i
  r23 : ∀ m ∈ S, ∀ m' ∈ S, 2 * ∑ i ∈ S, w i * vec m i ≠ 3 * ∑ i ∈ S, w i * vec m' i
  T1 : ∀ m ∈ Tg, ∀ m' ∈ Tg, m = m'
  pS : ∀ m ∈ S, p m ∉ S
  pK : ∀ m ∈ K, p m ∉ K
  oN : ∀ m ∈ N ∪ S, o₁ m = m ∧ o₂ m = m
  oK : ∀ m ∈ K, o₁ m ∈ N ∧ o₂ m = o₁ m
  oKi : ∀ m ∈ K, ∀ m' ∈ K, o₁ m = o₁ m' → m = m'
  oT : ∀ m ∈ Tg, o₁ m ∈ N ∧ o₂ m ∈ N ∧ o₁ m ≠ o₂ m

set_option maxHeartbeats 4000000 in
theorem placement {C N S K Tg : Finset V} {z : V} {p o₁ o₂ : V → V} {x₀ : V} {vec : V → V → ℤ} {w : V → ℤ}
    (hz : z ∈ C) (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) (κ : V → ℕ) (hκ : Function.Injective κ)
    (hdec : ∀ v ∈ C, v ≠ z → κ (p v) < κ v) (hXC : N ∪ S ∪ K ⊆ C) (hzX : z ∉ N ∪ S ∪ K)
    (hTg : ∀ m ∈ Tg, m ∈ C ∧ m ∉ N ∪ S ∪ K ∧ m ≠ z) (St : Sites N S K Tg p o₁ o₂ x₀ vec w)
    -- the ordinary labels
    {B W T : ℕ} (hB : 0 < B) (hcop : Nat.Coprime 12 B) (DB : Finset (ZMod B)) (h0 : 0 ∈ DB) (h2 : ∀ x, 2 * x ∈ DB → x ∈ DB)
    (Yr : V → ZMod B) (hYr : ∀ s, Yr s ∈ DB) {b t : ℤ} (ht4 : 4 ∣ t) (ht3 : ¬ 3 ∣ t) (ht0 : 0 < t) (htb : 2 * t ≤ b)
    (htD : (t : ZMod B) ∈ DB) (hbT : b ≤ B * T) (hT : 4 * (C.card + W * (2 * (N ∪ S ∪ K).card + 1)) ≤ T)
    -- scales, digits, converters
    {M₀ Q Y M : ℤ} (hM₀ : 0 < M₀) (hQ : 0 < Q) (hM : 0 < M) (hYM₀ : Y ∣ M₀) (hYM : Y ∣ M)
    {h : ℕ → ℕ} {ch r Km : ℕ} (hh0 : h 0 = 1) (hpos : ∀ i, 0 < h i) (hch : ∀ i, h (i + 1) ≤ ch * h i)
    (hbig : 14000 * (B * (B * T)) * Q < (ch * h r : ℤ)) (hKm : 2 * (ch * (r + 1)) + 4 ≤ Km)
    (conv : ℕ → V) (hcv : ∀ i ≤ r + 1, conv i ∈ K) (hcv0 : conv 0 = x₀) (η : V → ℕ) (hη0 : ∀ m, m ∉ K → η m = 0) (hηx : η x₀ = 0)
    (hηc : ∀ i ≤ r, η (conv (i + 1)) = h i) (hηi : ∀ x ∈ K, ∀ y ∈ K, Q ∣ (η x : ℤ) - η y → x = y)
    -- the values of the variables
    (ρ : V → ℤ) {Kx : ℕ} (hKx : 2 * ((N ∪ S ∪ K ∪ Tg).card * (Km + 2) + 2) ^ 2 ≤ Kx) {S₀ : ℤ}
    (hS₀ : ∀ x : V → ℤ, (∀ i ∈ vars N S x₀, ∃ k : ℕ, k ≤ Kx ∧ x i = ρ i + M * k) →
      ∀ m ∈ N ∪ S ∪ K, |M₀ * η m - ∑ i ∈ vars N S x₀, vec m i * x i| ≤ S₀)
    (hSb : 2 * S₀ + M₀ * Q * t ≤ M₀ * Q * b) (hSW : 2 * S₀ < M₀ * Q * (12 * (B * W)))
    (hR1 : ∀ m ∈ N ∪ S ∪ K, ¬ Y ∣ ∑ i ∈ vars N S x₀, vec m i * ρ i)
    (hR2 : ∀ m ∈ N ∪ S ∪ K ∪ Tg, p m ∉ N ∪ S ∪ K → p m ≠ z → ∀ q, 1 ≤ q → q ≤ 3 →
      ¬ Y ∣ ∑ i ∈ vars N S x₀, cv vec o₁ o₂ x₀ m q i * ρ i ∧ ∀ s ∈ N ∪ S ∪ K,
        ((m ∈ Tg → q = 1 → s ≠ o₁ m) → ¬ Y ∣ ∑ i ∈ vars N S x₀, cv vec o₁ o₂ x₀ m q i * ρ i - ∑ i ∈ vars N S x₀, vec s i * ρ i) ∧
        ¬ Y ∣ ∑ i ∈ vars N S x₀, cv vec o₁ o₂ x₀ m q i * ρ i + ∑ i ∈ vars N S x₀, vec s i * ρ i)
    -- leaves
    (Lv : V → Finset V) (hLv : ∀ m, ∀ x ∈ Lv m, x ∉ C ∧ p x = m)
    (hcap : ∀ m ∈ N ∪ S ∪ K, ((C \ (N ∪ S ∪ K)).filter fun c => p c = m).card + (N ∪ S ∪ K ∪ Tg).card * (Km + 1) ≤ (Lv m).card) :
    ∃ (x g f : V → ℤ) (Wl Exc : Finset V), (∀ i ∈ vars N S x₀, ∃ k : ℕ, k ≤ Kx ∧ x i = ρ i + M * k) ∧
      SCons (C ∪ Wl) z p g ∧ (∀ y ∈ Wl, y ∈ Lv (p y) ∧ p y ∈ N ∪ S ∪ K) ∧
      (∀ m ∈ N ∪ S ∪ K, g m = M₀ * η m - ∑ i ∈ vars N S x₀, vec m i * x i) ∧
      (∀ v ∈ C \ (N ∪ S ∪ K), g v = M₀ * Q * f v ∧ (f v : ZMod B) ∈ DB) ∧ (∀ m ∈ Tg, f m = t) ∧
      (∀ v ∈ C \ (N ∪ S ∪ K), v ≠ z → v ∉ Tg → p v ∈ N ∪ S ∪ K → (f v : ZMod B) = Yr (p v)) ∧
      Exc ⊆ Wl ∧ Exc.card ≤ (N ∪ S ∪ K ∪ Tg).card * (Km + 1) ∧
      (∀ y ∈ Wl, y ∉ Exc → ∃ c ∈ C \ (N ∪ S ∪ K), c ≠ z ∧ c ∉ Tg ∧ p c = p y ∧ g y = g (p y) - g c) ∧
      (∀ m ∈ N ∪ S ∪ K, (Wl.filter fun y => p y = m).card ≤
        ((C \ (N ∪ S ∪ K)).filter fun c => p c = m).card + (N ∪ S ∪ K ∪ Tg).card * (Km + 1)) ∧
      (∀ v ∈ C ∪ Wl, |g v| ≤ M₀ * Q * (14000 * (B * (B * T)) + t) + 4 * S₀) ∧
      ∀ d : ℤ, d ∣ M₀ → d ∣ M → (∀ i ∈ vars N S x₀, d ∣ ρ i) → ∀ v ∈ C ∪ Wl, d ∣ g v := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = N ∪ S ∪ K := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = M₀ * Q := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; exact mul_pos hM₀ hQ
  have MD : M₀ ∣ D := ⟨Q, hD⟩
  obtain ⟨f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := free_labels (X := N ∪ S ∪ K) hz hzX hin κ hκ hdec hTg St.T1 hB hcop DB h0 h2 Yr hYr ht4 ht3
    ht0 htb htD hbT hT
  rw [← hX] at hXC hzX hT hS₀ hR1 hR2 hcap f1 f3 f4 f5 f6 f7 f8 ⊢
  simp only [← hX] at hTg hKx hR2 hcap
  rw [← hD] at hSb hSW ⊢
  have b0 : 0 < b := by linarith
  have mC : ∀ v, v ∈ C \ X ↔ v ∈ C ∧ v ∉ X := fun v => mem_sdiff
  have YC : ∀ m ∈ X ∪ Tg, m ∈ C ∧ m ≠ z := fun m hm => by
    rcases mem_union.1 hm with h | h
    · exact ⟨hXC h, fun e => hzX (e ▸ h)⟩
    · exact ⟨(hTg m h).1, (hTg m h).2.2⟩
  have pCX : ∀ m ∈ X ∪ Tg, p m ∉ X → p m ∈ C \ X := fun m hm hp => (mC _).2 ⟨hin m (YC m hm).1 (YC m hm).2, hp⟩
  -- only the tag has the label `± t`
  have ft : ∀ v ∈ C \ X, |f v| = t → v ∈ Tg := fun v hv e => by
    by_contra hvT
    by_cases hvz : v = z
    · rw [hvz, f1.zero, abs_zero] at e; linarith
    rcases f4 v hv hvz hvT with h | h | h <;> rw [e] at h <;> linarith
  -- digits of the parents
  have dig : ∀ m, m ∈ X ∪ Tg ∧ p m ∉ X ∧ p m ≠ z → ∃ (n : ℕ) (tt j : ℕ → ℕ) (s : ℤ), n ≤ ch * (r + 1) ∧ (s = 1 ∨ s = -1) ∧
      D * f (p m) = s * M₀ * tt 0 ∧ tt n = 0 ∧ ∀ i < n, j i ≤ r ∧ tt i = tt (i + 1) + h (j i) := fun m ⟨h1, h3, h4⟩ =>
    exists_digits hh0 hpos hch r hM₀ (MD.mul_right _) (by
      rw [abs_mul, abs_of_pos D0, hD, mul_assoc]
      refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ hbig) hM₀
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (f3 _ (pCX m h1 h3)).1 hQ.le)
  choose! n tt jj s dg1 dg2 dg3 dg4 dg5 using dig
  have fp0 : ∀ m ∈ X ∪ Tg, p m ∉ X → p m ≠ z → D * f (p m) ≠ 0 := fun m hm hp hpz =>
    mul_ne_zero D0.ne' (f1.ne _ (pCX m hm hp) hpz)
  -- constants of the labels
  obtain ⟨γ, hγT, hγX⟩ : ∃ γ : V → ℤ, (∀ m ∈ Tg, γ m = -(D * t)) ∧ ∀ m ∉ Tg, γ m = -(M₀ * η m) :=
    ⟨fun m => if m ∈ Tg then -(D * t) else -(M₀ * η m), fun m hm => if_pos hm, fun m hm => if_neg hm⟩
  obtain ⟨c, hc⟩ : ∃ c : V → ℕ → ℤ, ∀ m k, c m k = cq (n m) (tt m) M₀ (D * f (p m)) (s m) k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨kd, hkd⟩ : ∃ kd : V → ℕ → ℕ, ∀ m k, kd m k = kq (n m) k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Kn, hKn⟩ : ∃ Kn : V → ℕ, ∀ m, Kn m = 2 * n m + 4 := ⟨_, fun _ => rfl⟩
  have c00 : ∀ m, c m 0 = D * f (p m) := fun m => by rw [hc]; simp [cq]
  have nTN : ∀ m ∈ N, m ∉ Tg := fun m hm h' => disjoint_left.1 St.dNT hm h'
  have nTS : ∀ m ∈ S, m ∉ Tg := fun m hm h' => disjoint_left.1 St.dST hm h'
  have nTK : ∀ m ∈ K, m ∉ Tg := fun m hm h' => disjoint_left.1 St.dKT hm h'
  have γN : ∀ m ∈ N, γ m = 0 := fun m hm => by
    rw [hγX m (nTN m hm), hη0 m fun h' => disjoint_left.1 St.dNK hm h']; simp
  have γS : ∀ m ∈ S, γ m = 0 := fun m hm => by
    rw [hγX m (nTS m hm), hη0 m fun h' => disjoint_left.1 St.dSK hm h']; simp
  have γx : γ x₀ = 0 := by rw [hγX _ (nTK _ St.x0), hηx]; simp
  have tagp : ∀ m ∈ Tg, ∀ v ∈ C \ X, κ v < κ m → |f v| ≠ t := fun m hm v hv h1 e => by
    rw [St.T1 v (ft v hv e) m hm] at h1; exact lt_irrefl _ h1
  have pκ : ∀ m ∈ X ∪ Tg, κ (p m) < κ m := fun m hm => hdec m (YC m hm).1 (YC m hm).2
  have H : Fam N S K Tg z p o₁ o₂ κ x₀ vec γ c kd Kn D w :=
    { dNS := St.dNS, dNK := St.dNK, dNT := St.dNT, dSK := St.dSK, dST := St.dST, dKT := St.dKT, x0 := St.x0, vN := St.vN, vK := St.vK,
      vT := St.vT, vS := St.vS, iS := St.iS, r0 := St.r0, r2 := St.r2, r3 := St.r3, r23 := St.r23, γN := γN, γS := γS, γx := γx,
      γi := fun a ha a' ha' h1 => by
        rw [hγX a (nTK a ha), hγX a' (nTK a' ha'), hD] at h1
        refine hηi a ha a' ha' ((mul_dvd_mul_iff_left hM₀.ne').1 ?_)
        have := (dvd_neg).2 h1
        rwa [show -(-(M₀ * (η a : ℤ)) - -(M₀ * η a')) = M₀ * ((η a : ℤ) - η a') by ring] at this
      γT := fun m hm => by
        rw [hγT m hm]; exact ⟨neg_ne_zero.2 (mul_pos D0 ht0).ne', (dvd_neg).2 (dvd_mul_right _ _)⟩
      T1 := St.T1, pS := St.pS, pK := St.pK
      pT := fun m hm _ => pκ m (by rw [hX]; exact hm)
      oN := St.oN, oK := St.oK, oKi := St.oKi, oT := St.oT
      k3 := fun m k => by rw [hkd]; exact kq_le _ _
      k0 := fun m k h1 => by rw [hkd] at h1; exact kq_zero h1
      c0 := fun m hm hp hpz => by
        rw [← hX] at hm hp; rw [c00]; exact ⟨dvd_mul_right _ _, fp0 m hm hp hpz⟩
      ci := fun m hm hp hpz k hk k' hk' e e' => by
        rw [← hX] at hm hp
        rw [hKn] at hk hk'; rw [hkd, hkd] at e; rw [hc, hc] at e'
        exact cq_inj hM₀ hpos (dg5 m ⟨hm, hp, hpz⟩) (dg2 m ⟨hm, hp, hpz⟩) (fp0 m hm hp hpz) hk hk' e e'
      cT := fun m hm hp hpz k _ e => by
        rw [← hX] at hp ⊢
        have hm' : m ∈ X ∪ Tg := mem_union_right _ hm
        rw [hkd] at e
        have e1 := cq_one (t := tt m) (M₀ := M₀) (p := D * f (p m)) (s := s m) e
        rw [← hc] at e1
        have h3 := pCX m hm' hp
        rw [hγT m hm]
        refine ⟨fun e2 => ?_, fun hp' hpz' e2 => ?_⟩
        · rcases e1 with e1 | e1 <;> rw [e1] at e2
          · have : f (p m) = t := mul_left_cancel₀ D0.ne' (by linarith)
            exact tagp m hm _ h3 (pκ m hm') (by rw [this, abs_of_pos ht0])
          · have := mul_pos D0 ht0; linarith
        · have ho : o₁ m ∈ X ∪ Tg := by rw [hX]; simp [(St.oT m hm).1]
          have h4 := pCX _ ho hp'
          rw [c00] at e2
          rcases e1 with e1 | e1 <;> rw [e1] at e2
          · refine (f8 m hm hp hpz).2 _ h4 ?_
            rw [show f (p (o₁ m)) = f (p m) - t from mul_left_cancel₀ D0.ne' (by linarith)]
          · have h5 : f (p (o₁ m)) = -t := mul_left_cancel₀ D0.ne' (by linarith)
            have h6 := ft _ h4 (by rw [h5, abs_neg, abs_of_pos ht0])
            rw [f2 _ h6] at h5; linarith
      cT0 := fun m hm hp hpz => by
        rw [← hX] at hp
        have h3 := (f8 m hm hp hpz).1
        rw [c00, hγT m hm]
        constructor <;> intro e
        · have : f (p m) = 2 * t := mul_left_cancel₀ D0.ne' (by linarith)
          rw [this, abs_of_pos (by linarith)] at h3; linarith
        · have : f (p m) = t := mul_left_cancel₀ D0.ne' (by linarith)
          rw [this, abs_of_pos ht0] at h3; linarith
      cB := fun m hm hp hp' hpz e => by
        rw [← hX] at hp hp'
        have hm' : p m ∈ X ∪ Tg := mem_union_left _ hp
        rw [c00, hγT m hm, neg_neg] at e
        exact tagp m hm _ (pCX _ hm' hp') ((pκ _ hm').trans (pκ m (mem_union_right _ hm)))
          (by rw [mul_left_cancel₀ D0.ne' e, abs_of_pos ht0]) }
  -- number of labels
  have Kle : ∀ m ∈ X ∪ Tg, p m ∉ X → p m ≠ z → Kn m ≤ Km := fun m hm hp hpz => by
    have := dg1 m ⟨hm, hp, hpz⟩; rw [hKn]; omega
  have cF : (fam X (X ∪ Tg) z p Kn).card ≤ (X ∪ Tg).card * (Km + 2) := by
    unfold fam
    rw [card_disjSum, card_disjSum, card_sigma]
    have e1 := card_filter_le (X ∪ Tg) fun m => p m ∈ X
    have e2 : ∑ m ∈ (X ∪ Tg).filter (fun m => p m ∉ X ∧ p m ≠ z), (range (Kn m)).card ≤ (X ∪ Tg).card * Km := by
      refine (sum_le_card_nsmul _ _ Km fun m hm => ?_).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
      obtain ⟨h1, h3, h4⟩ := mem_filter.1 hm
      rw [card_range]; exact Kle m h1 h3 h4
    rw [Nat.mul_add]; omega
  obtain ⟨t₀, rfl⟩ := ht4
  obtain ⟨x, x1, x2⟩ := H.exists_vals ρ hM {D * (2 * t₀), D * t₀} (fun m hm e he => by
    have h9 : e = D * (2 * t₀) ∨ e = D * t₀ := by simpa using he
    have t0' : 0 < t₀ := by linarith
    have key : ∀ y : ℤ, 2 * t₀ < |y| → |D * y| ≠ |e| := fun y hy h1 => by
      rw [abs_mul, abs_of_pos D0] at h1
      have h3 := mul_lt_mul_of_pos_left hy D0
      have h4 := mul_pos D0 t0'
      rcases h9 with rfl | rfl
      · rw [abs_mul, abs_of_pos D0, abs_of_pos (by linarith : (0:ℤ) < 2 * t₀)] at h1; linarith
      · rw [abs_mul, abs_of_pos D0, abs_of_pos t0'] at h1; linarith
    refine ⟨?_, fun hp hpz => ?_⟩
    · rw [hγT m hm, abs_neg]; exact key _ (by rw [abs_of_pos ht0]; linarith)
    · rw [← hX] at hp
      rw [c00, hγT m hm, show D * f (p m) + -(D * (4 * t₀)) = D * (f (p m) - 4 * t₀) by ring]
      refine key _ ?_
      have h3 := (f8 m hm hp hpz).1
      have h4 := abs_sub_abs_le_abs_sub (f (p m)) (4 * t₀)
      rw [abs_of_pos ht0] at h4; linarith)
  rw [← hX] at x1 x2
  have x1' : ∀ i ∈ vars N S x₀, ∃ k : ℕ, k ≤ Kx ∧ x i = ρ i + M * k := fun i hi => by
    obtain ⟨k, hk, e⟩ := x1 i hi
    refine ⟨k, hk.trans (le_trans ?_ hKx), e⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add cF card_le_two) 2)
  have hS := hS₀ x x1'
  have xX : x₀ ∈ X := by rw [hX]; simp [St.x0]
  have S0 : 0 ≤ S₀ := (abs_nonneg _).trans (hS x₀ xX)
  obtain ⟨σ, hσ⟩ : ∃ σ : V → ℤ, ∀ m, σ m = ∑ i ∈ vars N S x₀, vec m i * x i := ⟨_, fun _ => rfl⟩
  simp only [← hσ] at hS ⊢
  obtain ⟨g, gX, gC⟩ : ∃ g : V → ℤ, (∀ m ∈ X, g m = M₀ * η m - σ m) ∧ ∀ v ∉ X, g v = D * f v :=
    ⟨fun v => if v ∈ X then M₀ * η v - σ v else D * f v, fun m hm => if_pos hm, fun v hv => if_neg hv⟩
  have gS : ∀ m ∈ X, |g m| ≤ S₀ := fun m hm => by rw [gX m hm]; exact hS m hm
  have gT : ∀ m ∈ Tg, g m = D * (4 * t₀) := fun m hm => by rw [gC m (hTg m hm).2.1, f2 m hm]
  have gz : g z = 0 := by rw [gC z hzX, f1.zero, mul_zero]
  have gσ : ∀ m ∈ X ∪ Tg, g m = -γ m - σ m := fun m hm => by
    by_cases hT : m ∈ Tg
    · rw [gT m hT, hγT m hT, hσ, St.vT m hT]; simp
    · rw [gX m ((mem_union.1 hm).resolve_right hT), hγX m hT]; ring
  -- values of the family
  obtain ⟨val, hval⟩ : ∃ val, val = fval N S vec p o₁ o₂ x₀ γ c kd x := ⟨_, rfl⟩
  rw [← hval] at x2
  have v1 : ∀ m ∈ X ∪ Tg, val (.inl m) = -g m := fun m hm => by
    rw [gσ m hm, hσ, hval]; simp only [fval, fv, fc]; ring
  have v2 : ∀ m ∈ X ∪ Tg, p m ∈ X → val (.inr (.inl m)) = g (p m) - g m := fun m hm hp => by
    rw [gσ m hm, gσ _ (mem_union_left _ hp), hσ, hσ, hval]
    simp only [fval, fv, fc, Pi.sub_apply, sub_mul, sum_sub_distrib]; ring
  have ofX : ∀ m ∈ X ∪ Tg, (o₁ m ∈ X ∧ g (o₁ m) = -σ (o₁ m)) ∧ (o₂ m ∈ X ∧ g (o₂ m) = -σ (o₂ m)) := fun m hm => by
    have key : ∀ a ∈ N ∪ S, a ∈ X ∧ g a = -σ a := fun a ha => by
      have h1 : a ∈ X := by rw [hX]; exact mem_union_left _ ha
      refine ⟨h1, ?_⟩
      rw [gσ a (mem_union_left _ h1)]
      rcases mem_union.1 ha with h3 | h3
      · rw [γN a h3]; ring
      · rw [γS a h3]; ring
    rw [hX] at hm
    rcases Fam.cls4 hm with h1 | h1 | h1 | h1
    · rw [(St.oN m (mem_union_left _ h1)).1, (St.oN m (mem_union_left _ h1)).2]
      exact ⟨key m (mem_union_left _ h1), key m (mem_union_left _ h1)⟩
    · rw [(St.oN m (mem_union_right _ h1)).1, (St.oN m (mem_union_right _ h1)).2]
      exact ⟨key m (mem_union_right _ h1), key m (mem_union_right _ h1)⟩
    · rw [(St.oK m h1).2]
      exact ⟨key _ (mem_union_left _ (St.oK m h1).1), key _ (mem_union_left _ (St.oK m h1).1)⟩
    · exact ⟨key _ (mem_union_left _ (St.oT m h1).1), key _ (mem_union_left _ (St.oT m h1).2.1)⟩
  have gx₀ : g x₀ = -σ x₀ := by rw [gσ x₀ (mem_union_left _ xX), γx]; ring
  have cvs : ∀ (m : V) (q : ℕ) (y : V → ℤ), ∑ i ∈ vars N S x₀, cv vec o₁ o₂ x₀ m q i * y i = ∑ i ∈ vars N S x₀, vec m i * y i +
      (if 1 ≤ q then ∑ i ∈ vars N S x₀, vec (o₁ m) i * y i else 0) + (if 2 ≤ q then ∑ i ∈ vars N S x₀, vec (o₂ m) i * y i else 0) +
      if 3 ≤ q then ∑ i ∈ vars N S x₀, vec x₀ i * y i else 0 := fun m q y => by
    simp only [cv, Pi.add_apply]
    split_ifs <;> simp only [Pi.zero_apply, add_zero, add_mul, sum_add_distrib, zero_mul, sum_const_zero]
  have v3 : ∀ m ∈ X ∪ Tg, ∀ k, val (.inr (.inr ⟨m, k⟩)) = c m k - (if 1 ≤ kd m k then g (o₁ m) else 0) -
      (if 2 ≤ kd m k then g (o₂ m) else 0) - (if 3 ≤ kd m k then g x₀ else 0) - g m := fun m hm k => by
    obtain ⟨⟨-, e1⟩, ⟨-, e2⟩⟩ := ofX m hm
    rw [gσ m hm, e1, e2, gx₀, hval]
    simp only [fval, fv, fc]
    rw [cvs, ← hσ, ← hσ, ← hσ, ← hσ]
    split_ifs <;> ring
  -- the walks
  have cvg : ∀ i ≤ r, g (conv (i + 1)) = g (conv 0) + M₀ * h i := fun i hi => by
    have k1 := hcv (i + 1) (by omega)
    have e1 : σ (conv (i + 1)) = σ x₀ := by rw [hσ, hσ, St.vK _ k1, St.vK _ St.x0]
    rw [gX _ (by rw [hX]; exact mem_union_right _ k1), hηc i hi, e1, hcv0, gx₀]; ring
  have wk : ∀ m, m ∈ X ∪ Tg ∧ p m ∉ X ∧ p m ≠ z → ∃ (π e : ℕ → ℤ) (ws : ℕ → V), π 0 = D * f (p m) ∧ π (Kn m) = 0 ∧
      (∀ i < Kn m, (e i = 1 ∨ e i = -1) ∧ ws i ∈ X ∧ π (i + 1) = π i + e i * g (ws i)) ∧
      ∀ k < Kn m, π k - g m = val (.inr (.inr ⟨m, k⟩)) := fun m hm => by
    obtain ⟨π, e, w', w1, w2, w3, w4⟩ := walk_two (dg4 m hm) (dg5 m hm) (dg2 m hm) (dg3 m hm) (g (o₁ m)) (g (o₂ m)) (fun i => g (conv i)) cvg
    obtain ⟨⟨o1, -⟩, ⟨o2, -⟩⟩ := ofX m hm.1
    refine ⟨π, e, fun i => (w' i).elim (o₁ m) fun y => y.elim (o₂ m) conv, w1, by rw [hKn]; exact w2, fun i hi => ?_, fun k hk => ?_⟩
    · rw [hKn] at hi
      obtain ⟨a1, a2, a3⟩ := w3 i hi
      refine ⟨a1, ?_, ?_⟩
      · show ((w' i).elim (o₁ m) fun y => y.elim (o₂ m) conv) ∈ X
        rcases e1 : w' i with - | (- | q)
        · exact o1
        · exact o2
        · show conv q ∈ X
          rw [hX]; exact mem_union_right _ (hcv q (a2 q e1))
      · rw [a3]
        show _ = π i + e i * g ((w' i).elim (o₁ m) fun y => y.elim (o₂ m) conv)
        rcases w' i with - | (- | q) <;> rfl
    · rw [hKn] at hk
      rw [v3 m hm.1 k, w4 k hk, hc, hkd, hcv0]
  choose! π e ws wk1 wk2 wk3 wk4 using wk
  -- divisibility
  have xρ : ∀ y : V → ℤ, Y ∣ ∑ i ∈ vars N S x₀, y i * x i - ∑ i ∈ vars N S x₀, y i * ρ i := fun y => by
    rw [← sum_sub_distrib]
    refine dvd_sum fun i hi => ?_
    obtain ⟨k, -, e1⟩ := x1 i hi
    rw [e1, show y i * (ρ i + M * k) - y i * ρ i = M * (y i * k) by ring]; exact hYM.mul_right _
  have YD : Y ∣ D := hYM₀.trans MD
  have Yγ : ∀ m, Y ∣ γ m := fun m => by
    by_cases hT : m ∈ Tg
    · rw [hγT m hT]; exact (dvd_neg).2 (YD.mul_right _)
    · rw [hγX m hT]; exact (dvd_neg).2 (hYM₀.mul_right _)
  have Yc : ∀ m k, Y ∣ c m k := fun m k => by rw [hc]; exact cq_dvd hYM₀ (YD.mul_right _) k
  have Yg : ∀ s ∈ X, Y ∣ g s + ∑ i ∈ vars N S x₀, vec s i * ρ i := fun s hs => by
    have h1 := xρ (vec s)
    rw [gσ s (mem_union_left _ hs), hσ]
    have := dvd_add (Yγ s) h1
    rw [← dvd_neg] at this
    convert this using 1; ring
  have Yv : ∀ m k, Y ∣ val (.inr (.inr ⟨m, k⟩)) - ∑ i ∈ vars N S x₀, cv vec o₁ o₂ x₀ m (kd m k) i * ρ i := fun m k => by
    have := dvd_add (xρ (cv vec o₁ o₂ x₀ m (kd m k))) (dvd_add (Yc m k) (Yγ m))
    rw [hval]; simp only [fval, fv, fc]
    convert this using 1; ring
  have mfam : ∀ j ∈ fam X (X ∪ Tg) z p Kn, (∃ m ∈ X ∪ Tg, j = .inl m) ∨ (∃ m ∈ X ∪ Tg, p m ∈ X ∧ j = .inr (.inl m)) ∨
      ∃ m ∈ X ∪ Tg, p m ∉ X ∧ p m ≠ z ∧ ∃ k < Kn m, j = .inr (.inr ⟨m, k⟩) := fun j hj => mem_fam hj
  have Dt : 0 < D * (4 * t₀) := mul_pos D0 ht0
  -- small labels
  have small : ∀ j, ((∃ m ∈ X ∪ Tg, j = .inl m) ∨ ∃ m ∈ X ∪ Tg, p m ∈ X ∧ j = .inr (.inl m)) → |val j| ≤ D * b := fun j hj => by
    have g1 : ∀ m ∈ X ∪ Tg, |g m| ≤ S₀ + D * (4 * t₀) := fun m hm => by
      rcases mem_union.1 hm with h1 | h1
      · have := gS m h1; linarith
      · rw [gT m h1, abs_of_pos Dt]; linarith
    rcases hj with ⟨m, hm, rfl⟩ | ⟨m, hm, hp, rfl⟩
    · rw [v1 m hm, abs_neg]; have := g1 m hm; linarith
    · rw [v2 m hm hp]
      have := abs_sub (g (p m)) (g m)
      have := g1 m hm
      have := gS _ hp
      linarith
  -- first steps of walks: value `D (f (p m)) - g m`
  have first : ∀ m ∈ X ∪ Tg, ∀ k, kd m k = 0 → k = 0 ∧ val (.inr (.inr ⟨m, k⟩)) = D * f (p m) - g m := fun m hm k h1 => by
    have h3 := H.k0 m k h1
    subst h3
    refine ⟨rfl, ?_⟩
    rw [v3 m hm 0, h1, c00]; simp
  have kd3 : ∀ m k, kd m k ≤ 3 := H.k3
  -- an ordinary label is no label of the family
  have K1 : ∀ v ∈ C \ X, v ≠ z → ∀ j ∈ fam X (X ∪ Tg) z p Kn, (∀ m ∈ Tg, j ≠ .inl m) → |D * f v| ≠ |val j| := fun v hv hvz j hj hjT e1 => by
    have hsm : ((∃ m ∈ X ∪ Tg, j = .inl m) ∨ ∃ m ∈ X ∪ Tg, p m ∈ X ∧ j = .inr (.inl m)) → False := fun hj' => by
      have h1 := small j hj'
      by_cases hvT : v ∈ Tg
      · have h3 : (.inl v : LIdx V) ∈ fam X (X ∪ Tg) z p Kn := inl_mem_disjSum.2 (mem_union_right _ hvT)
        refine hjT v hvT ((x2 _ h3).2.1 j hj ?_).symm
        rw [← e1, v1 v (mem_union_right _ hvT), abs_neg, gC v ((mC v).1 hv).2]
      · rcases f4 v hv hvz hvT with h3 | h3 | h3
        · rw [← e1, abs_mul, abs_of_pos D0] at h1
          exact absurd (mul_lt_mul_of_pos_left h3 D0) (not_lt.2 h1)
        · refine (x2 j hj).2.2 (D * (2 * t₀)) (by simp) ?_
          rw [← e1, abs_mul, abs_mul, show |f v| = 2 * t₀ by linarith, abs_of_pos (by linarith : (0:ℤ) < 2 * t₀)]
        · refine (x2 j hj).2.2 (D * t₀) (by simp) ?_
          rw [← e1, abs_mul, abs_mul, show |f v| = t₀ by linarith, abs_of_pos (by linarith : (0:ℤ) < t₀)]
    rcases mfam j hj with h1 | h1 | ⟨m, hm, hp, hpz, k, hk, rfl⟩
    · exact hsm (Or.inl h1)
    · exact hsm (Or.inr h1)
    · have h3 : Y ∣ val (.inr (.inr ⟨m, k⟩)) := by
        rw [← dvd_abs, ← e1, dvd_abs]; exact YD.mul_right _
      have h4 := (dvd_sub_right h3).1 (Yv m k)
      by_cases h5 : kd m k = 0
      · obtain ⟨rfl, h6⟩ := first m hm k h5
        rcases mem_union.1 hm with h7 | h7
        · rw [h5] at h4
          refine hR1 m h7 ?_
          simpa [cv] using h4
        · rw [h6, gT m h7, ← mul_sub, abs_mul, abs_mul] at e1
          exact (f8 m h7 hp hpz).2 v hv (mul_left_cancel₀ (abs_pos.2 D0.ne').ne' e1)
      · exact (hR2 m hm hp hpz _ (Nat.one_le_iff_ne_zero.2 h5) (kd3 m k)).1 h4
  -- the leaf of a child of a site
  have big : ∀ v ∈ C \ X, v ≠ z → v ∉ Tg → p v ∈ X → 12 * (D * b) ≤ D * f v := fun v hv hvz hvT hp => by
    have h1 := (f5 v hv hvz hvT hp).1
    have := mul_le_mul_of_nonneg_left (show 12 * b ≤ f v by linarith) D0.le
    linarith
  have DbS : S₀ < D * b := by linarith
  have K2 : ∀ a ∈ C \ X, a ≠ z → a ∉ Tg → p a ∈ X → ∀ j ∈ fam X (X ∪ Tg) z p Kn, |g (p a) - D * f a| ≠ |val j| :=
    fun a ha haz haT hpa j hj e1 => by
      have h0 := big a ha haz haT hpa
      have hs := abs_le.1 (gS _ hpa)
      have hsm : ((∃ m ∈ X ∪ Tg, j = .inl m) ∨ ∃ m ∈ X ∪ Tg, p m ∈ X ∧ j = .inr (.inl m)) → False := fun hj' => by
        have h1 := small j hj'
        rw [← e1, abs_of_neg (by linarith)] at h1; linarith
      rcases mfam j hj with h1 | h1 | ⟨m, hm, hp, hpz, k, hk, rfl⟩
      · exact hsm (Or.inl h1)
      · exact hsm (Or.inr h1)
      · have h3 := Yv m k
        have h4 : Y ∣ g (p a) - D * f a + ∑ i ∈ vars N S x₀, vec (p a) i * ρ i := by
          have := dvd_sub (Yg _ hpa) (YD.mul_right (f a)); convert this using 1; ring
        by_cases h5 : kd m k = 0
        · obtain ⟨rfl, h6⟩ := first m hm k h5
          rcases mem_union.1 hm with h7 | h7
          · rw [h6] at e1
            have hs' := abs_le.1 (gS _ h7)
            have hpm := pCX m hm hp
            by_cases h8 : p m = a
            · rw [h8] at e1
              rcases abs_eq_abs.1 e1 with e1 | e1
              · linarith
              · have h9 : (.inl m : LIdx V) = .inl (p a) := by
                  refine (x2 _ (inl_mem_disjSum.2 hm)).2.1 _ (inl_mem_disjSum.2 (mem_union_left _ hpa)) ?_
                  rw [v1 m hm, v1 _ (mem_union_left _ hpa), show g m = g (p a) by linarith]
                have h10 := Sum.inl.inj h9
                have h11 := pκ m hm
                have h12 := hdec a ((mC a).1 ha).1 haz
                rw [h8] at h11; rw [← h10] at h12; omega
            · by_cases h9 : p m ∈ Tg ∨ p (p m) ∉ X
              · -- the parent is far from the interval of `a`
                have h10 := f6 _ hpm hpz h9
                obtain ⟨h11, h12, -⟩ := f5 a ha haz haT hpa
                have key : D * (12 * (B * W)) < |(|D * f (p m)|) - D * f a| ∨ D * (12 * (B * W)) ≤ |(|D * f (p m)|) - D * f a| := by
                  right
                  rw [abs_mul, abs_of_pos D0, ← mul_sub, abs_mul, abs_of_pos D0]
                  refine mul_le_mul_of_nonneg_left ?_ D0.le
                  rcases h10 with h10 | h10
                  · rw [abs_of_neg (by linarith [Int.natCast_nonneg W, mul_nonneg (Int.natCast_nonneg B) (Int.natCast_nonneg W)])]; linarith
                  · rw [abs_of_nonneg (by linarith [mul_nonneg (Int.natCast_nonneg B) (Int.natCast_nonneg W)])]; linarith
                have key' : D * (12 * (B * W)) ≤ |(|D * f (p m)|) - D * f a| := key.elim le_of_lt id
                have h13 : |(|D * f (p m)|) - D * f a| ≤ 2 * S₀ := by
                  rw [abs_le]
                  rcases abs_cases (D * f (p m)) with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rcases abs_cases (D * f (p m) - g m) with ⟨q3, q4⟩ | ⟨q3, q4⟩ <;>
                    rw [abs_of_neg (by linarith), q3] at e1 <;> rw [q1] <;> constructor <;> linarith
                linarith
              · push_neg at h9
                have h10 := big _ hpm hpz h9.1 h9.2
                have h11 := f7 a ha _ hpm haz hpz haT h9.1 hpa h9.2 (Ne.symm h8) (Or.inr ⟨m, h7, rfl⟩)
                have h12 := mul_le_mul_of_nonneg_left h11 D0.le
                have h13 : D * |f a - f (p m)| = |D * f a - D * f (p m)| := by rw [← mul_sub, abs_mul, abs_of_pos D0]
                have h14 : |D * f a - D * f (p m)| ≤ 2 * S₀ := by
                  rw [abs_le]
                  rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at e1
                  constructor <;> linarith
                linarith
          · -- the tag: residue
            have h8 : Y ∣ g (p a) - D * f a := by
              rw [← dvd_abs, e1, dvd_abs, h6, gT m h7, ← mul_sub]; exact YD.mul_right _
            exact hR1 _ hpa ((dvd_add_right h8).1 h4)
        · obtain ⟨-, h6⟩ := hR2 m hm hp hpz _ (Nat.one_le_iff_ne_zero.2 h5) (kd3 m k)
          obtain ⟨h7, h8⟩ := h6 _ hpa
          rcases abs_eq_abs.1 e1 with e1 | e1
          · refine h8 ?_
            rw [e1] at h4
            have := dvd_sub h4 h3; convert this using 1; ring
          · refine h7 (fun h9 h10 h11 => ?_) ?_
            · -- the tag at its first offset site: the free labels
              rw [v3 m hm, h10, if_pos le_rfl, if_neg (by norm_num), if_neg (by norm_num), gT m h9, h11] at e1
              have h12 := cq_one (t := tt m) (M₀ := M₀) (p := D * f (p m)) (s := s m) ((hkd m k).symm.trans h10)
              rw [← hc] at h12
              have h13 := big a ha haz haT hpa
              have h14 : 0 < D * (4 * t₀) := mul_pos D0 ht0
              have h15 : 0 ≤ D * b := mul_nonneg D0.le (by linarith)
              rcases h12 with h12 | h12 <;> rw [h12] at e1
              · exact (f8 m h9 hp hpz).2 a ha (by rw [mul_left_cancel₀ D0.ne' (show D * f a = D * (f (p m) - 4 * t₀) by linarith)])
              · linarith
            rw [e1] at h4
            have := dvd_add h4 h3
            rw [← dvd_neg] at this; convert this using 1; ring
  -- two such leaves
  have K3 : ∀ a ∈ C \ X, a ≠ z → a ∉ Tg → p a ∈ X → ∀ a' ∈ C \ X, a' ≠ z → a' ∉ Tg → p a' ∈ X →
      |g (p a) - D * f a| = |g (p a') - D * f a'| → a = a' := fun a ha haz haT hpa a' ha' haz' haT' hpa' e1 => by
    refine Classical.byContradiction fun hne => ?_
    have h0 := big a ha haz haT hpa
    have h0' := big a' ha' haz' haT' hpa'
    have hs := abs_le.1 (gS _ hpa)
    have hs' := abs_le.1 (gS _ hpa')
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at e1
    by_cases h1 : p a = p a'
    · rw [h1] at e1
      have h3 : f a = f a' := mul_left_cancel₀ D0.ne' (by linarith)
      exact hne (f1.inj a ha a' ha' (by rw [h3]))
    · have h3 := mul_le_mul_of_nonneg_left (f7 a ha a' ha' haz haz' haT haT' hpa hpa' hne (Or.inl h1)) D0.le
      have h4 : D * |f a - f a'| = |D * f a - D * f a'| := by rw [← mul_sub, abs_mul, abs_of_pos D0]
      have h5 : |D * f a - D * f a'| ≤ 2 * S₀ := by rw [abs_le]; constructor <;> linarith
      linarith
  -- the index set of the leaves
  obtain ⟨nl, hnl⟩ : ∃ nl : V → ℕ, ∀ v, nl v = if p v ∈ X then 1 else if v ∈ X ∪ Tg ∧ p v ≠ z then Kn v else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Σ _ : V, ℕ), I = (C.erase z).sigma fun v => range (nl v) := ⟨_, rfl⟩
  obtain ⟨lab, hl1, hl2⟩ : ∃ lab : (Σ _ : V, ℕ) → ℤ, (∀ v k, p v ∈ X → lab ⟨v, k⟩ = g (p v) - g v) ∧
      ∀ v k, p v ∉ X → lab ⟨v, k⟩ = -e v k * (π v k - g v) :=
    ⟨fun i => if p i.1 ∈ X then g (p i.1) - g i.1 else -e i.1 i.2 * (π i.1 i.2 - g i.1), fun v k hv => if_pos hv, fun v k hv => if_neg hv⟩
  obtain ⟨site, hs1, hs2⟩ : ∃ site : (Σ _ : V, ℕ) → V, (∀ v k, p v ∈ X → site ⟨v, k⟩ = p v) ∧ ∀ v k, p v ∉ X → site ⟨v, k⟩ = ws v k :=
    ⟨fun i => if p i.1 ∈ X then p i.1 else ws i.1 i.2, fun v k hv => if_pos hv, fun v k hv => if_neg hv⟩
  have mI : ∀ i ∈ I, (∃ v ∈ C, v ≠ z ∧ p v ∈ X ∧ i = ⟨v, 0⟩) ∨ ∃ v ∈ X ∪ Tg, p v ∉ X ∧ p v ≠ z ∧ ∃ k < Kn v, i = ⟨v, k⟩ := fun ⟨v, k⟩ hi => by
    rw [hI, mem_sigma, mem_erase, mem_range] at hi
    obtain ⟨⟨h1, h3⟩, h4⟩ := hi
    simp only at h1 h3 h4
    rw [hnl] at h4
    split_ifs at h4 with h5 h6
    · exact Or.inl ⟨v, h3, h1, h5, by rw [Nat.lt_one_iff.1 h4]⟩
    · exact Or.inr ⟨v, h6.1, h5, h6.2, k, h4, rfl⟩
    · exact absurd h4 (Nat.not_lt_zero _)
  -- three kinds of leaves
  have cls : ∀ i ∈ I, (∃ j ∈ fam X (X ∪ Tg) z p Kn, |lab i| = |val j| ∧ i.1 ∈ X ∪ Tg ∧
        ((p i.1 ∈ X ∧ j = .inr (.inl i.1) ∧ i.2 = 0) ∨ (p i.1 ∉ X ∧ p i.1 ≠ z ∧ i.2 < Kn i.1 ∧ j = .inr (.inr i)))) ∨
      ∃ a ∈ C \ X, a ≠ z ∧ a ∉ Tg ∧ p a ∈ X ∧ i = ⟨a, 0⟩ ∧ lab i = g (p a) - D * f a := fun i hi => by
    rcases mI i hi with ⟨v, hv, hvz, hp, rfl⟩ | ⟨v, hv, hp, hpz, k, hk, rfl⟩
    · by_cases hvY : v ∈ X ∪ Tg
      · exact Or.inl ⟨.inr (.inl v), inr_mem_disjSum.2 (inl_mem_disjSum.2 (mem_filter.2 ⟨hvY, hp⟩)), by rw [hl1 v 0 hp, v2 v hvY hp], hvY,
          Or.inl ⟨hp, rfl, rfl⟩⟩
      · rw [mem_union, not_or] at hvY
        exact Or.inr ⟨v, (mC v).2 ⟨hv, hvY.1⟩, hvz, hvY.2, hp, rfl, by rw [hl1 v 0 hp, gC v hvY.1]⟩
    · refine Or.inl ⟨.inr (.inr ⟨v, k⟩), inr_mem_disjSum.2 (inr_mem_disjSum.2 (mem_sigma.2 ⟨mem_filter.2 ⟨hv, hp, hpz⟩, mem_range.2 hk⟩)), ?_, hv,
        Or.inr ⟨hp, hpz, hk, rfl⟩⟩
      rw [hl2 v k hp, ← wk4 v ⟨hv, hp, hpz⟩ k hk, abs_mul, abs_neg]
      rcases (wk3 v ⟨hv, hp, hpz⟩ k hk).1 with h1 | h1 <;> rw [h1] <;> simp
  have sX : ∀ i ∈ I, site i ∈ X := fun i hi => by
    rcases mI i hi with ⟨v, hv, hvz, hp, rfl⟩ | ⟨v, hv, hp, hpz, k, hk, rfl⟩
    · rw [hs1 v 0 hp]; exact hp
    · rw [hs2 v k hp]; exact (wk3 v ⟨hv, hp, hpz⟩ k hk).2.1
  -- counts
  have cE : (I.filter fun i => i.1 ∈ X ∪ Tg).card ≤ (X ∪ Tg).card * (Km + 1) := by
    have h1 : (I.filter fun i => i.1 ∈ X ∪ Tg) ⊆ (X ∪ Tg).sigma fun _ => range (Km + 1) := fun i hi => by
      obtain ⟨h1, h3⟩ := mem_filter.1 hi
      refine mem_sigma.2 ⟨h3, mem_range.2 ?_⟩
      rcases mI i h1 with ⟨v, hv, hvz, hp, rfl⟩ | ⟨v, hv, hp, hpz, k, hk, rfl⟩
      · exact Nat.succ_pos _
      · have := Kle v hv hp hpz; simp only; omega
    refine (card_le_card h1).trans (le_of_eq ?_)
    rw [card_sigma, sum_const, card_range, smul_eq_mul]
  have cS : ∀ m, (I.filter fun i => site i = m).card ≤ ((C \ X).filter fun a => p a = m).card + (X ∪ Tg).card * (Km + 1) := fun m => by
    have h1 : (I.filter fun i => site i = m) ⊆ (((C \ X).filter fun a => p a = m).image fun a => (⟨a, 0⟩ : Σ _ : V, ℕ)) ∪
        I.filter fun i => i.1 ∈ X ∪ Tg := fun i hi => by
      obtain ⟨h1, h3⟩ := mem_filter.1 hi
      rcases cls i h1 with ⟨j, -, -, h4, -⟩ | ⟨a, ha, -, -, hp, rfl, -⟩
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h4⟩)
      · refine mem_union_left _ (mem_image.2 ⟨a, mem_filter.2 ⟨ha, ?_⟩, rfl⟩)
        rw [hs1 a 0 hp] at h3; exact h3
    exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le cE))
  haveI : Nonempty (Σ _ : V, ℕ) := ⟨⟨z, 0⟩⟩
  -- the balance
  have bal : ∑ v ∈ C.erase z, ({|g v|} : Multiset ℤ) + ∑ i ∈ I, {|lab i|} =
      ∑ v ∈ C.erase z, {|g v - g (p v)|} + ∑ i ∈ I, {|lab i - g (site i)|} := by
    obtain ⟨p', hp'⟩ : ∃ p' : V → V, p' = fun c => if c ∈ Tg ∨ p c ∈ X then z else p c := ⟨_, rfl⟩
    rw [← hp'] at f1
    have e0 : (C.erase z).filter (fun v => v ∉ X) = (C \ X).erase z := by
      ext v; simp only [mem_filter, mem_erase, mem_sdiff]; tauto
    have s1 : ∑ v ∈ C.erase z, ({|g v|} : Multiset ℤ) = ∑ v ∈ C.erase z, if v ∈ X then {|g v|} else {|D * f v - D * f (p' v)|} := by
      rw [← sum_filter_add_sum_filter_not (C.erase z) (fun v => v ∈ X) (fun v => ({|g v|} : Multiset ℤ)),
        ← sum_filter_add_sum_filter_not (C.erase z) (fun v => v ∈ X) (fun v => if v ∈ X then ({|g v|} : Multiset ℤ) else {|D * f v - D * f (p' v)|})]
      refine congrArg₂ (· + ·) (sum_congr rfl fun v hv => by rw [if_pos (mem_filter.1 hv).2]) ?_
      rw [e0]
      have h1 := congrArg (Multiset.map fun a : ℤ => D * a) f1.bal
      rw [Multiset.map_map, Multiset.map_map, val_map_sum, val_map_sum] at h1
      refine (sum_congr rfl fun v hv => ?_).trans (h1.trans (sum_congr rfl fun v hv => ?_)) <;>
        have hv' := ((mC v).1 (mem_of_mem_erase hv)).2
      · rw [gC v hv', Function.comp_apply, abs_mul, abs_of_pos D0]
      · rw [if_neg hv', Function.comp_apply, ← mul_sub, abs_mul, abs_of_pos D0]
    rw [s1, hI, sum_sigma, sum_sigma, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨hvz, hvC⟩ := mem_erase.1 hv
    by_cases hp : p v ∈ X
    · rw [hnl, if_pos hp, sum_range_one, sum_range_one, hl1 v 0 hp, hs1 v 0 hp]
      have h1 := child_bal (g v) (g (p v))
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, ← Multiset.singleton_add, ← Multiset.singleton_add] at h1
      have h3 : (if v ∈ X then ({|g v|} : Multiset ℤ) else {|D * f v - D * f (p' v)|}) = {|g v|} := by
        split_ifs with h4
        · rfl
        · rw [hp']; simp only; rw [if_pos (Or.inr hp), f1.zero, mul_zero, sub_zero, gC v h4]
      rw [h3, h1, add_comm]
    · by_cases hw : v ∈ X ∪ Tg ∧ p v ≠ z
      · obtain ⟨hvY, hpz⟩ := hw
        rw [hnl, if_neg hp, if_pos (show v ∈ X ∪ Tg ∧ p v ≠ z from ⟨hvY, hpz⟩)]
        have h3 : (if v ∈ X then ({|g v|} : Multiset ℤ) else {|D * f v - D * f (p' v)|}) = {|g v|} := by
          split_ifs with h4
          · rfl
          · rw [hp']; simp only; rw [if_pos (Or.inl ((mem_union.1 hvY).resolve_left h4)), f1.zero, mul_zero, sub_zero, gC v h4]
        have h4 := walk_bal (Kn v) (π v) (fun i => g (ws v i)) (e v) (g v) (fun i hi => (wk3 v ⟨hvY, hp, hpz⟩ i hi).1)
          (fun i hi => (wk3 v ⟨hvY, hp, hpz⟩ i hi).2.2) (wk2 v ⟨hvY, hp, hpz⟩)
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, wk1 v ⟨hvY, hp, hpz⟩, ← gC _ hp, abs_sub_comm (g (p v))] at h4
        rw [h3]
        refine Eq.trans ?_ (h4.trans ?_)
        · refine congrArg₂ (· + ·) rfl ?_
          rw [← range_val, val_map_sum]; exact sum_congr rfl fun k _ => by rw [hl2 v k hp]
        · refine congrArg₂ (· + ·) rfl ?_
          rw [← range_val, val_map_sum]; exact sum_congr rfl fun k _ => by rw [hl2 v k hp, hs2 v k hp]
      · rw [hnl, if_neg hp, if_neg hw, range_zero, sum_empty, sum_empty, add_zero, add_zero]
        rw [not_and_or, not_not] at hw
        split_ifs with h4
        · have h5 := hw.resolve_left (fun h' => h' (mem_union_left _ h4))
          rw [h5, gz, sub_zero]
        · rw [gC v h4, gC _ hp, hp']; simp only
          split_ifs with h5
          · have h6 := h5.resolve_right hp
            rw [hw.resolve_left (fun h' => h' (mem_union_right _ h6))]
          · rfl
  -- all labels differ
  have hne : ∀ v ∈ C, v ≠ z → g v ≠ 0 := fun v hv hvz => by
    by_cases h1 : v ∈ X
    · have h3 := (x2 _ (inl_mem_disjSum.2 (mem_union_left Tg h1))).1
      rw [v1 v (mem_union_left _ h1)] at h3
      exact fun h4 => h3 (by rw [h4, neg_zero])
    · rw [gC v h1]; exact mul_ne_zero D0.ne' (f1.ne v ((mC v).2 ⟨hv, h1⟩) hvz)
  have mix : ∀ v ∈ C, v ∉ X → ∀ m ∈ X, |g v| ≠ |g m| := fun v hv h1 m hm e1 => by
    by_cases hvz : v = z
    · rw [hvz, gz, abs_zero] at e1
      exact hne m (hXC hm) (fun e2 => hzX (e2 ▸ hm)) (abs_eq_zero.1 e1.symm)
    · refine K1 v ((mC v).2 ⟨hv, h1⟩) hvz (.inl m) (inl_mem_disjSum.2 (mem_union_left _ hm)) (fun m' hm' e2 => ?_)
        (by rw [← gC v h1, e1, v1 m (mem_union_left _ hm), abs_neg])
      rw [Sum.inl.inj e2] at hm; exact (hTg m' hm').2.1 hm
  have hinj : ∀ v ∈ C, ∀ w ∈ C, |g v| = |g w| → v = w := fun v hv w hw e1 => by
    by_cases h1 : v ∈ X <;> by_cases h3 : w ∈ X
    · refine Sum.inl.inj ((x2 _ (inl_mem_disjSum.2 (mem_union_left Tg h1))).2.1 _ (inl_mem_disjSum.2 (mem_union_left Tg h3)) ?_)
      rw [v1 v (mem_union_left _ h1), v1 w (mem_union_left _ h3), abs_neg, abs_neg, e1]
    · exact absurd e1.symm (mix w hw h3 v h1)
    · exact absurd e1 (mix v hv h1 w h3)
    · rw [gC v h1, gC w h3, abs_mul, abs_mul] at e1
      exact f1.inj v ((mC v).2 ⟨hv, h1⟩) w ((mC w).2 ⟨hw, h3⟩) (mul_left_cancel₀ (abs_pos.2 D0.ne').ne' e1)
  have hinj' : ∀ i ∈ I, ∀ i' ∈ I, |lab i| = |lab i'| → i = i' := fun i hi i' hi' e1 => by
    rcases cls i hi with ⟨j, j1, j2, j3, j4⟩ | ⟨a, a1, a2, a3, a4, rfl, a5⟩ <;>
      rcases cls i' hi' with ⟨j', j1', j2', j3', j4'⟩ | ⟨a', a1', a2', a3', a4', rfl, a5'⟩
    · have h1 := (x2 j j1).2.1 j' j1' (by rw [← j2, ← j2', e1])
      obtain ⟨v, k⟩ := i
      obtain ⟨v', k'⟩ := i'
      simp only at j4 j4'
      rcases j4 with ⟨-, j5, j6⟩ | ⟨-, -, -, j5⟩ <;> rcases j4' with ⟨-, j5', j6'⟩ | ⟨-, -, -, j5'⟩ <;> rw [j5, j5'] at h1
      · rw [Sum.inl.inj (Sum.inr.inj h1), j6, j6']
      · exact absurd (Sum.inr.inj h1) (by simp)
      · exact absurd (Sum.inr.inj h1) (by simp)
      · exact Sum.inr.inj (Sum.inr.inj h1)
    · rw [j2, a5'] at e1; exact absurd e1.symm (K2 a' a1' a2' a3' a4' j j1)
    · rw [j2', a5] at e1; exact absurd e1 (K2 a a1 a2 a3 a4 j' j1')
    · rw [a5, a5'] at e1; rw [K3 a a1 a2 a3 a4 a' a1' a2' a3' a4' e1]
  have hsep : ∀ v ∈ C, ∀ i ∈ I, |g v| ≠ |lab i| := fun v hv i hi e1 => by
    by_cases hvX : v ∈ X
    · have hv' := mem_union_left Tg hvX
      have h1 : |g v| = |val (.inl v)| := by rw [v1 v hv', abs_neg]
      have h3 : (.inl v : LIdx V) ∈ fam X (X ∪ Tg) z p Kn := inl_mem_disjSum.2 hv'
      rcases cls i hi with ⟨j, j1, j2, j3, j4⟩ | ⟨a, a1, a2, a3, a4, rfl, a5⟩
      · have h4 := (x2 _ h3).2.1 j j1 (by rw [← h1, e1, j2])
        rcases j4 with ⟨-, j5, -⟩ | ⟨-, -, -, j5⟩ <;> rw [j5] at h4 <;> exact absurd h4 (by simp)
      · rw [h1, a5] at e1; exact K2 a a1 a2 a3 a4 _ h3 e1.symm
    · have hvC := (mC v).2 ⟨hv, hvX⟩
      by_cases hvz : v = z
      · rw [hvz, gz, abs_zero] at e1
        have h4 := abs_eq_zero.1 e1.symm
        rcases cls i hi with ⟨j, j1, j2, -, -⟩ | ⟨a, a1, a2, a3, a4, rfl, a5⟩
        · rw [h4, abs_zero] at j2; exact (x2 j j1).1 (abs_eq_zero.1 j2.symm)
        · rw [h4] at a5
          have := big a a1 a2 a3 a4
          have := (abs_le.1 (gS _ a4)).2
          linarith
      rcases cls i hi with ⟨j, j1, j2, j3, j4⟩ | ⟨a, a1, a2, a3, a4, rfl, a5⟩
      · refine K1 v hvC hvz j j1 (fun m _ e2 => ?_) (by rw [← gC v hvX, e1, j2])
        rcases j4 with ⟨-, j5, -⟩ | ⟨-, -, -, j5⟩ <;> rw [j5] at e2 <;> exact absurd e2 (by simp)
      · have h4 : Y ∣ lab ⟨a, 0⟩ := by rw [← dvd_abs, ← e1, dvd_abs, gC v hvX]; exact YD.mul_right _
        rw [a5] at h4
        have h5 : Y ∣ g (p a) := by have := dvd_add h4 (YD.mul_right (f a)); rwa [sub_add_cancel] at this
        exact hR1 _ a4 ((dvd_add_right h5).1 (Yg _ a4))
  have hne' : ∀ i ∈ I, lab i ≠ 0 := fun i hi h1 => hsep z hz i hi (by rw [gz, h1])
  obtain ⟨en, g', n1, n2, n3, n4⟩ := attach hz gz hin I site lab Lv (fun i hi => hXC (sX i hi)) hLv (fun m => by
    by_cases hm : m ∈ X
    · exact (cS m).trans (hcap m hm)
    · rw [filter_eq_empty_iff.2 fun i hi (e1 : site i = m) => hm (e1 ▸ sX i hi)]; exact Nat.zero_le _) hne hne' hinj hinj' hsep bal
  have pen : ∀ i ∈ I, p (en i) = site i := fun i hi => (hLv _ _ (n2 i hi).1).2
  -- sizes and divisibility
  have Bd0 : ∀ v ∈ C \ X, |D * f v| ≤ D * (14000 * (B * (B * T))) := fun v hv => by
    rw [abs_mul, abs_of_pos D0]; exact mul_le_mul_of_nonneg_left (f3 v hv).1 D0.le
  have Bdg : ∀ v ∈ C, |g v| ≤ D * (14000 * (B * (B * T))) + S₀ := fun v hv => by
    have := (abs_nonneg _).trans (Bd0 z ((mC z).2 ⟨hz, hzX⟩))
    by_cases h1 : v ∈ X
    · have := gS v h1; linarith
    · rw [gC v h1]; have := Bd0 v ((mC v).2 ⟨hv, h1⟩); linarith
  have Bdl : ∀ i ∈ I, |lab i| ≤ D * (14000 * (B * (B * T))) + 4 * S₀ + D * (4 * t₀) := fun i hi => by
    rcases mI i hi with ⟨v, hv, hvz, hp, rfl⟩ | ⟨v, hv, hp, hpz, k, hk, rfl⟩
    · rw [hl1 v 0 hp]
      have := abs_sub (g (p v)) (g v); have := gS _ hp; have := Bdg v hv; linarith
    · rcases cls _ hi with ⟨j, j1, j2, j3, j4⟩ | ⟨a, a1, a2, a3, a4, a5, -⟩
      · rcases j4 with ⟨j5, -⟩ | ⟨-, -, -, rfl⟩
        · exact absurd j5 hp
        rw [j2, v3 v hv k]
        obtain ⟨⟨o1, -⟩, ⟨o2, -⟩⟩ := ofX v hv
        have q1 := abs_le.1 (gS _ o1); have q2 := abs_le.1 (gS _ o2); have q3 := abs_le.1 (gS _ xX)
        have q4 : |c v k| ≤ D * (14000 * (B * (B * T))) := by
          rw [hc]; rw [hKn] at hk
          exact (cq_abs hM₀ (dg5 v ⟨hv, hp, hpz⟩) (dg2 v ⟨hv, hp, hpz⟩) (dg3 v ⟨hv, hp, hpz⟩) hk).trans (Bd0 _ (pCX v hv hp))
        have q4' := abs_le.1 q4
        have q5 : -(S₀ + D * (4 * t₀)) ≤ g v ∧ g v ≤ S₀ + D * (4 * t₀) := by
          rcases mem_union.1 hv with h7 | h7
          · have := abs_le.1 (gS _ h7); constructor <;> linarith
          · rw [gT v h7]; constructor <;> linarith
        rw [abs_le]; split_ifs <;> constructor <;> linarith
      · have h7 : v = a := congrArg Sigma.fst a5
        rw [h7] at hp; exact absurd a4 hp
  have dvg : ∀ d : ℤ, d ∣ M₀ → d ∣ M → (∀ i ∈ vars N S x₀, d ∣ ρ i) → ∀ v ∈ C, d ∣ g v := fun d d1 d2 d3 v hv => by
    by_cases h1 : v ∈ X
    · rw [gX v h1, hσ]
      refine dvd_sub (d1.mul_right _) (dvd_sum fun i hi => ?_)
      obtain ⟨k, -, e1⟩ := x1 i hi
      rw [e1]; exact (dvd_add (d3 i hi) (d2.mul_right _)).mul_left _
    · rw [gC v h1]; exact (d1.trans MD).mul_right _
  have dvl : ∀ d : ℤ, d ∣ M₀ → d ∣ M → (∀ i ∈ vars N S x₀, d ∣ ρ i) → ∀ i ∈ I, d ∣ lab i := fun d d1 d2 d3 i hi => by
    have dg := dvg d d1 d2 d3
    rcases mI i hi with ⟨v, hv, hvz, hp, rfl⟩ | ⟨v, hv, hp, hpz, k, hk, rfl⟩
    · rw [hl1 v 0 hp]; exact dvd_sub (dg _ (hXC hp)) (dg v hv)
    · rcases cls _ hi with ⟨j, j1, j2, j3, j4⟩ | ⟨a, a1, a2, a3, a4, a5, -⟩
      · rcases j4 with ⟨j5, -⟩ | ⟨-, -, -, rfl⟩
        · exact absurd j5 hp
        rw [← dvd_abs, j2, dvd_abs, v3 v hv k]
        obtain ⟨⟨o1, -⟩, ⟨o2, -⟩⟩ := ofX v hv
        have ite0 : ∀ (P : Prop) [Decidable P] (a : V), a ∈ C → d ∣ if P then g a else 0 := fun P _ a ha => by
          split_ifs
          · exact dg a ha
          · exact dvd_zero _
        refine dvd_sub (dvd_sub (dvd_sub (dvd_sub ?_ (ite0 _ _ (hXC o1))) (ite0 _ _ (hXC o2))) (ite0 _ _ (hXC xX))) (dg v (YC v hv).1)
        rw [hc]; exact cq_dvd d1 ((d1.trans MD).mul_right _) k
      · have h7 : v = a := congrArg Sigma.fst a5
        rw [h7] at hp; exact absurd a4 hp
  have mW : ∀ y ∈ I.image en, ∃ i ∈ I, en i = y := fun y hy => mem_image.1 hy
  refine ⟨x, g', f, I.image en, (I.filter fun i => i.1 ∈ X ∪ Tg).image en, x1', n4, fun y hy => ?_, fun m hm => ?_, fun v hv => ?_, f2,
    fun v hv hvz hvT hp => (f5 v hv hvz hvT hp).2.2, image_subset_image (filter_subset _ _), card_image_le.trans cE, fun y hy hyE => ?_,
    fun m hm => ?_, fun v hv => ?_, fun d d1 d2 d3 v hv => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mW y hy
    rw [pen i hi]; exact ⟨(n2 i hi).1, sX i hi⟩
  · rw [n3 m (hXC hm), gX m hm, hσ]
  · obtain ⟨h1, h3⟩ := (mC v).1 hv
    rw [n3 v h1, gC v h3]; exact ⟨rfl, (f3 v hv).2⟩
  · obtain ⟨i, hi, rfl⟩ := mW y hy
    rcases cls i hi with ⟨j, -, -, j3, -⟩ | ⟨a, a1, a2, a3, a4, rfl, a5⟩
    · exact absurd (mem_image_of_mem en (mem_filter.2 ⟨hi, j3⟩)) hyE
    · have h1 := pen _ hi
      rw [hs1 a 0 a4] at h1
      refine ⟨a, a1, a2, a3, h1.symm, ?_⟩
      rw [h1, n3 _ (hXC a4), n3 a ((mC a).1 a1).1, (n2 _ hi).2, a5, gC a ((mC a).1 a1).2]
  · refine le_trans ?_ (cS m)
    rw [filter_image]
    refine card_image_le.trans (card_le_card fun i hi => ?_)
    obtain ⟨h1, h3⟩ := mem_filter.1 hi
    rw [pen i h1] at h3; exact mem_filter.2 ⟨h1, h3⟩
  · rw [mul_add]
    rcases mem_union.1 hv with h1 | h1
    · rw [n3 v h1]; have := Bdg v h1; linarith
    · obtain ⟨i, hi, rfl⟩ := mW v h1
      rw [(n2 i hi).2]; have := Bdl i hi; linarith
  · rcases mem_union.1 hv with h1 | h1
    · rw [n3 v h1]; exact dvg d d1 d2 d3 v h1
    · obtain ⟨i, hi, rfl⟩ := mW v h1
      rw [(n2 i hi).2]; exact dvl d d1 d2 d3 i hi

end LargeTrees.ManyLeaves
