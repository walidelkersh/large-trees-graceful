import LargeTrees.ManyLeaves.SiteVectors

/-!
# Class 2, large sites: assembly

`Mods`: all facts about the constant moduli. **`graceful_of_layout`**: port data, site data, `one_tree` and `Placed.graceful` put together;
what is left are the layout of the sites, the sections and inequalities between numbers.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

/-- The constant moduli `L₁`, `q` and their classes. `A`: speed of the schedule. -/
structure Mods (q L₁ : ℕ) (D2 : Finset (ZMod q)) (τ : ZMod q → ZMod q) (R1 Z1 : Finset (ZMod L₁)) (R Z : Finset (ZMod (L₁ * q))) (A : ℤ) : Prop where
  L0 : 0 < L₁
  q16 : 16 ≤ q
  c8q : Nat.Coprime (8 * L₁) q
  c8Y : Nat.Coprime (8 * L₁) 32767
  cqY : Nat.Coprime q 32767
  c12 : Nat.Coprime 12 q
  qY : (32767 : ℤ) ∣ q - 1
  sum2 : ∀ x : ZMod q, ∃ a ∈ D2, x - a ∈ D2
  z2 : 0 ∈ D2
  h2 : ∀ x, 2 * x ∈ D2 → x ∈ D2
  n2 : ∀ x ∈ D2, -x ∈ D2
  τn : ∀ c, τ (-c) = τ c
  τ1 : ∀ c ∈ D2, ∀ j : ℤ, |j| ≤ 3 → j ≠ 0 → c + j * τ c ∉ D2
  τ2 : ∀ c ∈ D2, ∀ c' ∈ D2, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → c + j * τ c = c' + j' * τ c' → c = c' ∧ j = j'
  zR : 0 ∉ R1
  zZ : 0 ∉ Z1
  nR : ∀ x ∈ R1, -x ∈ R1
  nZ : ∀ x ∈ Z1, -x ∈ Z1
  dRZ : Disjoint R1 Z1
  Rm : ∀ x ∈ R, ZMod.castHom (Dvd.intro _ rfl) (ZMod L₁) x ∈ R1 ∧ ZMod.castHom (Dvd.intro_left _ rfl) (ZMod q) x ∈ D2
  Zm : ∀ x, x ∈ Z ↔ ZMod.castHom (Dvd.intro _ rfl) (ZMod L₁) x ∈ Z1 ∧ ZMod.castHom (Dvd.intro_left _ rfl) (ZMod q) x ≠ 0
  R5 : ∀ V S : ZMod (L₁ * q), ∃ Y : ZMod (L₁ * q),
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R
  RZ : Disjoint R Z
  Z2 : ∀ z ∈ Z, 2 * z ∈ Z
  Zn : ∀ z ∈ Z, -z ∈ Z
  A1 : 1 ≤ A
  m1 : 28 * (insert 0 R1).card * A ≤ L₁ * q
  m2 : 8 * (insert 0 R1).card * A ≤ L₁
  m3 : 8 * A ≤ q

set_option maxHeartbeats 4000000 in
theorem graceful_of_layout {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v) {u : Fin n} (huv : u ≠ v)
    {C X₀ X : Finset (Fin n)} (hu : u ∈ C) (hv : v ∈ C) (hcl : ∀ x, T₀.p x ∈ C) (hwX : T₀.p u ∈ X₀) (hzX : T₀.p (T₀.p u) ∈ X₀)
    (hcase : T₀.p u = v ∨ T₀.p (T₀.p u) ≠ v ∨ (∃ x ∈ C, x ∈ X₀ ∧ x ≠ u ∧ T₀.p x = T₀.p u) ∨
      ((∀ x ∈ C, T₀.p x = T₀.p u → x = u) ∧
        ∃ x y₀, y₀ ∈ C ∧ x ∈ X₀ ∧ y₀ ∈ X₀ ∧ x ≠ v ∧ y₀ ≠ v ∧ T₀.p x = u ∧ T₀.p y₀ = x))
    (hX : ∀ m ∈ X, m ∈ C ∧ m ∉ X₀ ∧ m ≠ v ∧ m ≠ u) (hd0 : ∀ x ∈ C, x ∉ X → x ≠ u → x ≠ v → demand T₀.p C x = 0)
    -- the moduli
    {q L₁ : ℕ} {D2 : Finset (ZMod q)} {τ : ZMod q → ZMod q} {R1 Z1 : Finset (ZMod L₁)} {R Z : Finset (ZMod (L₁ * q))} {A : ℤ}
    (Md : Mods q L₁ D2 τ R1 Z1 R Z A)
    -- the layout of the sites
    {rc : ℕ} {N Sp K Lw : Finset (Fin n)} {o₁ o₂ : Fin n → Fin n} {aT : Fin n} {K₀ : ℕ} {ref : ZMod q → ℕ → Fin 7 → Fin n} {nor : ℕ → Fin n}
    {sur : ℕ → Fin 3 → Fin n} {kd : Fin n → ℕ × (Fin 3 ⊕ ZMod q × Fin 7)} {conv : ℕ → Fin n} {μ : ℕ → ℕ} {B d : ℕ}
    (hNSK : N ∪ Sp ∪ K = X) (Ly : ∀ Tg : Finset (Fin n), (∀ m ∈ Tg, ∀ m' ∈ Tg, m = m') → Disjoint X Tg →
        Layout N Sp K Tg T₀.p o₁ o₂ (conv 0) aT K₀ D2 ref nor sur kd)
    (cv1 : ∀ i < rc + 2, conv i ∈ K) (cv2 : ∀ i < rc + 2, ∀ j < rc + 2, conv i = conv j → i = j) (cv3 : ∀ m ∈ K, ∃ i < rc + 2, conv i = m)
    (hK₀ : 0 < K₀) (hμX : ∀ k < K₀, ∃ m ∈ X, μ k = demand T₀.p C m) (hμn : ∀ k < K₀, μ k ≤ demand T₀.p C (nor k))
    (hμs : ∀ m ∈ Sp, (kd m).1 < K₀ ∧ μ (kd m).1 ≤ demand T₀.p C m)
    (hsumX : ∑ m ∈ X, demand T₀.p C m ≤ 3 * ((2 * (rc + 2) + d) * B + d * ∑ k ∈ range K₀, μ k)) (hLwX : Lw ⊆ X)
    (hLw : ∀ m ∈ X, m ∉ Lw → m ∈ N ∨ (m ∈ Sp ∧ (kd m).2 ≠ .inl 0 ∧ ∀ c, (kd m).2 ≠ .inr (c, 0)))
    (hLwD : 3 * ∑ m ∈ Lw, demand T₀.p C m ≤ 3 * ((rc + 2) * B) + ∑ m ∈ X, demand T₀.p C m)
    -- the sections
    {M w r : ℕ} (hLM : L₁ * q ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w)
    {a : ℕ → ℕ} (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod (L₁ * q)) ∈ Z) (hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    {Zn : ℤ → Prop} (hOcc : ∀ i < r, ∀ y : ℤ, Occ w M (a i) y → Zn y)
    (y : ℕ → ℕ → Fin n) (hy : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ u ∧ y i k ∉ X₀ ∧ y i k ≠ v ∧ y i k ∉ X)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20, y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → T₀.p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x, x ≠ v → T₀.p x = y i k → x = y i (k + 1))
    {P : ℕ} {E : ℤ} (hE : 0 ≤ E) {Ed : Finset ℤ} (hEd9 : Ed.card ≤ 9)
    (hEd : ∀ x x', 4 ∣ x' - x → (∀ e ∈ Ed, x ≤ e ↔ x' ≤ e) → (Zn (P - x') ↔ Zn (P - x)))
    (hZl : ∀ y : ℤ, 0 < y → 2 * y < P → Zn y) (hZE : ∀ y : ℤ, y < P - E → Zn y)
    (hZc : ∀ Z' : Finset ℕ, (∀ y ∈ Z', 0 < y ∧ y < P ∧ (y : ZMod L₁) ∈ Z1 ∧ (y : ZMod q) ≠ 0 ∧ Zn y) → Z'.card ≤ r * (2 * w + 2))
    -- scales and digits
    {Q : ℤ} (hQ : 0 < Q) (hQr : (rc : ℤ) + 2 < Q) {M₀ : ℤ} (hM₀ : M₀ = 8 * L₁ * 32767) (hMQ : ((M₀ * Q : ℤ) : ZMod q) = 1)
    {h : ℕ → ℕ} {ch Km Hm nY Kx : ℕ} (hh0 : h 0 = 1) (hpos : ∀ i, 0 < h i) (hchh : ∀ i, h (i + 1) ≤ ch * h i) (hhQ : ∀ i, Q ∣ (h i : ℤ) - (i + 1))
    (hHm : ∀ i ≤ rc, h i ≤ Hm) (hKm : 2 * (ch * (rc + 1)) + 4 ≤ Km) (hnY : X.card + 1 ≤ nY) (hKx : 2 * (nY * (Km + 2) + 2) ^ 2 ≤ Kx)
    -- sizes
    {s₀ Tb Wb S₀ s Wd t V : ℕ} (hs₀ : C.card ≤ s₀ + r * (2 * w + 18)) (hTb8 : 8 ≤ Tb) (hTb : 4 * (s₀ + Wb * (2 * X.card + 1)) ≤ Tb)
    (hbig : 14000 * (q * (q * Tb)) * Q < (ch * h rc : ℤ)) (hV : (V : ℤ) = 8 * L₁ * q * 32767 * (2 * Kx + 2)) (hS₀ : (S₀ : ℤ) = M₀ * Hm + (q + 2) * V)
    (hSb : 2 * S₀ + M₀ * Q * (4 * q) ≤ M₀ * Q * (q * Tb)) (hSW : 2 * S₀ < M₀ * Q * (12 * (q * Wb)))
    (ht : (t : ℤ) = M₀ * Q * (4 * q)) (h4t : 4 * t < P) (htW : 4 * t ≤ Wd) (hs : 2 * s₀ + nY * (nY * (Km + 1)) ≤ s)
    (hG : 4 * (M₀ * Q * (14000 * (q * (q * Tb)) + 4 * q) + 4 * S₀) ≤ Wd) (hPL : 4 * (L₁ * q) ∣ P)
    (hW : L₁ * q * (1000 * (s + 6 * r + 1)) ≤ Wd) (hWP : 8 * Wd < P) (hU : (w + 9) * M + L₁ * q * (400 * (r + 1)) + 2 * Wd ≤ P)
    (hc : 2 * Wd + L₁ * q * (400 * (r + 1)) ≤ (w + 1) * M)
    -- leaves
    {Dmin : ℕ} (hD8 : ∀ m ∈ X, 8 * ((C.filter fun c => T₀.p c = m).card + nY * (Km + 1)) ≤ demand T₀.p C m ∧ Dmin ≤ demand T₀.p C m)
    (hDm : 4 * (28 * (q + 1) * L₁) + 16 ≤ Dmin)
    (hcost : 24 * d * (2 * A * E + P) + A * (3 * ((2 * (rc + 2) + d) * B)) < A * ∑ m ∈ X, demand T₀.p C m)
    {g₀ Er dm : ℕ} (hg₀ : g₀ = 4 * (q + 2) * V) (htg : t ≤ g₀) (hLB : L₁ ≤ S₀) (hBP : 2 * S₀ < P) (hPn : P + t < n)
    (hEr : Er = (4 * g₀ + 1) * (nY + 11) + (2 * g₀ + 1) * (3 * (nY + nY * (Km + 1)))) (hdm : dm = 3 * (nY + nY * (Km + 1)) + Er)
    (hdv : 2 * dm + 1 ≤ demand T₀.p C v) (hdu : n + 2 * Er + 2 + 540 * (S₀ + (2 * dm + 1) + L₁) ≤ P + demand T₀.p C u)
    (hbal : 10 * ((rc + 2) * B) + 10 * (2 * dm + 1) ≤ ∑ m ∈ X, demand T₀.p C m) : Graceful G := by
  classical
  obtain ⟨S, T, tag, xl, PD⟩ := exists_port_data T₀ u huv C X₀ hv hcl hwX hzX hcase P
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) Md.q16
  have L0 : (0 : ℤ) < L₁ := by exact_mod_cast Md.L0
  have M₀0 : 0 < M₀ := by rw [hM₀]; positivity
  have hTg : Disjoint X (if tag = v then ∅ else {tag}) := by
    split_ifs with h1
    · exact disjoint_empty_right _
    · exact disjoint_singleton_right.2 fun h2 => (hX _ h2).2.1 (PD.tagX h1)
  have Ly₀ := Ly _ (fun m hm m' hm' => by split_ifs at hm hm' <;> simp at hm hm'; rw [hm, hm']) hTg
  -- the digits at the converters
  obtain ⟨η, η1, η2⟩ : ∃ η : Fin n → ℕ, (∀ i ≤ rc, η (conv (i + 1)) = h i) ∧ ∀ m, (∀ i ≤ rc, conv (i + 1) ≠ m) → η m = 0 := by
    refine ⟨fun m => if hm : ∃ i ≤ rc, conv (i + 1) = m then h hm.choose else 0, fun i hi => ?_, fun m hm => ?_⟩
    · have hm : ∃ j ≤ rc, conv (j + 1) = conv (i + 1) := ⟨i, hi, rfl⟩
      simp only
      rw [dif_pos hm]
      have h1 := cv2 _ (by have := hm.choose_spec.1; omega) (i + 1) (by omega) hm.choose_spec.2
      rw [Nat.succ_injective h1]
    · simp only; rw [dif_neg fun ⟨i, hi, e⟩ => hm i hi e]
  have ηm : ∀ m, η m ≤ Hm := fun m => by
    by_cases hm : ∃ i ≤ rc, conv (i + 1) = m
    · obtain ⟨i, hi, rfl⟩ := hm; rw [η1 i hi]; exact hHm i hi
    · rw [η2 m fun i hi e => hm ⟨i, hi, e⟩]; exact Nat.zero_le _
  have ηK : ∀ m, m ∉ K → η m = 0 := fun m hm => η2 m fun i hi e => hm (e ▸ cv1 _ (by omega))
  have ηx : η (conv 0) = 0 := η2 _ fun i hi e => by have := cv2 _ (by omega) 0 (by omega) e; omega
  have ηv : ∀ i < rc + 2, Q ∣ (η (conv i) : ℤ) - i := fun i hi => by
    rcases i with - | i
    · rw [ηx]; simp
    · rw [η1 i (by omega)]; have := hhQ i; push_cast; exact this
  have ηi : ∀ x ∈ K, ∀ y ∈ K, Q ∣ (η x : ℤ) - η y → x = y := fun x hx y hy hd => by
    obtain ⟨i, hi, rfl⟩ := cv3 x hx
    obtain ⟨j, hj, rfl⟩ := cv3 y hy
    have h1 : Q ∣ (i : ℤ) - j := by
      have := dvd_add (dvd_sub hd (ηv i hi)) (ηv j hj); convert this using 1; ring
    have h2 : (i : ℤ) - j = 0 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
    rw [show i = j by omega]
  -- the site data
  obtain ⟨vec, wt, ρ, ow, Yr, St, Ba, ow1, ow2, ρ4, y1, y2, r1, r2, r3⟩ := exists_site_data Ly₀ τ Md.L0 Md.q16 Md.c8q Md.c8Y Md.cqY Md.qY Md.sum2
    M₀0 (by rw [hM₀]; exact dvd_mul_right _ _) η ηK ηm Kx (Mv := 8 * L₁ * q * 32767) rfl hV hS₀
  subst hNSK
  have Mv0 : (0 : ℤ) < 8 * L₁ * q * 32767 := by positivity
  have M4 : (4 * L₁ : ℤ) ∣ 8 * L₁ * q * 32767 := ⟨2 * q * 32767, by ring⟩
  have t4q : ((4 * q : ℤ) : ZMod q) ∈ D2 := by push_cast; rw [ZMod.natCast_self, mul_zero]; exact Md.z2
  have q3 : ¬ (3 : ℤ) ∣ 4 * q := fun h3 => by
    have h4 : 3 ∣ q := by omega
    have := Nat.dvd_gcd (show 3 ∣ 12 by norm_num) h4
    rw [Md.c12] at this; omega
  have e1D : ∀ m ∈ N ∪ Sp ∪ K, (C.filter fun c => T₀.p c = m).card + nY * (Km + 1) ≤ demand T₀.p C m := fun m hm => by have := (hD8 m hm).1; omega
  obtain ⟨x, g, Wl, φ, Δ, lab, lg, H, Xc, pl, x1, x2, x3, x4⟩ := one_tree T₀ huv hu hv hcl PD hX St Md.L0 q0 Md.c12 Md.z2 Md.h2 Md.n2 hLM hM hw hw5
    Md.Rm (fun x hx => (Md.Zm x).1 hx) Md.zR Md.zZ Md.R5 Md.RZ Md.Z2 Md.Zn ha hainj hcls hOcc y hy hyinj hch hbare hs₀ Yr y1 (b := q * Tb) (t' := 4 * q)
    (dvd_mul_right _ _) q3 (by positivity) (by have : (8 : ℤ) ≤ Tb := by exact_mod_cast hTb8
                                               have := mul_le_mul_of_nonneg_left this (Int.natCast_nonneg q); linarith) t4q le_rfl hTb
    M₀0 hQ Mv0 (by rw [hM₀]; exact dvd_mul_left _ _) (dvd_mul_left _ _) hMQ ⟨8 * L₁ * 32767, by ring⟩ (by rw [hM₀]; exact ⟨2 * 32767, by ring⟩) M4
    hh0 hpos hchh hbig hKm conv (fun i hi => cv1 i (by omega)) rfl η ηK ηx η1 ηi ρ (fun i _ => ρ4 i) hnY hKx
    (fun x hx m hm => ⟨(r3 x hx m hm).1, (r3 x hx m hm).2.1⟩) hSb hSW (fun m _ => y2 m) r1 r2 e1D ht h4t htW hs hG hPL hW hWP hU hc
  -- the schedule
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, ∀ k, κ k = if k < K₀ then μ k / 4 else 28 * (q + 1) * L₁ := ⟨_, fun _ => rfl⟩
  have μD : ∀ k < K₀, Dmin ≤ μ k := fun k hk => by obtain ⟨m, hm, e⟩ := hμX k hk; rw [e]; exact (hD8 m hm).2
  have sκ : ∑ k ∈ range K₀, μ k ≤ 8 * ∑ k ∈ range K₀, κ k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have := μD k (mem_range.1 hk)
    rw [hκ, if_pos (mem_range.1 hk)]; omega
  have K₀Y : K₀ ≤ nY := by
    have h1 : (range K₀).card ≤ (N ∪ Sp ∪ K).card := card_le_card_of_injOn nor
      (fun k hk => mem_union_left _ (mem_union_left _ (Ly₀.nr k (mem_range.1 hk)))) fun k hk k' hk' e => Ly₀.ni k (mem_range.1 hk) k' (mem_range.1 hk') e
    rw [card_range] at h1; omega
  have cost' : cost A E P < A * ∑ i ∈ range K₀, (κ i : ℤ) := by
    have h1 : cost A E P ≤ 2 * A * E + P := by
      have := Md.A1
      have h2 : 0 ≤ A * E := mul_nonneg (by linarith) hE
      unfold cost; split_ifs with h3
      · have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℤ) ≤ 2 * A)
        linarith [Int.natCast_nonneg P]
      · linarith
    have h2 : (∑ m ∈ N ∪ Sp ∪ K, demand T₀.p C m : ℤ) ≤ 3 * ((2 * (rc + 2) + d) * B) + 24 * d * ∑ i ∈ range K₀, (κ i : ℤ) := by
      have h3 := Nat.mul_le_mul_left (3 * d) sκ
      have h4 : ∑ m ∈ N ∪ Sp ∪ K, demand T₀.p C m ≤ 3 * ((2 * (rc + 2) + d) * B) + 24 * d * ∑ i ∈ range K₀, κ i := by
        calc _ ≤ _ := hsumX
          _ = 3 * ((2 * (rc + 2) + d) * B) + 3 * d * ∑ k ∈ range K₀, μ k := by ring
          _ ≤ 3 * ((2 * (rc + 2) + d) * B) + 3 * d * (8 * ∑ k ∈ range K₀, κ k) := Nat.add_le_add_left h3 _
          _ = _ := by ring
      exact_mod_cast h4
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [Md.A1] : (0:ℤ) ≤ A)
    push_cast at hcost
    have h5 : (24 * d : ℤ) * (2 * A * E + P) < 24 * d * (A * ∑ i ∈ range K₀, (κ i : ℤ)) := by
      have : (24 * d : ℤ) * (A * ∑ i ∈ range K₀, (κ i : ℤ)) = A * (24 * d * ∑ i ∈ range K₀, (κ i : ℤ)) := by ring
      rw [mul_add] at h3; linarith
    exact lt_of_le_of_lt h1 (lt_of_mul_lt_mul_left h5 (by positivity))
  have hκd : ∀ m ∈ N ∪ Sp, 2 * κ (ow m).1 + 2 + (C.filter fun c => T₀.p c = m).card + nY * (Km + 1) ≤ demand T₀.p C m := fun m hm => by
    obtain ⟨h1, h2⟩ := hD8 m (mem_union_left _ hm)
    have key : κ (ow m).1 ≤ demand T₀.p C m / 4 := by
      rcases mem_union.1 hm with h3 | h3
      · by_cases h4 : ∃ k < K₀, nor k = m
        · obtain ⟨k, hk, rfl⟩ := h4
          rw [(Ba.norN k hk).2, hκ, if_pos hk]; exact Nat.div_le_div_right (hμn k hk)
        · rw [ow1 m h3 fun k hk e => h4 ⟨k, hk, e⟩, hκ, if_neg (lt_irrefl _)]; omega
      · obtain ⟨h4, h5⟩ := hμs m h3
        rw [ow2 m h3, hκ, if_pos h4]; exact Nat.div_le_div_right h5
    omega
  have Xc' : Xc.card ≤ 3 * (nY + nY * (Km + 1)) := x3
  have Er' : (4 * g₀ + 1) * (K₀ + Ed.card + 2) + (2 * g₀ + 1) * (3 * (nY + nY * (Km + 1))) ≤ Er := by
    rw [hEr]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  have sch : 8 * ∑ m ∈ N ∪ Sp ∪ K, ((C.filter fun c => T₀.p c = m).card + nY * (Km + 1)) ≤ ∑ m ∈ N ∪ Sp ∪ K, demand T₀.p C m := by
    rw [mul_sum]; exact sum_le_sum fun m hm => (hD8 m hm).1
  have sLw := sum_sdiff (f := demand T₀.p C) hLwX
  exact pl.graceful T₀ huv hu hv (fun m hm => ⟨(hX m hm).1, (hX m hm).2.2⟩) hd0 Md.L0 (le_trans (by norm_num) Md.q16)
    ((Nat.Coprime.coprime_dvd_left (Dvd.intro_left 8 rfl) Md.c8q)) ((Dvd.intro q (by ring)).trans hPL) ((Dvd.intro_left (4 * L₁) (by ring)).trans hPL)
    Md.dRZ Md.zZ Md.nR Md.nZ Md.n2 Md.τn Md.τ1 Md.τ2 Mv0 ⟨8 * L₁ * 32767, by ring⟩ M4 (fun i _ => ρ4 i) x1
    (fun m hm => by rw [x2 m (mem_union_left _ hm), ηK m fun h => (mem_union.1 hm).elim (fun h' => disjoint_left.1 Ly₀.dNK h' h)
      fun h' => disjoint_left.1 Ly₀.dSK h' h]; simp)
    Ba hK₀ Md.A1 hE (g₀ := g₀) (by rw [hg₀]; push_cast; exact le_rfl) htg Md.m1 Md.m2 Md.m3
    (fun k => by rw [hκ]; split_ifs with h1
                 · have := μD k h1; omega
                 · exact le_rfl) cost' hκd (fun m hm => by have := hD8 m hm; omega) hEd hZl hZE (e₀ := 0) x4 (fun Z' hZ' => by rw [add_zero]; exact hZc Z' hZ')
    hLB hBP hPn Xc' rfl rfl (by omega) (by omega) Lw (fun m hm h1 => by rw [x2 m hm]; exact (r3 x x1 m hm).2.2 (hLw m hm h1)) (by omega)

end LargeTrees.ManyLeaves
