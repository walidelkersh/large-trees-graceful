import LargeTrees.BoundedSkeleton.AlphaLabellings

/-!
# Ordered packing (`density/degree.tex`, lines 6-20; Younso, Hexagon 2612.01789v4)

`ordered_packing`. Let `L ≥ 1`, `L ∣ P`, `B ≥ L`, `J ≥ 1`, `K = J + 1`. Let `Fs ⊆ [0, L)` be a residue set
closed under `r ↦ (L - r) % L`, and `O` a set of occupied labels with at most `S` of them in `Fs`-classes.
Sites are positive multiples of `L`: low sites `p ≤ B`, high sites `h` with `P ≤ h + B`, `h ≤ P + B`.
Demands `c` are even, and `∑_low c/2 ≤ J ∑_high c/2`. If `|Fs| (P / L) ≥ D' + 20 K³ (B + S + L)`,
`D' = ∑ c`, then the slots `⟨s, i⟩`, `i < c s`, get distinct labels in `(0, P)` with residues in `Fs`,
outside `O`, and the labels equal the lengths `|label - site|` as multisets.

Proof (the paper's gadget; the packing is arranged differently):
* Gadget. A group is one high pair at `h` and low pairs at `p₁, …, p_j`. With `x_i = x + p₁ + … + p_i`,
  put `x_i, h - x_{i-1}` at `p_i` and `x_0, h - x_j` at `h`; lengths are `x_{i-1}, h - x_i` and `h - x_0, x_j`.
  Low labels lie below `P / 2`, high labels above. In reflected form the high labels are
  `P + B₀ - (x_i + δ)`, `δ = P + B₀ - h ∈ [0, 2 B₀]`, `B₀ = L ⌊B / L⌋`.
* Grouping (ours). Low pairs sorted by site are cut into rows of exactly `J`; high pairs are sorted by `δ`.
  Groups `g < NL / J` get a full row, group `NL / J` the remainder, later groups no low pair (`jj`).
* Strips (`strip`, ours). A strip takes the next `F p / L` rows (`F = |Fs|`, `p` the first entry), sets
  `E = J (q - p) + (δ₊ - δ₋)`, and places only its first `F (p - E) / L` rows at the consecutive eligible
  points of `[T, T + p - E)`. Then no two slots meet (`strip_core`); the other rows are deferred, and `T`
  advances by `p + J q`. Waste and deferrals are paid by the potential `J v (J k) + δ k`, which telescopes
  to `(J + 2) B₀`. The paper fills `[T, T + p)` instead and deletes the groups meeting layer overlaps.
  Groups without low pairs use the same lemma with `J = 0`.
* Cleanup (`cleanup`). Deferred groups, the remainder group and groups meeting `O` (at most `2 S`) are
  placed greedily in a final interval.
* `pack` counts space: `2 (U + B₀) ≤ P`. `realize` encodes pairs as `site * M + t`, enumerates them in
  increasing order, and proves labels = lengths through `map_eq_of_pred`.

Deviations from the paper: constant `20 K³` instead of `10000 K⁵`; the hypothesis "there is a high pair"
is not needed (with no high pair the average bound forces no demand). No gap or counterexample found.
-/

open Finset

namespace LargeTrees.ManyLeaves.Packing

/-- Offset of layer `i` of group `g`: the sum of its first `i` low entries `v (J g), v (J g + 1), …`. -/
def sig (J : ℕ) (v : ℕ → ℕ) (g i : ℕ) : ℕ := ∑ t ∈ range i, v (J * g + t)

/-- The `m`-th eligible point from `T`: cell `m / F`, residue `r (m % F)`. -/
def elig (L F : ℕ) (r : ℕ → ℕ) (T m : ℕ) : ℕ := T + L * (m / F) + r (m % F)

/-- Potential used for telescoping: `J` times the first low entry of group `k`, plus its shift. -/
def pot (J : ℕ) (v δ : ℕ → ℕ) (k : ℕ) : ℕ := J * v (J * k) + δ k

theorem sig_zero (J : ℕ) (v : ℕ → ℕ) (g : ℕ) : sig J v g 0 = 0 := by simp [sig]

theorem sig_succ (J : ℕ) (v : ℕ → ℕ) (g i : ℕ) : sig J v g (i + 1) = sig J v g i + v (J * g + i) := by
  simp [sig, Finset.sum_range_succ]

theorem sig_dvd {L J : ℕ} {v : ℕ → ℕ} (hvd : ∀ k, L ∣ v k) (g i : ℕ) : L ∣ sig J v g i :=
  Finset.dvd_sum fun _t _ => hvd _

theorem sig_mono {J : ℕ} {v : ℕ → ℕ} (hv : Monotone v) {g g' : ℕ} (h : g ≤ g') (i : ℕ) :
    sig J v g i ≤ sig J v g' i :=
  Finset.sum_le_sum fun _t _ => hv (by have := Nat.mul_le_mul_left J h; omega)

theorem sig_lo {J : ℕ} {v : ℕ → ℕ} {g i p : ℕ} (h : ∀ t < i, p ≤ v (J * g + t)) : i * p ≤ sig J v g i := by
  have := Finset.card_nsmul_le_sum (range i) (fun t => v (J * g + t)) p
    (fun t ht => h t (Finset.mem_range.1 ht))
  simpa [sig] using this

theorem sig_hi {J : ℕ} {v : ℕ → ℕ} {g i q : ℕ} (h : ∀ t < i, v (J * g + t) ≤ q) : sig J v g i ≤ i * q := by
  have := Finset.sum_le_card_nsmul (range i) (fun t => v (J * g + t)) q
    (fun t ht => h t (Finset.mem_range.1 ht))
  simpa [sig] using this

theorem sig_le {J B : ℕ} {v : ℕ → ℕ} (hvB : ∀ k, v k ≤ B) (g i : ℕ) : sig J v g i ≤ i * B :=
  sig_hi fun _ _ => hvB _

theorem sig_strict {J L : ℕ} {v : ℕ → ℕ} (hvL : ∀ k, L ≤ v k) (hL : 0 < L) (g : ℕ) {i i' : ℕ} (h : i < i') :
    sig J v g i < sig J v g i' := by
  induction i' with
  | zero => omega
  | succ n ih =>
    rw [sig_succ]
    have := hvL (J * g + n)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · have := ih h; omega
    · subst h; omega

theorem mod_aux {L T u ρ s : ℕ} (hT : L ∣ T) (hs : L ∣ s) (hρ : ρ < L) : (T + L * u + ρ + s) % L = ρ := by
  obtain ⟨a, rfl⟩ := hT
  obtain ⟨b, rfl⟩ := hs
  have : L * a + L * u + ρ + L * b = ρ + L * (a + u + b) := by ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]

theorem cell_lt {L F n w : ℕ} (hF : 0 < F) (hn : n < F * w) : L * (n / F) + L ≤ L * w := by
  have h1 : n / F < w := (Nat.div_lt_iff_lt_mul hF).2 (by rw [mul_comm]; exact hn)
  have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt h1)
  rw [Nat.mul_succ] at this
  exact this

theorem elig_lt {L F : ℕ} {r : ℕ → ℕ} {T m w : ℕ} (hF : 0 < F) (hr : r (m % F) < L) (hm : m < F * w) :
    elig L F r T m < T + L * w := by
  have := cell_lt (L := L) hF hm
  unfold elig; omega

theorem elig_mod {L F : ℕ} {r : ℕ → ℕ} {T m s : ℕ} (hT : L ∣ T) (hs : L ∣ s) (hr : r (m % F) < L) :
    (elig L F r T m + s) % L = r (m % F) := mod_aux hT hs hr

theorem div_lt_of_mod_eq {F m m' : ℕ} (h : m % F = m' % F) (hm : m < m') : m / F < m' / F := by
  by_contra hc
  have h1 := Nat.div_add_mod m F
  have h2 := Nat.div_add_mod m' F
  have h3 := Nat.mul_le_mul_left F (show m' / F ≤ m / F by omega)
  omega

theorem elig_inj {L F : ℕ} {r : ℕ → ℕ} {T : ℕ} (hF : 0 < F) (hr : ∀ i < F, r i < L)
    (hrinj : ∀ i < F, ∀ i' < F, r i = r i' → i = i') (hT : L ∣ T) {m m' : ℕ}
    (h : elig L F r T m = elig L F r T m') : m = m' := by
  have hm := hr _ (Nat.mod_lt m hF)
  have hm' := hr _ (Nat.mod_lt m' hF)
  have e1 := elig_mod (T := T) (m := m) hT (dvd_zero L) hm
  have e2 := elig_mod (T := T) (m := m') hT (dvd_zero L) hm'
  rw [h] at e1
  have hmod := hrinj _ (Nat.mod_lt m hF) _ (Nat.mod_lt m' hF) (e1.symm.trans e2)
  rcases lt_trichotomy m m' with hlt | heq | hlt
  · have := div_lt_of_mod_eq hmod hlt
    have := Nat.mul_lt_mul_of_pos_left this (show 0 < L by omega)
    unfold elig at h; rw [hmod] at h; omega
  · exact heq
  · have := div_lt_of_mod_eq hmod.symm hlt
    have := Nat.mul_lt_mul_of_pos_left this (show 0 < L by omega)
    unfold elig at h; rw [hmod] at h; omega

/-- Core of the strip: two slots of a strip never meet. Group `k + m` sits at the `m`-th eligible point.
The shift `e` is `0` (low side) or `δ` (high side, reflected). -/
theorem strip_core {L F J : ℕ} {r v e : ℕ → ℕ} {T k k' p q E W : ℕ}
    (hL : 0 < L) (hF : 0 < F) (hr : ∀ i < F, r i < L) (hrinj : ∀ i < F, ∀ i' < F, r i = r i' → i = i')
    (hv : Monotone v) (he : Monotone e) (hvd : ∀ k, L ∣ v k) (hed : ∀ k, L ∣ e k) (hT : L ∣ T)
    (hpq : ∀ g, k ≤ g → g < k' → ∀ t < J, p ≤ v (J * g + t) ∧ v (J * g + t) ≤ q)
    (hE : J * (q - p) + (e (k' - 1) - e k) ≤ E) (hW : W + E ≤ p) (hpq' : p ≤ q) (hWL : L ∣ W)
    {m m' i i' : ℕ} (hm : m < F * (W / L)) (hm' : m' < F * (W / L))
    (hmk : k + m < k') (hmk' : k + m' < k') (hi : i ≤ J) (hi' : i' ≤ J)
    (h : elig L F r T m + sig J v (k + m) i + e (k + m) = elig L F r T m' + sig J v (k + m') i' + e (k + m')) :
    m = m' ∧ i = i' := by
  have hmF := Nat.mod_lt m hF
  have hmF' := Nat.mod_lt m' hF
  have hd : L ∣ sig J v (k + m) i + e (k + m) := dvd_add (sig_dvd hvd _ _) (hed _)
  have hd' : L ∣ sig J v (k + m') i' + e (k + m') := dvd_add (sig_dvd hvd _ _) (hed _)
  have r1 := elig_mod (T := T) (m := m) hT hd (hr _ hmF)
  have r2 := elig_mod (T := T) (m := m') hT hd' (hr _ hmF')
  rw [← add_assoc, h, add_assoc] at r1
  have hres : m % F = m' % F := hrinj _ hmF _ hmF' (r1.symm.trans r2)
  unfold elig at h
  rw [hres] at h
  have hc : L * (m / F) + sig J v (k + m) i + e (k + m) = L * (m' / F) + sig J v (k + m') i' + e (k + m') := by
    omega
  have hWe : L * (W / L) = W := Nat.mul_div_cancel' hWL
  have cm := cell_lt (L := L) hF hm
  have cm' := cell_lt (L := L) hF hm'
  rw [hWe] at cm cm'
  have sep : ∀ n₁ n₂ i₁ i₂, k + n₁ < k' → k + n₂ < k' → i₁ < i₂ → i₂ ≤ J → L * (n₁ / F) + L ≤ W →
      L * (n₁ / F) + sig J v (k + n₁) i₁ + e (k + n₁) < L * (n₂ / F) + sig J v (k + n₂) i₂ + e (k + n₂) := by
    intro n₁ n₂ i₁ i₂ h1 h2 h5 h6 h7
    have a1 : sig J v (k + n₁) i₁ ≤ i₁ * q :=
      sig_hi fun t ht => (hpq (k + n₁) (by omega) h1 t (by omega)).2
    have a2 : i₂ * p ≤ sig J v (k + n₂) i₂ :=
      sig_lo fun t ht => (hpq (k + n₂) (by omega) h2 t (by omega)).1
    have a3 : e (k + n₁) ≤ e (k' - 1) := he (by omega)
    have a4 : e k ≤ e (k + n₂) := he (by omega)
    have a5 : e k ≤ e (k' - 1) := he (by omega)
    have b1 : i₁ * (q - p) ≤ J * (q - p) := Nat.mul_le_mul_right _ (by omega)
    have b2 : i₁ * (q - p) = i₁ * q - i₁ * p := Nat.mul_sub i₁ q p
    have b3 : i₁ * p ≤ i₁ * q := Nat.mul_le_mul_left _ hpq'
    have b4 : (i₁ + 1) * p ≤ i₂ * p := Nat.mul_le_mul_right _ h5
    have b5 : (i₁ + 1) * p = i₁ * p + p := by ring
    omega
  rcases lt_trichotomy i i' with hii | rfl | hii
  · exact absurd hc (ne_of_lt (sep m m' i i' hmk hmk' hii hi' cm))
  · rcases lt_trichotomy m m' with hmm | hmm | hmm
    · exfalso
      have hq := div_lt_of_mod_eq hres hmm
      have := Nat.mul_lt_mul_of_pos_left hq hL
      have := sig_mono (J := J) hv (show k + m ≤ k + m' by omega) i
      have := he (show k + m ≤ k + m' by omega)
      omega
    · exact ⟨hmm, rfl⟩
    · exfalso
      have hq := div_lt_of_mod_eq hres.symm hmm
      have := Nat.mul_lt_mul_of_pos_left hq hL
      have := sig_mono (J := J) hv (show k + m' ≤ k + m by omega) i
      have := he (show k + m' ≤ k + m by omega)
      omega
  · exact absurd hc.symm (ne_of_lt (sep m' m i' i hmk' hmk hii hi cm'))

theorem waste (J p q E : ℕ) (hpq : p ≤ q) (hE : J * (q - p) ≤ E) :
    p + J * q ≤ (J + 1) * (p - E) + (2 * J + 1) * E := by
  obtain ⟨a, rfl⟩ : ∃ a, q = p + a := ⟨q - p, by omega⟩
  rw [Nat.add_sub_cancel_left] at hE
  have hJa : J * a ≤ J * E := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · exact Nat.mul_le_mul_left _ (le_trans (Nat.le_mul_of_pos_left a h) hE)
  rcases le_or_lt E p with h | h
  · obtain ⟨w, rfl⟩ : ∃ w, p = w + E := ⟨p - E, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  · rw [Nat.sub_eq_zero_of_le h.le]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **Strips.** Groups `k, …, n-1` (group `g` has low entries `v (J g + t)`, `t < J`, and shift `δ g`;
both sorted) are placed strip by strip from `T`, or deferred. Placed slots are distinct on each side.
Waste and deferrals are paid by the telescoping potential `pot`. -/
theorem strip {L F J B : ℕ} {r v δ : ℕ → ℕ} (hL : 0 < L) (hF : 0 < F) (hr : ∀ i < F, r i < L)
    (hrinj : ∀ i < F, ∀ i' < F, r i = r i' → i = i')
    (hv : Monotone v) (hδ : Monotone δ) (hvL : ∀ k, L ≤ v k) (hvB : ∀ k, v k ≤ B)
    (hvd : ∀ k, L ∣ v k) (hδd : ∀ k, L ∣ δ k) (n : ℕ) :
    ∀ d k, n - k = d → k ≤ n → ∀ T, L ∣ T → ∃ (Pl : Finset ℕ) (x : ℕ → ℕ) (T' : ℕ),
      Pl ⊆ Ico k n ∧ L ∣ T' ∧ T ≤ T' ∧
      (∀ g ∈ Pl, (∃ i < F, x g % L = r i) ∧ T ≤ x g ∧
        ∀ i ≤ J, x g + sig J v g i < T' ∧ x g + sig J v g i + δ g < T' + δ n) ∧
      (∀ g ∈ Pl, ∀ g' ∈ Pl, ∀ i ≤ J, ∀ i' ≤ J,
        x g + sig J v g i = x g' + sig J v g' i' → g = g' ∧ i = i') ∧
      (∀ g ∈ Pl, ∀ g' ∈ Pl, ∀ i ≤ J, ∀ i' ≤ J,
        x g + sig J v g i + δ g = x g' + sig J v g' i' + δ g' → g = g' ∧ i = i') ∧
      F * T' ≤ F * T + L * (J + 1) * Pl.card + F * (2 * J + 1) * (pot J v δ n - pot J v δ k)
        + F * (J + 1) * B ∧
      L * (n - k - Pl.card) ≤ F * (pot J v δ n - pot J v δ k) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k hd hkn T hT
  rcases Nat.eq_or_lt_of_le hkn with rfl | hkn'
  · exact ⟨∅, fun _ => 0, T, by simp, hT, le_rfl, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨p, hp⟩ : ∃ p, p = v (J * k) := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = min n (k + F * (p / L)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = v (J * k' - 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = J * (q - p) + (δ (k' - 1) - δ k) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = p - E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = min (k' - k) (F * (W / L)) := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = T + p + J * q := ⟨_, rfl⟩
  have hpL : L ≤ p := hp ▸ hvL _
  have hpB : p ≤ B := hp ▸ hvB _
  have hpd : L ∣ p := hp ▸ hvd _
  have hqB : q ≤ B := hq ▸ hvB _
  have hqd : L ∣ q := hq ▸ hvd _
  have hpL1 : 1 ≤ p / L := (Nat.one_le_div_iff hL).2 hpL
  have hc : F ≤ F * (p / L) := Nat.le_mul_of_pos_right F hpL1
  have hkk' : k < k' := by rw [hk']; omega
  have hk'n : k' ≤ n := by rw [hk']; omega
  have hk'c : k' ≤ k + F * (p / L) := by rw [hk']; omega
  have hrow : ∀ g, k ≤ g → g < k' → ∀ t < J, p ≤ v (J * g + t) ∧ v (J * g + t) ≤ q := by
    intro g h1 h2 t ht
    have e1 : J * k ≤ J * g := Nat.mul_le_mul_left J h1
    have e2 : J * (g + 1) ≤ J * k' := Nat.mul_le_mul_left J h2
    rw [Nat.mul_succ] at e2
    exact ⟨hp ▸ hv (by omega), hq ▸ hv (by omega)⟩
  have hpq : p ≤ q := by
    rw [hp, hq]; apply hv
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · simp [hJ]
    · have := Nat.mul_lt_mul_of_pos_left hkk' hJ; omega
  have hEd : L ∣ E := by
    rw [hE]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.dvd_sub hqd hpd) _) (Nat.dvd_sub (hδd _) (hδd _))
  have hWd : L ∣ W := hW ▸ Nat.dvd_sub hpd hEd
  have hT₁d : L ∣ T₁ := by
    rw [hT₁]; exact dvd_add (dvd_add hT hpd) (dvd_mul_of_dvd_right hqd _)
  have hpot1 : E ≤ pot J v δ k' - pot J v δ k := by
    have a1 : q ≤ v (J * k') := hq ▸ hv (Nat.sub_le _ _)
    have a2 := Nat.mul_le_mul_left J a1
    have a3 := Nat.mul_le_mul_left J hpq
    have a4 : J * (q - p) = J * q - J * p := Nat.mul_sub J q p
    have a5 : δ k ≤ δ (k' - 1) := hδ (by omega)
    have a6 : δ (k' - 1) ≤ δ k' := hδ (by omega)
    unfold pot; rw [← hp]; omega
  have hpot2 : pot J v δ k' ≤ pot J v δ n := by
    unfold pot
    have := Nat.mul_le_mul_left J (hv (Nat.mul_le_mul_left J hk'n))
    have := hδ hk'n
    omega
  have hpot0 : pot J v δ k ≤ pot J v δ k' := by
    have a1 : q ≤ v (J * k') := hq ▸ hv (Nat.sub_le _ _)
    unfold pot
    have := Nat.mul_le_mul_left J (le_trans hpq a1)
    have := hδ hkk'.le
    rw [← hp]; omega
  have hWp : W ≤ p := by omega
  have ha1 : a ≤ k' - k := by omega
  have ha2 : a ≤ F * (W / L) := by omega
  have hslot : ∀ m < a, ∀ i ≤ J, elig L F r T m + sig J v (k + m) i < T₁ ∧
      elig L F r T m + sig J v (k + m) i + δ (k + m) < T₁ + δ k' := by
    intro m hm i hi
    have e1 := elig_lt (T := T) hF (hr _ (Nat.mod_lt m hF)) (show m < F * (W / L) by omega)
    rw [Nat.mul_div_cancel' hWd] at e1
    have e2 : sig J v (k + m) i ≤ i * q :=
      sig_hi fun t ht => (hrow (k + m) (by omega) (by omega) t (by omega)).2
    have e3 := Nat.mul_le_mul_right q hi
    have e4 : δ (k + m) ≤ δ k' := hδ (by omega)
    constructor <;> omega
  have hcore : ∀ (e : ℕ → ℕ), Monotone e → (∀ j, L ∣ e j) → e (k' - 1) - e k ≤ δ (k' - 1) - δ k →
      ∀ m < a, ∀ m' < a, ∀ i ≤ J, ∀ i' ≤ J,
      elig L F r T m + sig J v (k + m) i + e (k + m) = elig L F r T m' + sig J v (k + m') i' + e (k + m') →
      m = m' ∧ i = i' := by
    intro e he hed hek m hm m' hm' i hi i' hi' h
    have hWpos : 0 < W / L := by
      rcases Nat.eq_zero_or_pos (W / L) with h0 | h0
      · rw [h0, mul_zero] at ha2; omega
      · exact h0
    have hWE : W + E ≤ p := by
      have : 0 < W := by
        rcases Nat.eq_zero_or_pos W with h0 | h0
        · rw [h0, Nat.zero_div] at hWpos; omega
        · exact h0
      omega
    exact strip_core hL hF hr hrinj hv he hvd hed hT hrow (E := E) (by omega) hWE hpq hWd
      (by omega) (by omega) (by omega) (by omega) hi hi' h
  have hdef1 : L * (k' - k - a) ≤ F * E := by
    rcases le_total (k' - k) (F * (W / L)) with h | h
    · have : k' - k - a = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · have e1 : k' - k - a ≤ F * (p / L) - F * (W / L) := by omega
      have hp' : L * (F * (p / L)) = F * p := by rw [mul_left_comm, Nat.mul_div_cancel' hpd]
      have hW' : L * (F * (W / L)) = F * W := by rw [mul_left_comm, Nat.mul_div_cancel' hWd]
      have e2 : L * (k' - k - a) ≤ L * (F * (p / L)) - L * (F * (W / L)) := by
        rw [← Nat.mul_sub]; exact Nat.mul_le_mul_left L e1
      rw [hp', hW', ← Nat.mul_sub] at e2
      exact le_trans e2 (Nat.mul_le_mul_left F (by omega))
  have key : ∃ (Pl' : Finset ℕ) (x' : ℕ → ℕ) (T' : ℕ),
      Pl' ⊆ Ico k' n ∧ L ∣ T' ∧ T₁ ≤ T' ∧
      (∀ g ∈ Pl', (∃ i < F, x' g % L = r i) ∧ T₁ ≤ x' g ∧
        ∀ i ≤ J, x' g + sig J v g i < T' ∧ x' g + sig J v g i + δ g < T' + δ n) ∧
      (∀ g ∈ Pl', ∀ g' ∈ Pl', ∀ i ≤ J, ∀ i' ≤ J,
        x' g + sig J v g i = x' g' + sig J v g' i' → g = g' ∧ i = i') ∧
      (∀ g ∈ Pl', ∀ g' ∈ Pl', ∀ i ≤ J, ∀ i' ≤ J,
        x' g + sig J v g i + δ g = x' g' + sig J v g' i' + δ g' → g = g' ∧ i = i') ∧
      F * T' ≤ F * T + L * (J + 1) * (a + Pl'.card) + F * (2 * J + 1) * (pot J v δ n - pot J v δ k)
        + F * (J + 1) * B ∧
      L * (n - k' - Pl'.card) ≤ F * (pot J v δ n - pot J v δ k') := by
    rcases Nat.eq_or_lt_of_le hk'n with hk'n' | hk'n'
    · refine ⟨∅, fun _ => 0, T₁, by simp, hT₁d, le_rfl, by simp, by simp, by simp, ?_, by simp [hk'n']⟩
      rw [hT₁]
      have h1 := Nat.mul_le_mul_left F (Nat.mul_le_mul_left J hqB)
      have h2 := Nat.mul_le_mul_left F hpB
      have h3 := Nat.zero_le (L * (J + 1) * (a + (∅ : Finset ℕ).card))
      have h4 := Nat.zero_le (F * (2 * J + 1) * (pot J v δ n - pot J v δ k))
      linarith only [h1, h2, h3, h4]
    · obtain ⟨Pl', x', T', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        ih (n - k') (by omega) k' rfl hk'n T₁ hT₁d
      refine ⟨Pl', x', T', h1, h2, h3, h4, h5, h6, ?_, h8⟩
      have haW : a = F * (W / L) := by
        have : W / L ≤ p / L := Nat.div_le_div_right hWp
        have := Nat.mul_le_mul_left F this
        omega
      have w1 := waste J p q E hpq (by omega)
      rw [← hW] at w1
      have w2 := Nat.mul_le_mul_left F w1
      have w3 : L * (J + 1) * a = (J + 1) * F * W := by
        rw [haW, show L * (J + 1) * (F * (W / L)) = (J + 1) * F * (L * (W / L)) by ring,
          Nat.mul_div_cancel' hWd]
      have w4 := Nat.mul_le_mul_left (F * (2 * J + 1)) hpot1
      have w5 : F * (2 * J + 1) * (pot J v δ n - pot J v δ k) =
          F * (2 * J + 1) * (pot J v δ n - pot J v δ k') + F * (2 * J + 1) * (pot J v δ k' - pot J v δ k) := by
        rw [← mul_add]; congr 1; omega
      rw [hT₁] at h7
      linarith only [h7, w2, w3, w4, w5]
  obtain ⟨Pl', x', T', hsub, hT'd, hT₁T', hprop, hinj1, hinj2, hcount, hdef⟩ := key
  obtain ⟨x, hx1, hx2⟩ : ∃ x : ℕ → ℕ, (∀ g < k', x g = elig L F r T (g - k)) ∧ (∀ g, k' ≤ g → x g = x' g) :=
    ⟨fun g => if g < k' then elig L F r T (g - k) else x' g, fun g hg => if_pos hg,
      fun g hg => if_neg (by omega)⟩
  have hdisj : Disjoint (Ico k (k + a)) Pl' := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    have := Finset.mem_Ico.1 (hsub hg')
    have := Finset.mem_Ico.1 hg
    omega
  have hcard : (Ico k (k + a) ∪ Pl').card = a + Pl'.card := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico]; omega
  have hPl'n : Pl'.card ≤ n - k' := by
    have := Finset.card_le_card hsub; rwa [Nat.card_Ico] at this
  -- membership split
  have split : ∀ g ∈ Ico k (k + a) ∪ Pl', (∃ m < a, g = k + m) ∨ (g ∈ Pl' ∧ k' ≤ g) := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · left; have := Finset.mem_Ico.1 hg; exact ⟨g - k, by omega, by omega⟩
    · right; exact ⟨hg, (Finset.mem_Ico.1 (hsub hg)).1⟩
  have xs : ∀ m < a, x (k + m) = elig L F r T m := fun m hm => by
    rw [hx1 _ (by omega), Nat.add_sub_cancel_left]
  have hδk' : δ k' ≤ δ n := hδ hk'n
  refine ⟨Ico k (k + a) ∪ Pl', x, T', ?_, hT'd, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases split g hg with ⟨m, hm, rfl⟩ | ⟨hg, hg'⟩
    · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · have := Finset.mem_Ico.1 (hsub hg); exact Finset.mem_Ico.2 ⟨by omega, this.2⟩
  · intro g hg
    rcases split g hg with ⟨m, hm, rfl⟩ | ⟨hg, hg'⟩
    · rw [xs m hm]
      refine ⟨⟨m % F, Nat.mod_lt m hF, ?_⟩, by unfold elig; omega, fun i hi => ?_⟩
      · have := elig_mod (T := T) (m := m) (r := r) (F := F) hT (dvd_zero L) (hr _ (Nat.mod_lt m hF))
        rwa [add_zero] at this
      · have := hslot m hm i hi; constructor <;> omega
    · rw [hx2 g hg']
      obtain ⟨a1, a2, a3⟩ := hprop g hg
      exact ⟨a1, by omega, a3⟩
  · intro g hg g' hg' i hi i' hi' h
    rcases split g hg with ⟨m, hm, rfl⟩ | ⟨hg, hgk⟩ <;>
      rcases split g' hg' with ⟨m', hm', rfl⟩ | ⟨hg', hgk'⟩
    · rw [xs m hm, xs m' hm'] at h
      have := hcore (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => dvd_zero L) (by simp) m hm m' hm' i hi i' hi'
        (by simpa using h)
      exact ⟨by omega, this.2⟩
    · rw [xs m hm, hx2 g' hgk'] at h
      have := (hslot m hm i hi).1
      have := (hprop g' hg').2.1
      omega
    · rw [xs m' hm', hx2 g hgk] at h
      have := (hslot m' hm' i' hi').1
      have := (hprop g hg).2.1
      omega
    · rw [hx2 g hgk, hx2 g' hgk'] at h
      exact hinj1 g hg g' hg' i hi i' hi' h
  · intro g hg g' hg' i hi i' hi' h
    rcases split g hg with ⟨m, hm, rfl⟩ | ⟨hg, hgk⟩ <;>
      rcases split g' hg' with ⟨m', hm', rfl⟩ | ⟨hg', hgk'⟩
    · rw [xs m hm, xs m' hm'] at h
      have := hcore δ hδ hδd le_rfl m hm m' hm' i hi i' hi' h
      exact ⟨by omega, this.2⟩
    · rw [xs m hm, hx2 g' hgk'] at h
      have := (hslot m hm i hi).2
      have := (hprop g' hg').2.1
      have := hδ hgk'
      omega
    · rw [xs m' hm', hx2 g hgk] at h
      have := (hslot m' hm' i' hi').2
      have := (hprop g hg).2.1
      have := hδ hgk
      omega
    · rw [hx2 g hgk, hx2 g' hgk'] at h
      exact hinj2 g hg g' hg' i hi i' hi' h
  · rw [hcard]; exact hcount
  · rw [hcard]
    have e1 : n - k - (a + Pl'.card) = (k' - k - a) + (n - k' - Pl'.card) := by omega
    have e2 : pot J v δ n - pot J v δ k = (pot J v δ n - pot J v δ k') + (pot J v δ k' - pot J v δ k) := by
      omega
    rw [e1, e2, mul_add, mul_add]
    have := Nat.mul_le_mul_left F hpot1
    omega

/-- Groups meeting a set `O` through an injective slot map number at most `|O|`. -/
theorem card_hit {Pl O : Finset ℕ} {J : ℕ} (f : ℕ → ℕ → ℕ) [DecidablePred fun g => ∃ i ≤ J, f g i ∈ O]
    (hf : ∀ g ∈ Pl, ∀ g' ∈ Pl, ∀ i ≤ J, ∀ i' ≤ J, f g i = f g' i' → g = g') :
    (Pl.filter fun g => ∃ i ≤ J, f g i ∈ O).card ≤ O.card := by
  classical
  have hsub : (Pl.filter fun g => ∃ i ≤ J, f g i ∈ O) ⊆
      O.biUnion fun o => Pl.filter fun g => ∃ i ≤ J, f g i = o := by
    intro g hg
    simp only [Finset.mem_filter] at hg
    obtain ⟨hg, i, hi, ho⟩ := hg
    exact Finset.mem_biUnion.2 ⟨_, ho, Finset.mem_filter.2 ⟨hg, i, hi, rfl⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  calc ∑ o ∈ O, (Pl.filter fun g => ∃ i ≤ J, f g i = o).card ≤ ∑ _o ∈ O, 1 :=
        Finset.sum_le_sum fun o _ => Finset.card_le_one.2 fun g hg g' hg' => by
          simp only [Finset.mem_filter] at hg hg'
          obtain ⟨hg, i, hi, rfl⟩ := hg
          obtain ⟨hg', i', hi', he⟩ := hg'
          exact hf g hg g' hg' i hi i' hi' he.symm
    _ = O.card := by simp

/-- Groups meeting `O₁` or `O₂` through injective slot maps number at most `|O₁| + |O₂|`. -/
theorem card_hit2 {Pl A O₁ O₂ : Finset ℕ} {J : ℕ} (f₁ f₂ : ℕ → ℕ → ℕ)
    (hf₁ : ∀ g ∈ Pl, ∀ g' ∈ Pl, ∀ i ≤ J, ∀ i' ≤ J, f₁ g i = f₁ g' i' → g = g')
    (hf₂ : ∀ g ∈ Pl, ∀ g' ∈ Pl, ∀ i ≤ J, ∀ i' ≤ J, f₂ g i = f₂ g' i' → g = g') (hA : A ⊆ Pl)
    (hA' : ∀ g ∈ A, ∃ i ≤ J, f₁ g i ∈ O₁ ∨ f₂ g i ∈ O₂) : A.card ≤ O₁.card + O₂.card := by
  classical
  have hs : A ⊆ (Pl.filter fun g => ∃ i ≤ J, f₁ g i ∈ O₁) ∪ (Pl.filter fun g => ∃ i ≤ J, f₂ g i ∈ O₂) := by
    intro g hg
    obtain ⟨i, hi, h | h⟩ := hA' g hg
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hA hg, i, hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hA hg, i, hi, h⟩)
  have c1 := card_hit (Pl := Pl) (O := O₁) f₁ hf₁
  have c2 := card_hit (Pl := Pl) (O := O₂) f₂ hf₂
  have := le_trans (Finset.card_le_card hs) (Finset.card_union_le _ _)
  omega

/-- **Cleanup.** Groups of `D` (sizes `j g`, offsets `σ g i`, shifts `δ g`) are placed greedily at the
eligible points `elig T m`, `m < F w`, avoiding forbidden low values `FL`, high values `FH` and each other. -/
theorem cleanup {L F K : ℕ} {r : ℕ → ℕ} (hF : 0 < F) (hr : ∀ i < F, r i < L)
    (hrinj : ∀ i < F, ∀ i' < F, r i = r i' → i = i') {T w : ℕ} (hT : L ∣ T)
    (j δ : ℕ → ℕ) (σ : ℕ → ℕ → ℕ) (hj : ∀ g, j g + 1 ≤ K)
    (hσ : ∀ g, ∀ i ≤ j g, ∀ i' ≤ j g, σ g i = σ g i' → i = i') (FL FH : Finset ℕ) :
    ∀ D : Finset ℕ, K * (FL.card + FH.card + 2 * K * D.card) < F * w → ∃ x : ℕ → ℕ,
      (∀ g ∈ D, ∃ m < F * w, x g = elig L F r T m) ∧
      (∀ g ∈ D, ∀ i ≤ j g, x g + σ g i ∉ FL ∧ x g + σ g i + δ g ∉ FH) ∧
      (∀ g ∈ D, ∀ g' ∈ D, ∀ i ≤ j g, ∀ i' ≤ j g', x g + σ g i = x g' + σ g' i' → g = g' ∧ i = i') ∧
      (∀ g ∈ D, ∀ g' ∈ D, ∀ i ≤ j g, ∀ i' ≤ j g',
        x g + σ g i + δ g = x g' + σ g' i' + δ g' → g = g' ∧ i = i') := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, by simp, by simp, by simp, by simp⟩
  | insert g₀ D hg₀ ih =>
    intro hcard
    rw [Finset.card_insert_of_not_mem hg₀] at hcard
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_left K (by nlinarith)) hcard)
    set PL := D.biUnion fun g => (range (j g + 1)).image fun i => x g + σ g i with hPL
    set PH := D.biUnion fun g => (range (j g + 1)).image fun i => x g + σ g i + δ g with hPH
    have cPL : PL.card ≤ K * D.card := by
      calc PL.card ≤ ∑ g ∈ D, ((range (j g + 1)).image fun i => x g + σ g i).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ D, K := Finset.sum_le_sum fun g _ =>
            le_trans Finset.card_image_le (le_of_eq_of_le (Finset.card_range _) (hj g))
        _ = K * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have cPH : PH.card ≤ K * D.card := by
      calc PH.card ≤ ∑ g ∈ D, ((range (j g + 1)).image fun i => x g + σ g i + δ g).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ D, K := Finset.sum_le_sum fun g _ =>
            le_trans Finset.card_image_le (le_of_eq_of_le (Finset.card_range _) (hj g))
        _ = K * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    set Bad := (range (j g₀ + 1)).biUnion fun i =>
      (FL ∪ PL).image (fun y => y - σ g₀ i) ∪ (FH ∪ PH).image (fun y => y - σ g₀ i - δ g₀) with hBad
    have cBad : Bad.card < F * w := by
      have h1 : Bad.card ≤ (j g₀ + 1) * ((FL.card + K * D.card) + (FH.card + K * D.card)) := by
        calc Bad.card ≤ ∑ i ∈ range (j g₀ + 1), ((FL ∪ PL).image (fun y => y - σ g₀ i) ∪
              (FH ∪ PH).image (fun y => y - σ g₀ i - δ g₀)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ range (j g₀ + 1), ((FL.card + K * D.card) + (FH.card + K * D.card)) := by
            refine Finset.sum_le_sum fun i _ => le_trans (Finset.card_union_le _ _) (add_le_add ?_ ?_)
            · exact le_trans Finset.card_image_le (le_trans (Finset.card_union_le _ _) (by omega))
            · exact le_trans Finset.card_image_le (le_trans (Finset.card_union_le _ _) (by omega))
          _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have h2 := Nat.mul_le_mul_right ((FL.card + K * D.card) + (FH.card + K * D.card)) (hj g₀)
      have h3 : K * ((FL.card + K * D.card) + (FH.card + K * D.card)) ≤
          K * (FL.card + FH.card + 2 * K * (D.card + 1)) := Nat.mul_le_mul_left K (by nlinarith)
      omega
    set Cand := (range (F * w)).image (elig L F r T) with hCand
    have cCand : Cand.card = F * w := by
      rw [Finset.card_image_of_injective _ (fun m m' h => elig_inj hF hr hrinj hT h), Finset.card_range]
    obtain ⟨y, hyC, hyB⟩ := Finset.exists_mem_not_mem_of_card_lt_card (cCand ▸ cBad)
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hyC
    rw [Finset.mem_range] at hm
    have nl : ∀ i ≤ j g₀, ∀ z ∈ FL ∪ PL, elig L F r T m + σ g₀ i ≠ z := by
      intro i hi z hz h
      apply hyB
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hz, by omega⟩)⟩
    have nh : ∀ i ≤ j g₀, ∀ z ∈ FH ∪ PH, elig L F r T m + σ g₀ i + δ g₀ ≠ z := by
      intro i hi z hz h
      apply hyB
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega),
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨z, hz, by omega⟩)⟩
    have inPL : ∀ g ∈ D, ∀ i ≤ j g, x g + σ g i ∈ PL := fun g hg i hi =>
      Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩⟩
    have inPH : ∀ g ∈ D, ∀ i ≤ j g, x g + σ g i + δ g ∈ PH := fun g hg i hi =>
      Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩⟩
    obtain ⟨x', hx'0, hx'D⟩ : ∃ x' : ℕ → ℕ, x' g₀ = elig L F r T m ∧ ∀ g ∈ D, x' g = x g :=
      ⟨fun g => if g = g₀ then elig L F r T m else x g, if_pos rfl,
        fun g hg => if_neg (by rintro rfl; exact hg₀ hg)⟩
    refine ⟨x', ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact ⟨m, hm, hx'0⟩
      · rw [hx'D g hg]; exact hx1 g hg
    · intro g hg i hi
      rcases Finset.mem_insert.1 hg with rfl | hg
      · rw [hx'0]
        exact ⟨fun h => nl i hi _ (Finset.mem_union_left _ h) rfl,
          fun h => nh i hi _ (Finset.mem_union_left _ h) rfl⟩
      · rw [hx'D g hg]; exact hx2 g hg i hi
    · intro g hg g' hg' i hi i' hi' h
      rcases Finset.mem_insert.1 hg with e | hgD <;> rcases Finset.mem_insert.1 hg' with e' | hg'D
      · rw [e] at hi h; rw [e'] at hi' h; rw [hx'0] at h
        exact ⟨e.trans e'.symm, hσ g₀ i hi i' hi' (by omega)⟩
      · rw [e] at hi h; rw [hx'0, hx'D g' hg'D] at h
        exact absurd h (nl i hi _ (Finset.mem_union_right _ (inPL g' hg'D i' hi')))
      · rw [e'] at hi' h; rw [hx'0, hx'D g hgD] at h
        exact absurd h.symm (nl i' hi' _ (Finset.mem_union_right _ (inPL g hgD i hi)))
      · rw [hx'D g hgD, hx'D g' hg'D] at h; exact hx3 g hgD g' hg'D i hi i' hi' h
    · intro g hg g' hg' i hi i' hi' h
      rcases Finset.mem_insert.1 hg with e | hgD <;> rcases Finset.mem_insert.1 hg' with e' | hg'D
      · rw [e] at hi h; rw [e'] at hi' h; rw [hx'0] at h
        exact ⟨e.trans e'.symm, hσ g₀ i hi i' hi' (by omega)⟩
      · rw [e] at hi h; rw [hx'0, hx'D g' hg'D] at h
        exact absurd h (nh i hi _ (Finset.mem_union_right _ (inPH g' hg'D i' hi')))
      · rw [e'] at hi' h; rw [hx'0, hx'D g hgD] at h
        exact absurd h.symm (nh i' hi' _ (Finset.mem_union_right _ (inPH g hgD i hi)))
      · rw [hx'D g hgD, hx'D g' hg'D] at h; exact hx4 g hgD g' hg'D i hi i' hi' h

/-- Number of low pairs in group `g`: `J` for `g < NL / J`, the remainder for `g = NL / J`, then `0`. -/
def jj (J NL g : ℕ) : ℕ := min J (NL - J * g)

theorem jj_le (J NL g : ℕ) : jj J NL g ≤ J := min_le_left _ _

theorem jj_full {J NL g : ℕ} (h : g < NL / J) : jj J NL g = J := by
  unfold jj
  have h1 : J * (g + 1) ≤ J * (NL / J) := Nat.mul_le_mul_left J h
  have h2 := Nat.mul_div_le NL J
  rw [Nat.mul_succ] at h1
  omega

theorem jj_zero {J NL g : ℕ} (hJ : 0 < J) (h : NL / J + 1 ≤ g) : jj J NL g = 0 := by
  unfold jj
  have h1 : NL < J * (NL / J + 1) := Nat.lt_mul_div_succ NL hJ
  have h2 := Nat.mul_le_mul_left J h
  omega

theorem poly1 (K : ℕ) (hK : 1 ≤ K) : 4 * K + 16 * K ^ 2 ≤ 20 * K ^ 3 := by
  nlinarith [Nat.mul_le_mul hK hK, Nat.mul_le_mul (Nat.mul_le_mul hK hK) hK]

theorem poly3 (K L : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) : 4 * K ^ 2 + 2 * L ≤ 20 * K ^ 3 * L := by
  have h1 : 4 * K ^ 2 + 2 ≤ 20 * K ^ 3 := by
    nlinarith [Nat.mul_le_mul hK hK, Nat.mul_le_mul (Nat.mul_le_mul hK hK) hK]
  have h2 := Nat.mul_le_mul_right L h1
  nlinarith

theorem poly_bound (J : ℕ) (hJ : 1 ≤ J) :
    4 * (J + 1) ^ 2 * (J + 4) + 2 * (2 * J ^ 2 + 7 * J + 13) ≤ 20 * (J + 1) ^ 3 := by
  nlinarith [Nat.mul_le_mul hJ hJ, Nat.mul_le_mul (Nat.mul_le_mul hJ hJ) hJ]

set_option maxHeartbeats 2000000 in
/-- **Packing of all groups.** Groups `g < NH`: group `g` has `jj J NL g` low entries `v (J g + t)` and
shift `δ g`. Bases `X g` are found so that all low slots `X g + sig` are distinct, all high slots
`X g + sig + δ g` are distinct, everything lies below `U` (resp. `U + 2B`) with `2 (U + B) ≤ P`,
residues are eligible, and no label meets `OF`. -/
theorem pack {L F J B S P NL NH : ℕ} {r v δ : ℕ → ℕ} (OF : Finset ℕ)
    (hL : 0 < L) (hF : 0 < F) (hFL : F ≤ L) (hr : ∀ i < F, r i < L)
    (hrinj : ∀ i < F, ∀ i' < F, r i = r i' → i = i')
    (hJ : 1 ≤ J) (hB : L ≤ B) (hBd : L ∣ B)
    (hv : Monotone v) (hvL : ∀ k, L ≤ v k) (hvB : ∀ k, v k ≤ B) (hvd : ∀ k, L ∣ v k)
    (hδ : Monotone δ) (hδB : ∀ g, δ g ≤ 2 * B) (hδd : ∀ g, L ∣ δ g)
    (hNL : NL ≤ J * NH) (hOF : OF.card ≤ S)
    (hP : L * (2 * NL + 2 * NH + 20 * (J + 1) ^ 3 * (B + S + L)) ≤ F * P) :
    ∃ X : ℕ → ℕ, ∃ U : ℕ, 2 * (U + B) ≤ P ∧
      (∀ g < NH, (∃ i < F, X g % L = r i) ∧ 2 * B ≤ X g ∧
        ∀ i ≤ jj J NL g, X g + sig J v g i < U ∧ X g + sig J v g i + δ g < U + 2 * B ∧
          X g + sig J v g i ∉ OF ∧ P + B - (X g + sig J v g i + δ g) ∉ OF) ∧
      (∀ g < NH, ∀ g' < NH, ∀ i ≤ jj J NL g, ∀ i' ≤ jj J NL g',
        X g + sig J v g i = X g' + sig J v g' i' → g = g' ∧ i = i') ∧
      (∀ g < NH, ∀ g' < NH, ∀ i ≤ jj J NL g, ∀ i' ≤ jj J NL g',
        X g + sig J v g i + δ g = X g' + sig J v g' i' + δ g' → g = g' ∧ i = i') := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = NL / J := ⟨_, rfl⟩
  have hmNH : m ≤ NH := by rw [hm]; exact Nat.div_le_of_le_mul hNL
  have hJm : J * m ≤ NL := by rw [hm]; exact Nat.mul_div_le NL J
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = min (m + 1) NH := ⟨_, rfl⟩
  have hB2 : L ∣ 2 * B := dvd_mul_of_dvd_right hBd 2
  -- region A: full groups
  obtain ⟨PA, xA, TA, hPA, hTAd, hTA0, propA, injA1, injA2, cntA, defA⟩ :=
    strip (J := J) hL hF hr hrinj hv hδ hvL hvB hvd hδd m (m - 0) 0 rfl (Nat.zero_le m) (2 * B) hB2
  -- region Z: groups without low pairs
  obtain ⟨PZ, xZ, TZ, hPZ, hTZd, hTZ0, propZ, injZ1, injZ2, cntZ, defZ⟩ :=
    strip (J := 0) (v := fun _ => B) (B := B) hL hF hr hrinj monotone_const hδ (fun _ => hB)
      (fun _ => le_rfl) (fun _ => hBd) hδd NH (NH - m₁) m₁ rfl (by omega) (TA + 2 * B) (dvd_add hTAd hB2)
  have sigZ : ∀ g, sig 0 (fun _ => B) g 0 = 0 := fun g => sig_zero _ _ _
  set FH := OF.image (fun o => P + B - o) with hFH
  have cFH : FH.card ≤ S := le_trans Finset.card_image_le hOF
  set GA := PA.filter (fun g => ∀ i ≤ J, xA g + sig J v g i ∉ OF ∧ xA g + sig J v g i + δ g ∉ FH) with hGA
  set GZ := PZ.filter (fun g => ∀ i ≤ 0, xZ g + sig 0 (fun _ => B) g i ∉ OF ∧
    xZ g + sig 0 (fun _ => B) g i + δ g ∉ FH) with hGZ
  -- bad groups
  have badA : (PA \ GA).card ≤ 2 * S := by
    have := card_hit2 (Pl := PA) (A := PA \ GA) (O₁ := OF) (O₂ := FH) (J := J)
      (fun g i => xA g + sig J v g i) (fun g i => xA g + sig J v g i + δ g)
      (fun g hg g' hg' i hi i' hi' h => (injA1 g hg g' hg' i hi i' hi' h).1)
      (fun g hg g' hg' i hi i' hi' h => (injA2 g hg g' hg' i hi i' hi' h).1) Finset.sdiff_subset
      (fun g hg => by
        rw [Finset.mem_sdiff] at hg
        by_contra hc
        push_neg at hc
        exact hg.2 (Finset.mem_filter.2 ⟨hg.1, fun i hi => hc i hi⟩))
    omega
  have badZ : (PZ \ GZ).card ≤ 2 * S := by
    have := card_hit2 (Pl := PZ) (A := PZ \ GZ) (O₁ := OF) (O₂ := FH) (J := 0)
      (fun g i => xZ g + sig 0 (fun _ => B) g i) (fun g i => xZ g + sig 0 (fun _ => B) g i + δ g)
      (fun g hg g' hg' i hi i' hi' h => (injZ1 g hg g' hg' i hi i' hi' h).1)
      (fun g hg g' hg' i hi i' hi' h => (injZ2 g hg g' hg' i hi i' hi' h).1) Finset.sdiff_subset
      (fun g hg => by
        rw [Finset.mem_sdiff] at hg
        by_contra hc
        push_neg at hc
        exact hg.2 (Finset.mem_filter.2 ⟨hg.1, fun i hi => hc i hi⟩))
    omega  -- deferred groups
  set Def := (range NH).filter (fun g => g ∉ GA ∧ g ∉ GZ) with hDef
  have potA : pot J v δ m - pot J v δ 0 ≤ J * B + 2 * B := by
    unfold pot
    have := Nat.mul_le_mul_left J (hvB (J * m))
    have := hδB m
    omega
  have potZ : pot 0 (fun _ => B) δ NH - pot 0 (fun _ => B) δ m₁ ≤ 2 * B := by
    unfold pot
    have := hδB NH
    simp only [zero_mul, zero_add]
    omega
  have hPAm : PA.card ≤ m := by
    have := Finset.card_le_card hPA; rwa [Nat.card_Ico, Nat.sub_zero] at this
  have hPZm : PZ.card ≤ NH - m₁ := by
    have := Finset.card_le_card hPZ; rwa [Nat.card_Ico] at this
  have dA : m - PA.card ≤ J * B + 2 * B := by
    have h1 := le_trans defA (Nat.mul_le_mul_left F potA)
    have h2 := Nat.mul_le_mul_right (J * B + 2 * B) hFL
    rw [Nat.sub_zero] at h1
    exact Nat.le_of_mul_le_mul_left (le_trans h1 h2) hL
  have dZ : NH - m₁ - PZ.card ≤ 2 * B := by
    have h1 := le_trans defZ (Nat.mul_le_mul_left F potZ)
    have h2 := Nat.mul_le_mul_right (2 * B) hFL
    exact Nat.le_of_mul_le_mul_left (le_trans h1 h2) hL
  have cDef : Def.card ≤ J * B + 4 * B + 4 * S + 1 := by
    have hs : Def ⊆ (((range m \ PA) ∪ (PA \ GA)) ∪ Ico m m₁) ∪ ((Ico m₁ NH \ PZ) ∪ (PZ \ GZ)) := by
      intro g hg
      rw [hDef, Finset.mem_filter, Finset.mem_range] at hg
      obtain ⟨hgN, hgA, hgZ⟩ := hg
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
      by_cases h1 : g < m
      · by_cases h2 : g ∈ PA
        · exact Or.inl (Or.inl (Or.inr ⟨h2, hgA⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
      · by_cases h3 : g < m₁
        · exact Or.inl (Or.inr ⟨by omega, h3⟩)
        · by_cases h2 : g ∈ PZ
          · exact Or.inr (Or.inr ⟨h2, hgZ⟩)
          · exact Or.inr (Or.inl ⟨⟨by omega, hgN⟩, h2⟩)
    have hPAr : PA ⊆ range m := fun g hg => by
      have := hPA hg
      simp only [Finset.mem_Ico] at this
      exact Finset.mem_range.2 this.2
    have e1 : (range m \ PA).card = m - PA.card := by
      rw [Finset.card_sdiff hPAr, Finset.card_range]
    have e2 : (Ico m₁ NH \ PZ).card = NH - m₁ - PZ.card := by
      rw [Finset.card_sdiff hPZ, Nat.card_Ico]
    have e3 : (Ico m m₁).card ≤ 1 := by rw [Nat.card_Ico]; omega
    have := Finset.card_le_card hs
    have u1 := Finset.card_union_le (((range m \ PA) ∪ (PA \ GA)) ∪ Ico m m₁) ((Ico m₁ NH \ PZ) ∪ (PZ \ GZ))
    have u2 := Finset.card_union_le ((range m \ PA) ∪ (PA \ GA)) (Ico m m₁)
    have u3 := Finset.card_union_le (range m \ PA) (PA \ GA)
    have u4 := Finset.card_union_le (Ico m₁ NH \ PZ) (PZ \ GZ)
    omega
  -- cleanup
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = (J + 1) * (2 * S + 2 * (J + 1) * Def.card) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = X₀ / F + 1 := ⟨_, rfl⟩
  have hFw : X₀ < F * w := by rw [hw]; exact Nat.lt_mul_div_succ X₀ hF
  have hFw' : F * w ≤ X₀ + F := by rw [hw, Nat.mul_succ]; have := Nat.mul_div_le X₀ F; omega
  obtain ⟨TC, hTC⟩ : ∃ TC, TC = TZ + 2 * B := ⟨_, rfl⟩
  have hTCd : L ∣ TC := hTC ▸ dvd_add hTZd hB2
  obtain ⟨xC, propC1, propC2, injC1, injC2⟩ :=
    cleanup (K := J + 1) (w := w) hF hr hrinj hTCd (jj J NL) δ (sig J v) (fun g => by have := jj_le J NL g; omega)
      (fun g i hi i' hi' h => by
        rcases lt_trichotomy i i' with h' | h' | h'
        · exact absurd h (ne_of_lt (sig_strict hvL hL g h'))
        · exact h'
        · exact absurd h.symm (ne_of_lt (sig_strict hvL hL g h')))
      OF FH Def (by
        have : (J + 1) * (OF.card + FH.card + 2 * (J + 1) * Def.card) ≤ X₀ := by
          rw [hX₀]; apply Nat.mul_le_mul_left; omega
        omega)
  -- the bases
  obtain ⟨X, hXA, hXZ, hXC⟩ : ∃ X : ℕ → ℕ, (∀ g ∈ GA, X g = xA g) ∧ (∀ g ∈ GZ, X g = xZ g) ∧
      (∀ g ∈ Def, X g = xC g) := by
    refine ⟨fun g => if g ∈ GA then xA g else if g ∈ GZ then xZ g else xC g, fun g hg => if_pos hg,
      fun g hg => ?_, fun g hg => ?_⟩
    · have : g ∉ GA := by
        intro h
        have h1 := hPA (Finset.mem_filter.1 h).1
        have h2 := hPZ (Finset.mem_filter.1 hg).1
        simp only [Finset.mem_Ico] at h1 h2
        omega
      simp only [if_neg this, if_pos hg]
    · rw [hDef, Finset.mem_filter] at hg
      simp only [if_neg hg.2.1, if_neg hg.2.2]
  obtain ⟨U, hU⟩ : ∃ U, U = TC + L * w + J * B := ⟨_, rfl⟩
  -- space
  have space : 2 * (U + B) ≤ P := by
    have s1 : F * TA ≤ L * (J + 1) * PA.card + F * B * (2 * J ^ 2 + 6 * J + 5) := by
      have h := Nat.mul_le_mul_left (F * (2 * J + 1)) potA
      linarith only [cntA, h]
    have s2 : F * TZ ≤ F * TA + L * PZ.card + F * B * 5 := by
      have h := Nat.mul_le_mul_left F potZ
      linarith only [cntZ, h]
    have s3 : (J + 1) * PA.card + PZ.card ≤ NL + NH := by
      have h1 := Nat.mul_le_mul_left J hPAm
      have h2 : (J + 1) * PA.card = J * PA.card + PA.card := by ring
      omega
    have s4 : F * B * (2 * J ^ 2 + 7 * J + 13) ≤ L * B * (2 * J ^ 2 + 7 * J + 13) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFL)
    have s5 : 2 * X₀ + 2 * L + 2 * B * (2 * J ^ 2 + 7 * J + 13) ≤ 20 * (J + 1) ^ 3 * (B + S + L) := by
      have p2 : 2 * X₀ ≤ 4 * (J + 1) * S + 4 * (J + 1) ^ 2 * (J * B + 4 * B + 4 * S + 1) := by
        have h := Nat.mul_le_mul_left (4 * (J + 1) ^ 2) cDef
        linarith only [hX₀, h]
      have p4 := Nat.mul_le_mul_right S (poly1 (J + 1) (by omega))
      have p5 := poly3 (J + 1) L (by omega) hL
      have p6 := Nat.mul_le_mul_right B (poly_bound J hJ)
      linarith only [p2, p4, p5, p6]
    have s6 : F * (2 * (U + B)) ≤ L * (2 * NL + 2 * NH + 20 * (J + 1) ^ 3 * (B + S + L)) := by
      have t1 := Nat.mul_le_mul_left L hFw'
      have t2 := Nat.mul_le_mul_left L s3
      have t3 := Nat.mul_le_mul_left L s5
      have t4 := Nat.mul_le_mul_left L hFL
      rw [hU, hTC]
      linarith only [s1, s2, s4, t1, t2, t3, t4]
    exact Nat.le_of_mul_le_mul_left (le_trans s6 hP) hF  -- regions
  have regA : ∀ g ∈ GA, g < m ∧ ∀ i ≤ jj J NL g, 2 * B ≤ X g ∧ X g + sig J v g i < TA ∧
      X g + sig J v g i + δ g < TA + 2 * B := by
    intro g hg
    have hgPA := (Finset.mem_filter.1 hg).1
    have hgm : g < m := by have := hPA hgPA; simp only [Finset.mem_Ico] at this; exact this.2
    refine ⟨hgm, fun i hi => ?_⟩
    rw [jj_full (hm ▸ hgm)] at hi
    obtain ⟨-, h2, h3⟩ := propA g hgPA
    have := h3 i hi
    have := hδB m
    rw [hXA g hg]
    omega
  have regZ : ∀ g ∈ GZ, m + 1 ≤ g ∧ ∀ i ≤ jj J NL g, i = 0 ∧ TA + 2 * B ≤ X g ∧ X g + sig J v g i < TZ ∧
      X g + sig J v g i + δ g < TZ + 2 * B := by
    intro g hg
    have hgPZ := (Finset.mem_filter.1 hg).1
    have hgm : m + 1 ≤ g := by have := hPZ hgPZ; simp only [Finset.mem_Ico] at this; omega
    refine ⟨hgm, fun i hi => ?_⟩
    rw [jj_zero (by omega) (hm ▸ hgm)] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    obtain ⟨-, h2, h3⟩ := propZ g hgPZ
    have h4 := h3 0 le_rfl
    have h5 := hδB NH
    rw [sigZ] at h4
    rw [hXZ g hg, sig_zero]
    omega
  have regC : ∀ g ∈ Def, ∀ i ≤ jj J NL g, TC ≤ X g ∧ X g + sig J v g i < U ∧
      X g + sig J v g i + δ g < U + 2 * B := by
    intro g hg i hi
    obtain ⟨k, hk, hxk⟩ := propC1 g hg
    have e1 := elig_lt (T := TC) hF (hr _ (Nat.mod_lt k hF)) hk
    have e2 : sig J v g i ≤ i * B := sig_le hvB g i
    have e3 := Nat.mul_le_mul_right B (le_trans hi (jj_le J NL g))
    have e4 := hδB g
    have e5 : TC ≤ elig L F r TC k := by unfold elig; omega
    rw [hXC g hg, hxk]
    omega
  have trich : ∀ g < NH, g ∈ GA ∨ g ∈ GZ ∨ g ∈ Def := by
    intro g hg
    by_cases h1 : g ∈ GA
    · exact Or.inl h1
    · by_cases h2 : g ∈ GZ
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 hg, h1, h2⟩))
  have hTZA : TA + 2 * B ≤ TZ := hTZ0
  refine ⟨X, U, space, ?_, ?_, ?_⟩
  · intro g hg
    have hY : ∀ i ≤ jj J NL g, X g + sig J v g i + δ g ∉ FH → P + B - (X g + sig J v g i + δ g) ∉ OF := by
      intro i hi hn hO
      apply hn
      refine Finset.mem_image.2 ⟨_, hO, ?_⟩
      have : X g + sig J v g i + δ g < U + 2 * B := by
        rcases trich g hg with h | h | h
        · have := (regA g h).2 i hi; omega
        · have := (regZ g h).2 i hi; omega
        · exact (regC g h i hi).2.2
      omega
    rcases trich g hg with h | h | h
    · have hgPA := (Finset.mem_filter.1 h).1
      obtain ⟨hgm, hreg⟩ := regA g h
      refine ⟨by rw [hXA g h]; exact (propA g hgPA).1, by rw [hXA g h]; exact (propA g hgPA).2.1,
        fun i hi => ?_⟩
      have r1 := hreg i hi
      have hiJ : i ≤ J := le_trans hi (jj_le J NL g)
      have r2 := (Finset.mem_filter.1 h).2 i hiJ
      rw [← hXA g h] at r2
      exact ⟨by omega, by omega, r2.1, hY i hi r2.2⟩
    · have hgPZ := (Finset.mem_filter.1 h).1
      obtain ⟨hgm, hreg⟩ := regZ g h
      refine ⟨by rw [hXZ g h]; exact (propZ g hgPZ).1, by rw [hXZ g h]; have := (propZ g hgPZ).2.1; omega,
        fun i hi => ?_⟩
      obtain ⟨rfl, r1⟩ := hreg i hi
      have r2 := (Finset.mem_filter.1 h).2 0 le_rfl
      rw [sigZ, ← sig_zero J v g, ← hXZ g h] at r2
      exact ⟨by omega, by omega, r2.1, hY 0 hi r2.2⟩
    · obtain ⟨k, hk, hxk⟩ := propC1 g h
      refine ⟨⟨k % F, Nat.mod_lt k hF, ?_⟩, ?_, fun i hi => ?_⟩
      · rw [hXC g h, hxk]
        have := elig_mod (T := TC) (m := k) (r := r) (F := F) hTCd (dvd_zero L) (hr _ (Nat.mod_lt k hF))
        rwa [add_zero] at this
      · have := (regC g h 0 (Nat.zero_le _)).1; omega
      · have r1 := regC g h i hi
        have r2 := propC2 g h i hi
        rw [← hXC g h] at r2
        exact ⟨r1.2.1, r1.2.2, r2.1, hY i hi r2.2⟩
  · intro g hg g' hg' i hi i' hi' h
    rcases trich g hg with hA | hZ | hC <;> rcases trich g' hg' with hA' | hZ' | hC'
    · have hgPA := (Finset.mem_filter.1 hA).1
      have hgPA' := (Finset.mem_filter.1 hA').1
      rw [jj_full (hm ▸ (regA g hA).1)] at hi
      rw [jj_full (hm ▸ (regA g' hA').1)] at hi'
      rw [hXA g hA, hXA g' hA'] at h
      exact injA1 g hgPA g' hgPA' i hi i' hi' h
    · have := (regA g hA).2 i hi; have := (regZ g' hZ').2 i' hi'; omega
    · have := (regA g hA).2 i hi; have := regC g' hC' i' hi'; omega
    · have := (regZ g hZ).2 i hi; have := (regA g' hA').2 i' hi'; omega
    · obtain ⟨rfl, -⟩ := (regZ g hZ).2 i hi
      obtain ⟨rfl, -⟩ := (regZ g' hZ').2 i' hi'
      rw [hXZ g hZ, hXZ g' hZ', sig_zero, sig_zero] at h
      have := injZ1 g (Finset.mem_filter.1 hZ).1 g' (Finset.mem_filter.1 hZ').1 0 le_rfl 0 le_rfl
        (by rw [sigZ, sigZ]; exact h)
      exact ⟨this.1, rfl⟩
    · have := (regZ g hZ).2 i hi; have := regC g' hC' i' hi'; omega
    · have := regC g hC i hi; have := (regA g' hA').2 i' hi'; omega
    · have := regC g hC i hi; have := (regZ g' hZ').2 i' hi'; omega
    · rw [hXC g hC, hXC g' hC'] at h
      exact injC1 g hC g' hC' i hi i' hi' h
  · intro g hg g' hg' i hi i' hi' h
    rcases trich g hg with hA | hZ | hC <;> rcases trich g' hg' with hA' | hZ' | hC'
    · have hgPA := (Finset.mem_filter.1 hA).1
      have hgPA' := (Finset.mem_filter.1 hA').1
      rw [jj_full (hm ▸ (regA g hA).1)] at hi
      rw [jj_full (hm ▸ (regA g' hA').1)] at hi'
      rw [hXA g hA, hXA g' hA'] at h
      exact injA2 g hgPA g' hgPA' i hi i' hi' h
    · have := (regA g hA).2 i hi; have := (regZ g' hZ').2 i' hi'; omega
    · have := (regA g hA).2 i hi; have := regC g' hC' i' hi'; omega
    · have := (regZ g hZ).2 i hi; have := (regA g' hA').2 i' hi'; omega
    · obtain ⟨rfl, -⟩ := (regZ g hZ).2 i hi
      obtain ⟨rfl, -⟩ := (regZ g' hZ').2 i' hi'
      rw [hXZ g hZ, hXZ g' hZ', sig_zero, sig_zero] at h
      have := injZ2 g (Finset.mem_filter.1 hZ).1 g' (Finset.mem_filter.1 hZ').1 0 le_rfl 0 le_rfl
        (by rw [sigZ, sigZ]; exact h)
      exact ⟨this.1, rfl⟩
    · have := (regZ g hZ).2 i hi; have := regC g' hC' i' hi'; omega
    · have := regC g hC i hi; have := (regA g' hA').2 i' hi'; omega
    · have := regC g hC i hi; have := (regZ g' hZ').2 i' hi'; omega
    · rw [hXC g hC, hXC g' hC'] at h
      exact injC2 g hC g' hC' i hi i' hi' h

/-! ### Enumerations and pair codes -/

/-- The `k`-th element (increasing order) of a finset of naturals. -/
def enc (C : Finset ℕ) (k : ℕ) : ℕ := if h : k < C.card then C.orderEmbOfFin rfl ⟨k, h⟩ else 0

/-- The position of `x` in `C`. -/
def idx (C : Finset ℕ) (x : ℕ) : ℕ := if h : x ∈ C then ((C.orderIsoOfFin rfl).symm ⟨x, h⟩ : ℕ) else 0

theorem enc_mem {C : Finset ℕ} {k : ℕ} (hk : k < C.card) : enc C k ∈ C := by
  rw [enc, dif_pos hk]; exact Finset.orderEmbOfFin_mem C rfl _

theorem enc_mono {C : Finset ℕ} {k k' : ℕ} (h : k ≤ k') (hk' : k' < C.card) : enc C k ≤ enc C k' := by
  rw [enc, enc, dif_pos (lt_of_le_of_lt h hk'), dif_pos hk']
  exact (C.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 h)

theorem enc_inj {C : Finset ℕ} {k k' : ℕ} (hk : k < C.card) (hk' : k' < C.card)
    (h : enc C k = enc C k') : k = k' := by
  rw [enc, enc, dif_pos hk, dif_pos hk'] at h
  exact Fin.mk.inj_iff.1 ((C.orderEmbOfFin rfl).injective h)

theorem idx_lt {C : Finset ℕ} {x : ℕ} (hx : x ∈ C) : idx C x < C.card := by
  rw [idx, dif_pos hx]; exact Fin.is_lt _

theorem enc_idx {C : Finset ℕ} {x : ℕ} (hx : x ∈ C) : enc C (idx C x) = x := by
  rw [enc, dif_pos (idx_lt hx)]
  have : (⟨idx C x, idx_lt hx⟩ : Fin C.card) = (C.orderIsoOfFin rfl).symm ⟨x, hx⟩ := by
    ext; simp only [idx, dif_pos hx]
  rw [this, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem idx_enc {C : Finset ℕ} {k : ℕ} (hk : k < C.card) : idx C (enc C k) = k :=
  enc_inj (idx_lt (enc_mem hk)) hk (enc_idx (enc_mem hk))

/-- Codes `key s * M + t`, `t < cnt s`, of the pairs at the sites of `S'`. -/
def codes (S' : Finset ℕ) (key cnt : ℕ → ℕ) (M : ℕ) : Finset ℕ :=
  S'.biUnion fun s => (range (cnt s)).image fun t => key s * M + t

theorem code_div {M a t : ℕ} (ht : t < M) : (a * M + t) / M = a ∧ (a * M + t) % M = t := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

theorem mem_codes {S' : Finset ℕ} {key cnt : ℕ → ℕ} {M x : ℕ} (hM : ∀ s ∈ S', cnt s ≤ M) :
    x ∈ codes S' key cnt M ↔ ∃ s ∈ S', key s = x / M ∧ x % M < cnt s := by
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at ht
    have := code_div (a := key s) (lt_of_lt_of_le ht (hM s hs))
    exact ⟨s, hs, this.1.symm, by rw [this.2]; exact ht⟩
  · rintro ⟨s, hs, hk, ht⟩
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2 ⟨x % M, Finset.mem_range.2 ht, by
      rw [hk]; exact Nat.div_add_mod' x M⟩⟩

theorem card_codes {S' : Finset ℕ} {key cnt : ℕ → ℕ} {M : ℕ} (hkey : Set.InjOn key S')
    (hM : ∀ s ∈ S', cnt s ≤ M) : (codes S' key cnt M).card = ∑ s ∈ S', cnt s := by
  rw [codes, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_image_of_injective _ (fun t t' h => by simpa using h), Finset.card_range]
  · intro s hs s' hs' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t', ht', he⟩ := Finset.mem_image.1 hx'
    rw [Finset.mem_range] at ht ht'
    have e1 := code_div (a := key s) (lt_of_lt_of_le ht (hM s hs))
    have e2 := code_div (a := key s') (lt_of_lt_of_le ht' (hM s' hs'))
    rw [he] at e2
    exact hne (hkey hs hs' (e2.1.symm.trans e1.1).symm)

/-- Labels agree with lengths as multisets once every label is a length. -/
theorem map_eq_of_pred {α : Type*} {I : Finset α} {lab len : α → ℕ} (hinj : Set.InjOn lab I)
    (hpred : ∀ b ∈ I, ∃ a ∈ I, len a = lab b) : I.val.map lab = I.val.map len := by
  classical
  have h1 : I.image lab ⊆ I.image len := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a, ha, h⟩ := hpred b hb
    exact Finset.mem_image.2 ⟨a, ha, h⟩
  have hcl : (I.image lab).card = I.card := Finset.card_image_of_injOn hinj
  have hle : (I.image len).card ≤ I.card := Finset.card_image_le
  have heq : I.image lab = I.image len := Finset.eq_of_subset_of_card_le h1 (by omega)
  have hinj2 : Set.InjOn len I := Finset.card_image_iff.1 (by rw [← heq, hcl])
  rw [← Finset.image_val_of_injOn hinj, ← Finset.image_val_of_injOn hinj2, heq]

/-- Reflection of residues: `(H - y) % L = (L - y % L) % L` when `L ∣ H`. -/
theorem sub_mod_refl {L H y : ℕ} (hL : 0 < L) (hH : L ∣ H) (hy : y ≤ H) :
    (H - y) % L = (L - y % L) % L := by
  obtain ⟨a, rfl⟩ := hH
  have h1 := Nat.div_add_mod y L
  have h2 := Nat.mod_lt y hL
  set q := y / L
  set ρ := y % L
  rcases Nat.eq_zero_or_pos ρ with h0 | h0
  · have : L * a - y = L * (a - q) := by rw [Nat.mul_sub]; omega
    rw [this, h0, Nat.sub_zero, Nat.mul_mod_right, Nat.mod_self]
  · have hqa : q + 1 ≤ a := by
      by_contra hc
      have : a ≤ q := by omega
      have := Nat.mul_le_mul_left L this
      omega
    have : L * a - y = (L - ρ) + L * (a - q - 1) := by
      have e : L * (a - q - 1) = L * a - L * q - L := by rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      have := Nat.mul_le_mul_left L hqa
      rw [Nat.mul_succ] at this
      omega
    rw [this, Nat.add_mul_mod_self_left]

theorem mul_div_le_of_dvd {L x B : ℕ} (hx : L ∣ x) (h : x ≤ B) : x ≤ L * (B / L) := by
  obtain ⟨a, rfl⟩ := hx
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · simp [h0]
  · have : a ≤ B / L := (Nat.le_div_iff_mul_le h0).2 (by rw [mul_comm]; exact h)
    exact Nat.mul_le_mul_left L this

theorem divmod_J {J g i : ℕ} (hi : i < J) : (J * g + i) / J = g ∧ (J * g + i) % J = i := by
  have hJ : 0 < J := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hi, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

open LargeTrees.BoundedSkeleton

theorem sig_eq {a b a' b' : ℕ} (h1 : a = a') (h2 : b = b') : (⟨a, b⟩ : Σ _ : ℕ, ℕ) = ⟨a', b'⟩ := by
  subst h1; subst h2; rfl

theorem two_lt_of_even {n i : ℕ} (hn : Even n) (hi : i < n) : i / 2 < n / 2 := by
  obtain ⟨m, rfl⟩ := hn; omega

set_option maxHeartbeats 4000000 in
/-- **Realization.** Bases `X` for the groups (from `pack`) give the labelling of all slots: the gadget
of a group with high site `h`, low sites `p₁, …, p_j` and `x_i = X + p₁ + … + p_i` puts `x_i, h - x_{i-1}`
at `p_i` and `x_0, h - x_j` at `h`. Pairs are enumerated through their codes `site * M + t`. -/
theorem realize {L P B J M U : ℕ} (Fs O lows highs LC HC : Finset ℕ) (c v δ X : ℕ → ℕ)
    (hL : 0 < L) (hJ : 1 ≤ J) (hB : 1 ≤ B)
    (hsymm : ∀ r ∈ Fs, (L - r) % L ∈ Fs)
    (hdisj : Disjoint lows highs) (heven : ∀ s ∈ lows ∪ highs, Even (c s))
    (hM : ∀ s ∈ lows ∪ highs, c s / 2 < M) (hhigh : ∀ h ∈ highs, h ≤ P + B)
    (hBd : L ∣ B) (hPd : L ∣ P) (hvd : ∀ k, L ∣ v k) (hδd : ∀ g, L ∣ δ g)
    (hLC : LC = codes lows id (fun s => c s / 2) M)
    (hHC : HC = codes highs (fun s => P + B - s) (fun s => c s / 2) M)
    (hv : ∀ k < LC.card, v k = enc LC k / M) (hδ : ∀ g < HC.card, δ g = enc HC g / M)
    (hNL : LC.card ≤ J * HC.card) (hU : 2 * (U + B) ≤ P)
    (hXr : ∀ g < HC.card, X g % L ∈ Fs) (hX2 : ∀ g < HC.card, 2 * B ≤ X g)
    (hXb : ∀ g < HC.card, ∀ i ≤ jj J LC.card g, X g + sig J v g i < U ∧ X g + sig J v g i + δ g < U + 2 * B ∧
      X g + sig J v g i ∉ O.filter (fun x => x % L ∈ Fs) ∧
      P + B - (X g + sig J v g i + δ g) ∉ O.filter (fun x => x % L ∈ Fs))
    (hinj1 : ∀ g < HC.card, ∀ g' < HC.card, ∀ i ≤ jj J LC.card g, ∀ i' ≤ jj J LC.card g',
      X g + sig J v g i = X g' + sig J v g' i' → g = g' ∧ i = i')
    (hinj2 : ∀ g < HC.card, ∀ g' < HC.card, ∀ i ≤ jj J LC.card g, ∀ i' ≤ jj J LC.card g',
      X g + sig J v g i + δ g = X g' + sig J v g' i' + δ g' → g = g' ∧ i = i') :
    ∃ lab : (Σ _ : ℕ, ℕ) → ℕ,
      Set.InjOn lab ((lows ∪ highs).sigma fun s => range (c s)) ∧
      (∀ a ∈ (lows ∪ highs).sigma (fun s => range (c s)),
        0 < lab a ∧ lab a < P ∧ lab a % L ∈ Fs ∧ lab a ∉ O) ∧
      ((lows ∪ highs).sigma fun s => range (c s)).val.map lab =
        ((lows ∪ highs).sigma fun s => range (c s)).val.map fun a => len s(lab a, a.1) := by
  classical
  set I := (lows ∪ highs).sigma fun s => range (c s) with hI
  set NL := LC.card with hNLdef
  set NH := HC.card with hNHdef
  have hMl : ∀ s ∈ lows, (fun s => c s / 2) s ≤ M := fun s hs => (hM s (Finset.mem_union_left _ hs)).le
  have hMh : ∀ s ∈ highs, (fun s => c s / 2) s ≤ M := fun s hs => (hM s (Finset.mem_union_right _ hs)).le
  have memLC : ∀ x, x ∈ LC ↔ ∃ s ∈ lows, id s = x / M ∧ x % M < c s / 2 := fun x => by
    rw [hLC]; exact mem_codes hMl
  have memHC : ∀ x, x ∈ HC ↔ ∃ h ∈ highs, P + B - h = x / M ∧ x % M < c h / 2 := fun x => by
    rw [hHC]; exact mem_codes hMh
  -- slots of roles
  obtain ⟨ls, hls⟩ : ∃ ls : ℕ → ℕ → (Σ _ : ℕ, ℕ), ∀ k b, ls k b = ⟨enc LC k / M, 2 * (enc LC k % M) + b⟩ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨hs, hhs⟩ : ∃ hs : ℕ → ℕ → (Σ _ : ℕ, ℕ),
      ∀ g b, hs g b = ⟨P + B - enc HC g / M, 2 * (enc HC g % M) + b⟩ := ⟨_, fun _ _ => rfl⟩
  -- labels
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ → ℕ, ∀ g i, y g i = X g + sig J v g i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ → ℕ, ∀ g i, z g i = P + B - (X g + sig J v g i + δ g) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Lab, hLab⟩ : ∃ Lab : ℕ → ℕ → ℕ → ℕ, ∀ τ g i, Lab τ g i = if τ = 0 then y g i else z g i :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨lab, hlab⟩ : ∃ lab : (Σ _ : ℕ, ℕ) → ℕ, ∀ a, lab a = if a.1 ∈ lows then
      Lab (a.2 % 2) (idx LC (a.1 * M + a.2 / 2) / J)
        (if a.2 % 2 = 0 then idx LC (a.1 * M + a.2 / 2) % J + 1 else idx LC (a.1 * M + a.2 / 2) % J)
      else Lab (a.2 % 2) (idx HC ((P + B - a.1) * M + a.2 / 2))
        (if a.2 % 2 = 0 then 0 else jj J NL (idx HC ((P + B - a.1) * M + a.2 / 2))) :=
    ⟨_, fun _ => rfl⟩
  -- role arithmetic
  have roleL : ∀ k < NL, k / J < NH ∧ k % J < jj J NL (k / J) := by
    intro k hk
    have h1 := Nat.div_add_mod k J
    have h2 := Nat.mod_lt k (show 0 < J by omega)
    refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; omega), ?_⟩
    unfold jj; omega
  -- the low slots
  have R1 : ∀ k < NL, ∀ b < 2, ls k b ∈ I ∧ (ls k b).1 = v k ∧
      lab (ls k b) = Lab b (k / J) (if b = 0 then k % J + 1 else k % J) := by
    intro k hk b hb
    obtain ⟨s, hsl, hsM, ht⟩ := (memLC _).1 (enc_mem hk)
    simp only [id] at hsM
    have hev := heven s (Finset.mem_union_left _ hsl)
    rw [hls]
    refine ⟨?_, (hv k hk).symm, ?_⟩
    · rw [hI, Finset.mem_sigma, Finset.mem_range]
      dsimp only
      rw [← hsM]
      refine ⟨Finset.mem_union_left _ hsl, ?_⟩
      obtain ⟨n, hn⟩ := hev
      omega
    · rw [hlab]
      simp only
      rw [if_pos (hsM ▸ hsl)]
      have e1 : (2 * (enc LC k % M) + b) / 2 = enc LC k % M := by omega
      have e2 : (2 * (enc LC k % M) + b) % 2 = b := by omega
      rw [e1, e2, Nat.div_add_mod' (enc LC k) M, idx_enc hk]
  -- the high slots
  have R2 : ∀ g < NH, ∀ b < 2, hs g b ∈ I ∧ (hs g b).1 = P + B - δ g ∧
      lab (hs g b) = Lab b g (if b = 0 then 0 else jj J NL g) := by
    intro g hg b hb
    obtain ⟨h, hh, hhM, ht⟩ := (memHC _).1 (enc_mem hg)
    have hle := hhigh h hh
    have hev := heven h (Finset.mem_union_right _ hh)
    have hsite : P + B - enc HC g / M = h := by omega
    rw [hhs]
    refine ⟨?_, by rw [hδ g hg], ?_⟩
    · rw [hI, Finset.mem_sigma, Finset.mem_range]
      simp only
      rw [hsite]
      refine ⟨Finset.mem_union_right _ hh, ?_⟩
      obtain ⟨n, hn⟩ := hev
      omega
    · rw [hlab]
      simp only
      rw [hsite, if_neg (Finset.disjoint_right.1 hdisj hh)]
      have e1 : (2 * (enc HC g % M) + b) / 2 = enc HC g % M := by omega
      have e2 : (2 * (enc HC g % M) + b) % 2 = b := by omega
      rw [e1, e2, hhM, Nat.div_add_mod' (enc HC g) M, idx_enc hg]
  -- every slot is a role slot
  have R3 : ∀ a ∈ I, (∃ k < NL, ∃ b < 2, a = ls k b) ∨ (∃ g < NH, ∃ b < 2, a = hs g b) := by
    rintro ⟨s, i⟩ ha
    rw [hI, Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨hs', hi⟩ := ha
    have hev := heven s hs'
    have hi2 := two_lt_of_even hev hi
    have hiM : i / 2 < M := lt_trans hi2 (hM s hs')
    by_cases hsl : s ∈ lows
    · left
      have hx : s * M + i / 2 ∈ LC := (memLC _).2 ⟨s, hsl, (code_div hiM).1.symm, by
        rw [(code_div hiM).2]; exact hi2⟩
      refine ⟨idx LC (s * M + i / 2), idx_lt hx, i % 2, Nat.mod_lt _ (by omega), ?_⟩
      rw [hls, enc_idx hx, (code_div hiM).1, (code_div hiM).2]
      exact sig_eq rfl (by omega)
    · right
      have hsh : s ∈ highs := by
        rcases Finset.mem_union.1 hs' with h | h
        · exact absurd h hsl
        · exact h
      have hle := hhigh s hsh
      have hx : (P + B - s) * M + i / 2 ∈ HC := (memHC _).2 ⟨s, hsh, (code_div hiM).1.symm, by
        rw [(code_div hiM).2]; exact hi2⟩
      refine ⟨idx HC ((P + B - s) * M + i / 2), idx_lt hx, i % 2, Nat.mod_lt _ (by omega), ?_⟩
      rw [hhs, enc_idx hx, (code_div hiM).1, (code_div hiM).2]
      exact sig_eq (by omega) (by omega)
  -- facts on the labels
  have Yle : ∀ g < NH, ∀ i ≤ jj J NL g, X g + sig J v g i + δ g < U + 2 * B :=
    fun g hg i hi => (hXb g hg i hi).2.1
  have yz : ∀ g < NH, ∀ i ≤ jj J NL g, 0 < y g i ∧ y g i < U ∧ y g i % L ∈ Fs ∧ y g i ∉ O ∧
      U < z g i ∧ z g i < P ∧ z g i % L ∈ Fs ∧ z g i ∉ O := by
    intro g hg i hi
    obtain ⟨h1, h2, h3, h4⟩ := hXb g hg i hi
    have h5 := hX2 g hg
    have hres : y g i % L = X g % L := by
      obtain ⟨q, hq⟩ := sig_dvd (J := J) hvd g i
      rw [hy, hq, Nat.add_mul_mod_self_left]
    have hyF : y g i % L ∈ Fs := hres ▸ hXr g hg
    have hzeq : z g i = (P + B - δ g) - y g i := by rw [hz, hy]; omega
    have hzF : z g i % L ∈ Fs := by
      rw [hzeq, sub_mod_refl hL (Nat.dvd_sub (dvd_add hPd hBd) (hδd g)) (by rw [hy]; omega)]
      exact hsymm _ hyF
    refine ⟨by rw [hy]; omega, by rw [hy]; omega, hyF, fun hO => h3 ?_, by rw [hz]; omega,
      by rw [hz]; omega, hzF, fun hO => h4 ?_⟩
    · rw [← hy]; exact Finset.mem_filter.2 ⟨hO, hyF⟩
    · rw [← hz]; exact Finset.mem_filter.2 ⟨hO, hzF⟩
  have LabInj : ∀ τ < 2, ∀ τ' < 2, ∀ g < NH, ∀ g' < NH, ∀ i ≤ jj J NL g, ∀ i' ≤ jj J NL g',
      Lab τ g i = Lab τ' g' i' → τ = τ' ∧ g = g' ∧ i = i' := by
    intro τ hτ τ' hτ' g hg g' hg' i hi i' hi' h
    have a := yz g hg i hi
    have a' := yz g' hg' i' hi'
    rw [hLab, hLab] at h
    rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl <;> rcases (by omega : τ' = 0 ∨ τ' = 1) with rfl | rfl
    · simp only [if_true] at h
      rw [hy, hy] at h
      exact ⟨rfl, hinj1 g hg g' hg' i hi i' hi' h⟩
    · simp only [if_true, one_ne_zero, if_false] at h; omega
    · simp only [if_true, one_ne_zero, if_false] at h; omega
    · simp only [one_ne_zero, if_false] at h
      have b1 := Yle g hg i hi
      have b2 := Yle g' hg' i' hi'
      rw [hz, hz] at h
      exact ⟨rfl, hinj2 g hg g' hg' i hi i' hi' (by omega)⟩
  -- properties of every label
  have labF : ∀ a ∈ I, ∃ τ < 2, ∃ g < NH, ∃ i ≤ jj J NL g, lab a = Lab τ g i := by
    intro a ha
    rcases R3 a ha with ⟨k, hk, b, hb, rfl⟩ | ⟨g, hg, b, hb, rfl⟩
    · obtain ⟨g1, g2⟩ := roleL k hk
      refine ⟨b, hb, k / J, g1, _, ?_, (R1 k hk b hb).2.2⟩
      split_ifs <;> omega
    · refine ⟨b, hb, g, hg, _, ?_, (R2 g hg b hb).2.2⟩
      split_ifs <;> omega
  have hinjLab : Set.InjOn lab I := by
    intro a ha a' ha' h
    rcases R3 a ha with ⟨k, hk, b, hb, rfl⟩ | ⟨g, hg, b, hb, rfl⟩ <;>
      rcases R3 a' ha' with ⟨k', hk', b', hb', rfl⟩ | ⟨g', hg', b', hb', rfl⟩
    · rw [(R1 k hk b hb).2.2, (R1 k' hk' b' hb').2.2] at h
      obtain ⟨g1, g2⟩ := roleL k hk
      obtain ⟨g1', g2'⟩ := roleL k' hk'
      obtain ⟨e1, e2, e3⟩ := LabInj b hb b' hb' _ g1 _ g1' _ (by split_ifs <;> omega) _
        (by split_ifs <;> omega) h
      subst e1
      have : k % J = k' % J := by split_ifs at e3 <;> omega
      have hk'' : k = k' := by
        rw [← Nat.div_add_mod k J, ← Nat.div_add_mod k' J, e2, this]
      rw [hk'']
    · rw [(R1 k hk b hb).2.2, (R2 g' hg' b' hb').2.2] at h
      obtain ⟨g1, g2⟩ := roleL k hk
      obtain ⟨e1, e2, e3⟩ := LabInj b hb b' hb' _ g1 _ hg' _ (by split_ifs <;> omega) _
        (by split_ifs <;> omega) h
      subst e1; subst e2
      exfalso
      split_ifs at e3; omega
    · rw [(R2 g hg b hb).2.2, (R1 k' hk' b' hb').2.2] at h
      obtain ⟨g1, g2⟩ := roleL k' hk'
      obtain ⟨e1, e2, e3⟩ := LabInj b hb b' hb' _ hg _ g1 _ (by split_ifs <;> omega) _
        (by split_ifs <;> omega) h
      subst e1; subst e2
      exfalso
      split_ifs at e3; omega
    · rw [(R2 g hg b hb).2.2, (R2 g' hg' b' hb').2.2] at h
      obtain ⟨e1, e2, -⟩ := LabInj b hb b' hb' _ hg _ hg' _ (by split_ifs <;> omega) _
        (by split_ifs <;> omega) h
      rw [e1, e2]
  -- the four gadget identities
  have Q1 : ∀ g < NH, ∀ i, i + 1 ≤ jj J NL g → len s(y g (i + 1), v (J * g + i)) = y g i := by
    intro g hg i hi
    rw [len_mk, hy, hy, sig_succ]; omega
  have Q2 : ∀ g < NH, ∀ i, i + 1 ≤ jj J NL g → len s(z g i, v (J * g + i)) = z g (i + 1) := by
    intro g hg i hi
    have := Yle g hg (i + 1) hi
    rw [sig_succ] at this
    rw [len_mk, hz, hz, sig_succ]; omega
  have Q3 : ∀ g < NH, ∀ i ≤ jj J NL g, len s(z g i, P + B - δ g) = y g i := by
    intro g hg i hi
    have := Yle g hg i hi
    rw [len_mk, hz, hy]; omega
  have Q4 : ∀ g < NH, len s(y g 0, P + B - δ g) = z g 0 := by
    intro g hg
    have := Yle g hg 0 (Nat.zero_le _)
    rw [sig_zero] at this
    rw [len_mk, hz, hy, sig_zero]; omega
  have L0 : ∀ g i, Lab 0 g i = y g i := fun g i => by rw [hLab, if_pos rfl]
  have L1 : ∀ g i, Lab 1 g i = z g i := fun g i => by rw [hLab, if_neg one_ne_zero]
  have J0 : 0 < J := by omega
  refine ⟨lab, hinjLab, ?_, map_eq_of_pred hinjLab ?_⟩
  · -- labels are eligible and free
    intro a ha
    obtain ⟨τ, hτ, g, hg, i, hi, he⟩ := labF a ha
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := yz g hg i hi
    rw [he, hLab]
    split_ifs
    · exact ⟨a1, by omega, a3, a4⟩
    · exact ⟨by omega, a6, a7, a8⟩
  · -- every label is the length of some slot
    intro b' hb'
    rcases R3 b' hb' with ⟨k, hk, b, hb, rfl⟩ | ⟨g, hg, b, hb, rfl⟩
    · obtain ⟨g1, g2⟩ := roleL k hk
      have hkd : k = J * (k / J) + k % J := (Nat.div_add_mod k J).symm
      have hjJ := jj_le J NL (k / J)
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · rw [(R1 k hk 0 (by omega)).2.2, if_pos rfl, L0]
        by_cases hr : k % J + 1 < jj J NL (k / J)
        · have hk1 : k + 1 < NL := by unfold jj at hr; omega
          have dm := divmod_J (J := J) (g := k / J) (i := k % J + 1) (by omega)
          rw [show J * (k / J) + (k % J + 1) = k + 1 by omega] at dm
          obtain ⟨m1, m2, m3⟩ := R1 (k + 1) hk1 0 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_pos rfl, L0, dm.1, dm.2, show k + 1 = J * (k / J) + (k % J + 1) by omega]
          exact Q1 _ g1 _ (by omega)
        · obtain ⟨m1, m2, m3⟩ := R2 (k / J) g1 1 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_neg one_ne_zero, L1, show k % J + 1 = jj J NL (k / J) by omega]
          exact Q3 _ g1 _ le_rfl
      · rw [(R1 k hk 1 (by omega)).2.2, if_neg one_ne_zero, L1]
        by_cases hr : 1 ≤ k % J
        · have dm := divmod_J (J := J) (g := k / J) (i := k % J - 1) (by omega)
          rw [show J * (k / J) + (k % J - 1) = k - 1 by omega] at dm
          obtain ⟨m1, m2, m3⟩ := R1 (k - 1) (by omega) 1 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_neg one_ne_zero, L1, dm.1, dm.2, show k - 1 = J * (k / J) + (k % J - 1) by omega]
          rw [show k % J = k % J - 1 + 1 by omega]
          exact Q2 _ g1 _ (by omega)
        · obtain ⟨m1, m2, m3⟩ := R2 (k / J) g1 0 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_pos rfl, L0, show k % J = 0 by omega]
          exact Q4 _ g1
    · have hjJ := jj_le J NL g
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · rw [(R2 g hg 0 (by omega)).2.2, if_pos rfl, L0]
        by_cases hj : 1 ≤ jj J NL g
        · have dm := divmod_J (J := J) (g := g) (i := 0) J0
          rw [add_zero] at dm
          obtain ⟨m1, m2, m3⟩ := R1 (J * g) (by unfold jj at hj; omega) 0 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_pos rfl, L0, dm.1, dm.2, show J * g = J * g + 0 by omega]
          exact Q1 _ hg _ (by omega)
        · obtain ⟨m1, m2, m3⟩ := R2 g hg 1 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_neg one_ne_zero, L1, show jj J NL g = 0 by omega]
          exact Q3 _ hg _ (Nat.zero_le _)
      · rw [(R2 g hg 1 (by omega)).2.2, if_neg one_ne_zero, L1]
        by_cases hj : 1 ≤ jj J NL g
        · have dm := divmod_J (J := J) (g := g) (i := jj J NL g - 1) (by omega)
          obtain ⟨m1, m2, m3⟩ := R1 (J * g + (jj J NL g - 1)) (by unfold jj at hj ⊢; omega) 1 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_neg one_ne_zero, L1, dm.1, dm.2]
          rw [show jj J NL g = jj J NL g - 1 + 1 by omega]
          exact Q2 _ hg _ (by omega)
        · obtain ⟨m1, m2, m3⟩ := R2 g hg 0 (by omega)
          refine ⟨_, m1, ?_⟩
          rw [m2, m3, if_pos rfl, L0, show jj J NL g = 0 by omega]
          exact Q4 _ hg

set_option maxHeartbeats 2000000 in
/-- **Ordered packing** (`density/degree.tex`, lines 6-20), with slack `20 K^3 (B + S + L)`, `K = J + 1`.

Sites are positive multiples of `L`: low sites `p ≤ B`, high sites `h` with `|P - h| ≤ B`; demands `c` are even.
`I` lists the slots `⟨s, i⟩`, `i < c s`. With at most `J` low pairs per high pair on average and
`|Fs| (P / L) ≥ D' + 20 K^3 (B + S + L)`, all slots get distinct labels in `(0, P)` with residues in `Fs`,
avoiding `O`, and the labels equal the lengths `|label - site|` as multisets. -/
theorem ordered_packing {L P B S J : ℕ} (Fs O lows highs : Finset ℕ) (c : ℕ → ℕ)
    (hL : 1 ≤ L) (hLP : L ∣ P) (hB : L ≤ B) (hJ : 1 ≤ J)
    (hFs : ∀ r ∈ Fs, r < L) (hsymm : ∀ r ∈ Fs, (L - r) % L ∈ Fs)
    (hO : (O.filter fun x => x % L ∈ Fs).card ≤ S)
    (hdisj : Disjoint lows highs)
    (hsite : ∀ s ∈ lows ∪ highs, 0 < s ∧ L ∣ s)
    (hlow : ∀ p ∈ lows, p ≤ B)
    (hhigh : ∀ h ∈ highs, P ≤ h + B ∧ h ≤ P + B)
    (heven : ∀ s ∈ lows ∪ highs, Even (c s))
    (havg : ∑ p ∈ lows, c p / 2 ≤ J * ∑ h ∈ highs, c h / 2)
    (hslack : (∑ s ∈ lows ∪ highs, c s) + 20 * (J + 1) ^ 3 * (B + S + L) ≤ Fs.card * (P / L)) :
    ∃ lab : (Σ _ : ℕ, ℕ) → ℕ,
      Set.InjOn lab ((lows ∪ highs).sigma fun s => range (c s)) ∧
      (∀ a ∈ (lows ∪ highs).sigma (fun s => range (c s)),
        0 < lab a ∧ lab a < P ∧ lab a % L ∈ Fs ∧ lab a ∉ O) ∧
      ((lows ∪ highs).sigma fun s => range (c s)).val.map lab =
        ((lows ∪ highs).sigma fun s => range (c s)).val.map fun a => len s(lab a, a.1) := by
  classical
  have hL0 : 0 < L := hL
  have hFL : Fs.card ≤ L := by
    have : Fs ⊆ range L := fun r hr => Finset.mem_range.2 (hFs r hr)
    simpa using Finset.card_le_card this
  have hF : 0 < Fs.card := by
    rcases Nat.eq_zero_or_pos Fs.card with h | h
    · rw [h, zero_mul] at hslack
      have : 0 < 20 * (J + 1) ^ 3 * (B + S + L) := by positivity
      omega
    · exact h
  -- `B` rounded down to a multiple of `L`
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = L * (B / L) := ⟨_, rfl⟩
  have hB₀d : L ∣ B₀ := hB₀ ▸ dvd_mul_right L _
  have hB₀B : B₀ ≤ B := hB₀ ▸ Nat.mul_div_le B L
  have hLB₀ : L ≤ B₀ := hB₀ ▸ mul_div_le_of_dvd (dvd_refl L) hB
  have hlow0 : ∀ p ∈ lows, L ≤ p ∧ p ≤ B₀ ∧ L ∣ p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hsite p (Finset.mem_union_left _ hp)
    exact ⟨Nat.le_of_dvd h1 h2, hB₀ ▸ mul_div_le_of_dvd h2 (hlow p hp), h2⟩
  have hhigh0 : ∀ h ∈ highs, P ≤ h + B₀ ∧ h ≤ P + B₀ ∧ L ∣ h := by
    intro h hh
    obtain ⟨-, h2⟩ := hsite h (Finset.mem_union_right _ hh)
    obtain ⟨e1, e2⟩ := hhigh h hh
    refine ⟨?_, ?_, h2⟩
    · have := mul_div_le_of_dvd (Nat.dvd_sub hLP h2) (show P - h ≤ B by omega)
      rw [← hB₀] at this; omega
    · have := mul_div_le_of_dvd (Nat.dvd_sub h2 hLP) (show h - P ≤ B by omega)
      rw [← hB₀] at this; omega
  -- pair codes, sorted
  obtain ⟨M, hMdef⟩ : ∃ M, M = (∑ s ∈ lows ∪ highs, c s) + 1 := ⟨_, rfl⟩
  have hM : ∀ s ∈ lows ∪ highs, c s / 2 < M := by
    intro s hs
    have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hs
    omega
  have hMl : ∀ s ∈ lows, (fun s => c s / 2) s ≤ M := fun s hs => (hM s (Finset.mem_union_left _ hs)).le
  have hMh : ∀ s ∈ highs, (fun s => c s / 2) s ≤ M := fun s hs => (hM s (Finset.mem_union_right _ hs)).le
  set LC := codes lows id (fun s => c s / 2) M with hLC
  set HC := codes highs (fun s => P + B₀ - s) (fun s => c s / 2) M with hHC
  have cLC : LC.card = ∑ p ∈ lows, c p / 2 := card_codes (fun a _ b _ h => h) hMl
  have cHC : HC.card = ∑ h ∈ highs, c h / 2 := card_codes (fun a ha b hb h => by
      have h' : P + B₀ - a = P + B₀ - b := h; have := (hhigh0 a ha).2.1; have := (hhigh0 b hb).2.1; omega) hMh
  have memLC : ∀ x, x ∈ LC ↔ ∃ s ∈ lows, id s = x / M ∧ x % M < c s / 2 := fun x => mem_codes hMl
  have memHC : ∀ x, x ∈ HC ↔ ∃ h ∈ highs, P + B₀ - h = x / M ∧ x % M < c h / 2 :=
    fun x => mem_codes hMh
  -- low entries and shifts, sorted, with sentinels
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, ∀ k, v k = if k < LC.card then enc LC k / M else B₀ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, ∀ g, δ g = if g < HC.card then enc HC g / M else 2 * B₀ :=
    ⟨_, fun _ => rfl⟩
  have vsite : ∀ k < LC.card, v k ∈ lows := by
    intro k hk
    obtain ⟨s, hs, hsM, -⟩ := (memLC _).1 (enc_mem hk)
    rw [hv, if_pos hk, ← hsM]; exact hs
  have δsite : ∀ g < HC.card, ∃ h ∈ highs, δ g = P + B₀ - h := by
    intro g hg
    obtain ⟨h, hh, hhM, -⟩ := (memHC _).1 (enc_mem hg)
    exact ⟨h, hh, by rw [hδ, if_pos hg, hhM]⟩
  have hvL : ∀ k, L ≤ v k := fun k => by
    by_cases hk : k < LC.card
    · exact (hlow0 _ (vsite k hk)).1
    · rw [hv, if_neg hk]; exact hLB₀
  have hvB : ∀ k, v k ≤ B₀ := fun k => by
    by_cases hk : k < LC.card
    · exact (hlow0 _ (vsite k hk)).2.1
    · rw [hv, if_neg hk]
  have hvd : ∀ k, L ∣ v k := fun k => by
    by_cases hk : k < LC.card
    · exact (hlow0 _ (vsite k hk)).2.2
    · rw [hv, if_neg hk]; exact hB₀d
  have hvm : Monotone v := by
    intro k k' hkk'
    by_cases hk' : k' < LC.card
    · rw [hv, hv, if_pos (lt_of_le_of_lt hkk' hk'), if_pos hk']
      exact Nat.div_le_div_right (enc_mono hkk' hk')
    · rw [hv k', if_neg hk']; exact hvB k
  have hδB : ∀ g, δ g ≤ 2 * B₀ := fun g => by
    by_cases hg : g < HC.card
    · obtain ⟨h, hh, e⟩ := δsite g hg; have := hhigh0 h hh; omega
    · rw [hδ, if_neg hg]
  have hδd : ∀ g, L ∣ δ g := fun g => by
    by_cases hg : g < HC.card
    · obtain ⟨h, hh, e⟩ := δsite g hg
      rw [e]; exact Nat.dvd_sub (dvd_add hLP hB₀d) (hhigh0 h hh).2.2
    · rw [hδ, if_neg hg]; exact dvd_mul_of_dvd_right hB₀d 2
  have hδm : Monotone δ := by
    intro g g' hgg'
    by_cases hg' : g' < HC.card
    · rw [hδ, hδ, if_pos (lt_of_le_of_lt hgg' hg'), if_pos hg']
      exact Nat.div_le_div_right (enc_mono hgg' hg')
    · rw [hδ g', if_neg hg']; exact hδB g
  -- residues, enumerated
  have hrF : ∀ i < Fs.card, enc Fs i ∈ Fs := fun i hi => enc_mem hi
  have hrL : ∀ i < Fs.card, enc Fs i < L := fun i hi => hFs _ (hrF i hi)
  have hrinj : ∀ i < Fs.card, ∀ i' < Fs.card, enc Fs i = enc Fs i' → i = i' :=
    fun i hi i' hi' h => enc_inj hi hi' h
  -- demand and slack
  have hD : ∑ s ∈ lows ∪ highs, c s = 2 * LC.card + 2 * HC.card := by
    rw [Finset.sum_union hdisj, cLC, cHC, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun s hs => ?_
    · obtain ⟨n, hn⟩ := heven s (Finset.mem_union_left _ hs); omega
    · obtain ⟨n, hn⟩ := heven s (Finset.mem_union_right _ hs); omega
  have hNL : LC.card ≤ J * HC.card := by rw [cLC, cHC]; exact havg
  have hP : L * (2 * LC.card + 2 * HC.card + 20 * (J + 1) ^ 3 * (B₀ + S + L)) ≤ Fs.card * P := by
    have e1 : Fs.card * P = L * (Fs.card * (P / L)) := by rw [mul_left_comm, Nat.mul_div_cancel' hLP]
    rw [e1]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left (20 * (J + 1) ^ 3) (show B₀ + S + L ≤ B + S + L by omega)
    omega
  obtain ⟨X, U, hU, hXg, hinj1, hinj2⟩ := pack (O.filter fun x => x % L ∈ Fs) hL0 hF hFL hrL hrinj hJ
    hLB₀ hB₀d hvm hvL hvB hvd hδm hδB hδd hNL hO hP
  exact realize Fs O lows highs LC HC c v δ X hL0 hJ (by omega) hsymm hdisj heven hM
    (fun h hh => (hhigh0 h hh).2.1) hB₀d hLP hvd hδd rfl rfl
    (fun k hk => by rw [hv, if_pos hk]) (fun g hg => by rw [hδ, if_pos hg]) hNL hU
    (fun g hg => by obtain ⟨i, hi, e⟩ := (hXg g hg).1; rw [e]; exact hrF i hi)
    (fun g hg => (hXg g hg).2.1) (fun g hg i hi => (hXg g hg).2.2 i hi) hinj1 hinj2

end LargeTrees.ManyLeaves.Packing
