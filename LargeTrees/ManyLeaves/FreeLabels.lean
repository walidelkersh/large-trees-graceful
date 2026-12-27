import LargeTrees.ManyLeaves.SignedFrom
import LargeTrees.ManyLeaves.SiteChildren

/-!
# Class 2, large sites: labels of the ordinary vertices

**`free_labels`**: the sites `X` are taken out, their children and the tag hang on the root. The children of the sites get labels in
an interval that no other label meets, the tag gets the prescribed small label `t`. Two runs of `exists_scons_from`: first
everything outside the subtree of the tag (multiples of 3), then that subtree, which avoids the labels of the first run and the
length of the edge above the tag.
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

theorem SCons.congr {C : Finset V} {z : V} {p p' : V → V} {g : V → ℤ} (h : SCons C z p g) (e : ∀ v ∈ C, v ≠ z → p' v = p v) :
    SCons C z p' g :=
  ⟨h.root, h.zero, h.ne, h.inj, h.bal.trans (Multiset.map_congr rfl fun v hv => by
    rw [e v (mem_of_mem_erase (mem_def.2 hv)) (ne_of_mem_erase (mem_def.2 hv))])⟩

/-- Two signed labellings which share only the root. -/
theorem SCons.glue {C₁ U : Finset V} {z : V} {p : V → V} {g₁ g₂ : V → ℤ} (h1 : SCons C₁ z p g₁) (h2 : SCons (insert z U) z p g₂)
    (hd : Disjoint C₁ U) (c1 : ∀ v ∈ C₁, v ≠ z → p v ∈ C₁) (c2 : ∀ v ∈ U, p v ∈ insert z U)
    (hs : ∀ v ∈ C₁, ∀ w ∈ U, |g₁ v| ≠ |g₂ w|) : SCons (C₁ ∪ U) z p fun v => if v ∈ U then g₂ v else g₁ v := by
  have n1 : ∀ v ∈ C₁, v ∉ U := fun v hv hv' => disjoint_left.1 hd hv hv'
  have hzU : z ∉ U := n1 z h1.root
  have hz' : ∀ v ∈ insert z U, (if v ∈ U then g₂ v else g₁ v) = g₂ v := fun v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · rw [if_neg hzU, h1.zero, h2.zero]
    · rw [if_pos hv]
  refine ⟨mem_union_left _ h1.root, by rw [if_neg hzU, h1.zero], fun v hv hvz => ?_, fun v hv w hw e => ?_, ?_⟩
  · rcases mem_union.1 hv with hv | hv
    · rw [if_neg (n1 v hv)]; exact h1.ne v hv hvz
    · rw [if_pos hv]; exact h2.ne v (mem_insert_of_mem hv) hvz
  · simp only at e
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
    · rw [if_neg (n1 v hv), if_neg (n1 w hw)] at e; exact h1.inj v hv w hw e
    · rw [if_neg (n1 v hv), if_pos hw] at e; exact absurd e (hs v hv w hw)
    · rw [if_pos hv, if_neg (n1 w hw)] at e; exact absurd e.symm (hs w hw v hv)
    · rw [if_pos hv, if_pos hw] at e; exact h2.inj v (mem_insert_of_mem hv) w (mem_insert_of_mem hw) e
  · have e0 : (C₁ ∪ U).erase z = C₁.erase z ∪ U := by rw [erase_union_distrib, erase_eq_of_not_mem hzU]
    have hd' : Disjoint (C₁.erase z) U := disjoint_of_subset_left (erase_subset _ _) hd
    have b1 := h1.bal
    have b2 := h2.bal
    rw [erase_insert hzU, val_map_sum, val_map_sum] at b2
    rw [val_map_sum, val_map_sum] at b1
    rw [val_map_sum, val_map_sum, e0, sum_union hd', sum_union hd']
    refine congrArg₂ (· + ·) ((sum_congr rfl fun v hv => ?_).trans (b1.trans (sum_congr rfl fun v hv => ?_)))
      ((sum_congr rfl fun v hv => ?_).trans (b2.trans (sum_congr rfl fun v hv => ?_)))
    · rw [if_neg (n1 v (mem_of_mem_erase hv))]
    · rw [if_neg (n1 v (mem_of_mem_erase hv)), if_neg (n1 _ (c1 v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))]
    · rw [if_pos hv]
    · rw [if_pos hv, hz' _ (c2 v hv)]

set_option maxHeartbeats 1000000 in
theorem free_labels {C X Tg : Finset V} {z : V} {p : V → V} (hz : z ∈ C) (hzX : z ∉ X) (hin : ∀ v ∈ C, v ≠ z → p v ∈ C)
    (κ : V → ℕ) (hκ : Function.Injective κ) (hdec : ∀ v ∈ C, v ≠ z → κ (p v) < κ v) (hTg : ∀ m ∈ Tg, m ∈ C ∧ m ∉ X ∧ m ≠ z)
    (hT1 : ∀ m ∈ Tg, ∀ m' ∈ Tg, m = m') {B W T : ℕ} (hB : 0 < B) (hcop : Nat.Coprime 12 B) (DB : Finset (ZMod B)) (h0 : 0 ∈ DB)
    (h2 : ∀ x, 2 * x ∈ DB → x ∈ DB) (Yr : V → ZMod B) (hYr : ∀ s, Yr s ∈ DB) {b t : ℤ} (ht4 : 4 ∣ t) (ht3 : ¬ 3 ∣ t) (ht0 : 0 < t)
    (htb : 2 * t ≤ b) (htD : (t : ZMod B) ∈ DB) (hbT : b ≤ B * T) (hT : 4 * (C.card + W * (2 * X.card + 1)) ≤ T) :
    ∃ f : V → ℤ, SCons (C \ X) z (fun c => if c ∈ Tg ∨ p c ∈ X then z else p c) f ∧ (∀ m ∈ Tg, f m = t) ∧
      (∀ v ∈ C \ X, |f v| ≤ 14000 * (B * (B * T)) ∧ (f v : ZMod B) ∈ DB) ∧
      (∀ v ∈ C \ X, v ≠ z → v ∉ Tg → b < |f v| ∨ 2 * |f v| = t ∨ 4 * |f v| = t) ∧
      (∀ v ∈ C \ X, v ≠ z → v ∉ Tg → p v ∈ X → (12 * (B * T) : ℤ) ≤ f v ∧ f v < 15 * (B * T) ∧ (f v : ZMod B) = Yr (p v)) ∧
      (∀ v ∈ C \ X, v ≠ z → (v ∈ Tg ∨ p v ∉ X) → |f v| < 12 * (B * T) - 12 * (B * W) ∨ (15 * (B * T) + 12 * (B * W) : ℤ) < |f v|) ∧
      (∀ c ∈ C \ X, ∀ c' ∈ C \ X, c ≠ z → c' ≠ z → c ∉ Tg → c' ∉ Tg → p c ∈ X → p c' ∈ X → c ≠ c' →
        (p c ≠ p c' ∨ ∃ m ∈ X, p m = c') → (12 * (B * W) : ℤ) ≤ |f c - f c'|) ∧
      ∀ m ∈ Tg, p m ∉ X → p m ≠ z → b < |f (p m)| ∧ ∀ v ∈ C \ X, |f v| ≠ |f (p m) - t| := by
  classical
  -- numbers
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = B * T := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = B * W := ⟨_, rfl⟩
  have B1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have C1 : 1 ≤ C.card := card_pos.2 ⟨z, hz⟩
  have T1 : 4 * C.card ≤ T := by have := Nat.zero_le (W * (2 * X.card + 1)); omega
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have TN : (T : ℤ) ≤ N := by rw [hN]; nlinarith [Int.natCast_nonneg T]
  have MN : 4 * M ≤ N := by
    have : 4 * W ≤ T := le_trans (by nlinarith [Nat.zero_le (W * (2 * X.card))]) hT
    have : (4 * W : ℤ) ≤ T := by exact_mod_cast this
    rw [hM, hN]; nlinarith
  have N1 : 4 ≤ N := le_trans (by exact_mod_cast (by omega : 4 ≤ T)) TN
  rw [← hN] at hbT
  simp only [← hN, ← hM]
  -- the root has the smallest key
  have hκz : ∀ v ∈ C, v ≠ z → κ z < κ v := by
    have : ∀ k, ∀ v ∈ C, v ≠ z → κ v = k → κ z < κ v := fun k => by
      induction' k using Nat.strong_induction_on with k ih
      intro v hv hvz e
      have h1 := hdec v hv hvz
      by_cases h3 : p v = z
      · rwa [h3] at h1
      · exact (ih _ (e ▸ h1) _ (hin v hv hvz) h3 rfl).trans h1
    exact fun v hv hvz => this _ v hv hvz rfl
  -- the reduced parent
  obtain ⟨p', hp', hp'z⟩ : ∃ p' : V → V, (∀ v, v ≠ z → p' v = if v ∈ Tg ∨ p v ∈ X then z else p v) ∧ p' z = z :=
    ⟨fun v => if v = z then z else if v ∈ Tg ∨ p v ∈ X then z else p v, fun v hv => if_neg hv, if_pos rfl⟩
  have pC : ∀ v ∈ C \ X, v ≠ z → p' v ∈ C \ X := fun v hv hvz => by
    rw [hp' v hvz]
    split_ifs with h
    · exact mem_sdiff.2 ⟨hz, hzX⟩
    · exact mem_sdiff.2 ⟨hin v (mem_sdiff.1 hv).1 hvz, fun h' => h (Or.inr h')⟩
  have pκ : ∀ v ∈ C \ X, v ≠ z → κ (p' v) < κ v := fun v hv hvz => by
    rw [hp' v hvz]
    split_ifs
    · exact hκz v (mem_sdiff.1 hv).1 hvz
    · exact hdec v (mem_sdiff.1 hv).1 hvz
  -- the subtree of the tag
  obtain ⟨U, hU⟩ : ∃ U, U = (C \ X).filter fun v => ∃ k, p'^[k] v ∈ Tg := ⟨_, rfl⟩
  have mU : ∀ v, v ∈ U ↔ v ∈ C \ X ∧ ∃ k, p'^[k] v ∈ Tg := fun v => by rw [hU, mem_filter]
  have itz : ∀ k, p'^[k] z = z := fun k => Function.iterate_fixed hp'z k
  have zU : z ∉ U := fun h => by
    obtain ⟨-, k, hk⟩ := (mU z).1 h; rw [itz] at hk; exact (hTg z hk).2.2 rfl
  have tgU : Tg ⊆ U := fun m hm => (mU m).2 ⟨mem_sdiff.2 ⟨(hTg m hm).1, (hTg m hm).2.1⟩, 0, hm⟩
  have ptg : ∀ m ∈ Tg, p' m = z := fun m hm => by rw [hp' m (hTg m hm).2.2, if_pos (Or.inl hm)]
  have pU : ∀ v ∈ C \ X, v ≠ z → v ∉ Tg → (p' v ∈ U ↔ v ∈ U) := fun v hv hvz hvT => by
    rw [mU, mU]
    refine ⟨fun ⟨_, k, hk⟩ => ⟨hv, k + 1, hk⟩, fun ⟨_, k, hk⟩ => ⟨pC v hv hvz, ?_⟩⟩
    rcases k with - | k
    · exact absurd hk hvT
    · exact ⟨k, hk⟩
  have κU : ∀ m ∈ Tg, ∀ k, ∀ v ∈ C \ X, p'^[k] v = m → κ m ≤ κ v := fun m hm k => by
    induction k with
    | zero => intro v _ e; exact (congrArg κ e).ge
    | succ k ih =>
      intro v hv e
      by_cases hvz : v = z
      · rw [hvz, itz] at e; exact absurd e.symm (hTg m hm).2.2
      · exact (ih _ (pC v hv hvz) e).trans (pκ v hv hvz).le
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (C \ X) \ U := ⟨_, rfl⟩
  have m1 : ∀ v, v ∈ C₁ ↔ v ∈ C \ X ∧ v ∉ U := fun v => by rw [hC₁, mem_sdiff]
  have z1 : z ∈ C₁ := (m1 z).2 ⟨mem_sdiff.2 ⟨hz, hzX⟩, zU⟩
  have p1 : ∀ v ∈ C₁, v ≠ z → p' v ∈ C₁ := fun v hv hvz => by
    obtain ⟨h3, h4⟩ := (m1 v).1 hv
    exact (m1 _).2 ⟨pC v h3 hvz, fun h => h4 ((pU v h3 hvz fun h' => h4 (tgU h')).1 h)⟩
  have hUs : U ⊆ C \ X := fun v hv => ((mU v).1 hv).1
  have p2 : ∀ v ∈ U, p' v ∈ insert z U := fun v hv => by
    by_cases h : v ∈ Tg
    · rw [ptg v h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem ((pU v (hUs hv) (fun e => zU (e ▸ hv)) h).2 hv)
  have ptg1 : ∀ m ∈ Tg, p m ∉ X → p m ≠ z → p m ∈ C₁ := fun m hm hX _ => by
    have h3 := hTg m hm
    have h4 : p m ∈ C \ X := mem_sdiff.2 ⟨hin m h3.1 h3.2.2, hX⟩
    refine (m1 _).2 ⟨h4, fun h => ?_⟩
    obtain ⟨-, k, hk⟩ := (mU _).1 h
    have h5 := κU _ hk k _ h4 rfl
    rw [hT1 _ hk m hm] at h5
    exact absurd (hdec m h3.1 h3.2.2) (not_lt.2 h5)
  -- children of the sites
  obtain ⟨A, hA⟩ : ∃ A, A = (C \ X).filter fun c => c ≠ z ∧ c ∉ Tg ∧ p c ∈ X := ⟨_, rfl⟩
  have mA : ∀ c, c ∈ A ↔ c ∈ C \ X ∧ c ≠ z ∧ c ∉ Tg ∧ p c ∈ X := fun c => by rw [hA, mem_filter]
  have A1 : ∀ c ∈ A, c ∈ C₁ ∧ c ≠ z ∧ p' c = z := fun c hc => by
    obtain ⟨h3, h4, h5, h6⟩ := (mA c).1 hc
    have h7 : p' c = z := by rw [hp' c h4, if_pos (Or.inr h6)]
    exact ⟨(m1 c).2 ⟨h3, fun h => zU (h7 ▸ (pU c h3 h4 h5).2 h)⟩, h4, h7⟩
  obtain ⟨Pp, hPp⟩ : ∃ Pp, Pp = X.image p := ⟨_, rfl⟩
  obtain ⟨gr, hgr⟩ : ∃ gr : V → V, ∀ c, gr c = if c ∈ Pp then c else p c := ⟨_, fun _ => rfl⟩
  obtain ⟨f₀, k1, k2, k3⟩ := exists_group_labels A (X ∪ Pp) gr (fun c hc => by
      rw [hgr]; split_ifs with h
      · exact mem_union_right _ h
      · exact mem_union_left _ ((mA c).1 hc).2.2.2) κ hκ (m₁ := 3) (W := W) (T := T) (by norm_num) hB hcop
    (fun x => if x ∈ X then Yr x else Yr (p x))
  have cX : A.card + W * (X ∪ Pp).card ≤ C.card + W * (2 * X.card) := by
    refine Nat.add_le_add (card_le_card fun c hc => (mem_sdiff.1 ((mA c).1 hc).1).1) (Nat.mul_le_mul_left _ ?_)
    have := card_union_le X Pp
    have h3 : Pp.card ≤ X.card := by rw [hPp]; exact card_image_le
    omega
  have k1' : ∀ c ∈ A, (12 : ℤ) ∣ f₀ c ∧ (f₀ c : ZMod B) = Yr (p c) ∧ 12 * N ≤ f₀ c ∧ f₀ c < 15 * N := fun c hc => by
    obtain ⟨h3, h4, h5, h6⟩ := k1 c hc
    refine ⟨by simpa using h3, ?_, by rw [hN]; push_cast at h5; linarith, ?_⟩
    · rw [h4]; simp only [hgr]
      obtain ⟨h7, -, -, h8⟩ := (mA c).1 hc
      split_ifs with a b
      · exact absurd b (mem_sdiff.1 h7).2
      · rfl
      · rfl
    · refine h6.trans_le ?_
      have h7 : 4 * (A.card + W * (X ∪ Pp).card) ≤ T := by
        have : W * (2 * X.card) ≤ W * (2 * X.card + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        omega
      have h8 : (4 * (A.card + W * (X ∪ Pp).card) : ℤ) ≤ T := by exact_mod_cast h7
      have h9 := mul_le_mul_of_nonneg_left h8 (by linarith : (0 : ℤ) ≤ B)
      rw [hN]; push_cast; nlinarith
  -- first run
  obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = Icc (-b) b ∪ Icc (12 * N - 12 * M) (15 * N + 12 * M) := ⟨_, rfl⟩
  have b0 : 0 < b := by linarith
  have cRs : (Rs.card : ℤ) ≤ 13 * N := by
    have h3 := card_union_le (Icc (-b) b) (Icc (12 * N - 12 * M) (15 * N + 12 * M))
    rw [← hRs, Int.card_Icc, Int.card_Icc] at h3
    omega
  have dv : ∀ y : ℤ, (4 * (3 * B : ℕ) : ℤ) ∣ y → 4 ∣ y ∧ 3 ∣ y ∧ (y : ZMod B) = 0 := fun y ⟨k, hk⟩ =>
    ⟨⟨3 * B * k, by rw [hk]; push_cast; ring⟩, ⟨4 * B * k, by rw [hk]; push_cast; ring⟩, by rw [hk]; push_cast; simp⟩
  have s1 : C₁.card ≤ T := (card_le_card fun v hv => (mem_sdiff.1 ((m1 v).1 hv).1).1).trans (by omega)
  have bd1 : ((3 * B : ℕ) : ℤ) * (256 * (T + Rs.card) + 1032) ≤ 14000 * (B * N) := by
    have : (256 * (T + Rs.card) + 1032 : ℤ) ≤ 4616 * N := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℤ) ≤ 3 * B)
    push_cast; nlinarith
  obtain ⟨f₁, q1, q2, q3, q4⟩ := exists_scons_from z1 p1 κ hκ.injOn (fun v hv hvz => pκ v ((m1 v).1 hv).1 hvz)
    (Λ := 3 * B) (s := T) (by omega) s1 (fun _ => 0) (fun x => 3 ∣ x ∧ (x : ZMod B) ∈ DB) ⟨dvd_zero _, by simpa using h0⟩
    (fun q y ⟨c1, c2⟩ hy => by
      rw [sub_zero] at hy
      obtain ⟨d1, d2, d3⟩ := dv y hy
      refine ⟨d1, ⟨d2, by rw [d3]; exact h0⟩, ⟨dvd_sub c1 d2, ?_⟩, ⟨dvd_sub c1 (d2.mul_left _), ?_⟩⟩
      · rw [Int.cast_sub, d3, sub_zero]; exact c2
      · rw [Int.cast_sub, Int.cast_mul, d3, mul_zero, sub_zero]; exact c2)
    (fun x ⟨c1, c2⟩ => ⟨by omega, h2 _ (by push_cast at c2; exact c2)⟩) A ∅ Rs A1 (by simp) f₀ (by simp)
    (fun v hv => by
      obtain ⟨h3, h4, h5, h6⟩ := k1' v hv
      refine ⟨by linarith, fun _ => (by norm_num : (4 : ℤ) ∣ 12).trans h3, ?_, (by norm_num : (3 : ℤ) ∣ 12).trans h3, ?_⟩
      · rw [abs_of_nonneg (by linarith)]
        have h7 : (0 : ℤ) ≤ Rs.card := Int.natCast_nonneg _
        have h8 : 15 * N ≤ 3 * B * (256 * T) := by rw [hN]; nlinarith [Int.natCast_nonneg T]
        have h9 : (3 * B * (256 * T) : ℤ) ≤ 3 * B * (256 * (T + Rs.card) + 1032) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        push_cast; linarith
      · rw [h4]; exact hYr _)
    (fun v hv _ r hr => by
      obtain ⟨-, -, h5, h6⟩ := k1' v hv
      rw [abs_of_nonneg (by linarith)]
      rw [hRs, mem_union, mem_Icc, mem_Icc] at hr
      rcases abs_cases r with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega)
    (fun v hv w hw hvw _ i j => by
      obtain ⟨-, -, h5, h6⟩ := k1' v hv
      obtain ⟨-, -, h5', h6'⟩ := k1' w hw
      have h7 : f₀ v ≠ f₀ w := fun e => hvw (k2 hv hw e)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      fin_cases i <;> fin_cases j <;> simp <;> omega)
  have b1 : ∀ v ∈ C₁, v ≠ z → b < |f₁ v| := fun v hv hvz => by
    by_cases hvA : v ∈ A
    · rw [q2 v hvA]
      have := (k1' v hvA).2.2.1
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · by_contra h
      exact q4 v hv hvz hvA |f₁ v| (by rw [hRs]; exact mem_union_left _ (mem_Icc.2 ⟨by linarith [abs_nonneg (f₁ v)], not_lt.1 h⟩))
        (abs_abs _).symm
  -- second run
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ = (Rs.filter fun r => 2 * |r| ≠ t ∧ 4 * |r| ≠ t) ∪ (C₁.erase z).image f₁ ∪
      (Tg.filter fun m => p m ∉ X ∧ p m ≠ z).image fun m => f₁ (p m) - t := ⟨_, rfl⟩
  have mR : ∀ r, r ∈ R₂ ↔ (r ∈ Rs ∧ 2 * |r| ≠ t ∧ 4 * |r| ≠ t) ∨ (∃ v ∈ C₁, v ≠ z ∧ f₁ v = r) ∨
      ∃ m ∈ Tg, p m ∉ X ∧ p m ≠ z ∧ f₁ (p m) - t = r := fun r => by
    rw [hR₂, mem_union, mem_union, mem_filter, mem_image, mem_image, or_assoc]
    refine or_congr Iff.rfl (or_congr ⟨fun ⟨v, hv, e⟩ => ⟨v, mem_of_mem_erase hv, ne_of_mem_erase hv, e⟩,
      fun ⟨v, hv, hvz, e⟩ => ⟨v, mem_erase.2 ⟨hvz, hv⟩, e⟩⟩ ⟨fun ⟨m, hm, e⟩ => ?_, fun ⟨m, hm, h3, h4, e⟩ => ⟨m, mem_filter.2 ⟨hm, h3, h4⟩, e⟩⟩)
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 hm
    exact ⟨m, h3, h4, h5, e⟩
  have cR₂ : (R₂.card : ℤ) ≤ 15 * N := by
    have h3 : R₂.card ≤ Rs.card + T + 1 := by
      rw [hR₂]
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_filter_le _ _)
        ((card_image_le.trans (card_erase_le)).trans s1))) ((card_image_le.trans (card_filter_le _ _)).trans ?_))
      exact card_le_one.2 fun m hm m' hm' => hT1 m hm m' hm'
    have : (R₂.card : ℤ) ≤ Rs.card + T + 1 := by exact_mod_cast h3
    linarith
  have s2 : (insert z U).card ≤ T :=
    (card_le_card (insert_subset hz fun v hv => (mem_sdiff.1 (hUs hv)).1)).trans (by omega)
  have bd2 : (B : ℤ) * (256 * (T + R₂.card) + 1032) ≤ 14000 * (B * N) := by
    have : (256 * (T + R₂.card) + 1032 : ℤ) ≤ 14000 * N := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℤ) ≤ B)
    linarith
  have U0 : ∀ v ∈ insert z U, v ≠ z → v ∈ U := fun v hv hvz => (mem_insert.1 hv).resolve_left hvz
  obtain ⟨f₂, w1, w2, w3, w4⟩ := exists_scons_from (mem_insert_self z U) (fun v hv hvz => p2 v (U0 v hv hvz)) κ hκ.injOn
    (fun v hv hvz => pκ v (hUs (U0 v hv hvz)) hvz) (Λ := B) (s := T) hB s2 (fun _ => 0) (fun x => (x : ZMod B) ∈ DB) (by simpa using h0)
    (fun q y c2 hy => by
      rw [sub_zero] at hy
      obtain ⟨k, hk⟩ := hy
      have d3 : (y : ZMod B) = 0 := by rw [hk]; push_cast; simp
      refine ⟨⟨B * k, by rw [hk]; ring⟩, by show (y : ZMod B) ∈ DB; rw [d3]; exact h0, ?_, ?_⟩
      · show ((q - y : ℤ) : ZMod B) ∈ DB
        rw [Int.cast_sub, d3, sub_zero]; exact c2
      · show ((q - 2 * y : ℤ) : ZMod B) ∈ DB
        rw [Int.cast_sub, Int.cast_mul, d3, mul_zero, sub_zero]; exact c2)
    (fun x (c2 : ((2 * x : ℤ) : ZMod B) ∈ DB) => h2 _ (by push_cast at c2; exact c2)) Tg ∅ R₂
    (fun m hm => ⟨mem_insert_of_mem (tgU hm), (hTg m hm).2.2, ptg m hm⟩) (by simp) (fun _ => t) (by simp)
    (fun m _ => by
      refine ⟨ht0.ne', fun _ => ht4, ?_, htD⟩
      rw [abs_of_pos ht0]
      have h7 : (0 : ℤ) ≤ R₂.card := Int.natCast_nonneg _
      have h8 : N ≤ B * (256 * (T + R₂.card) + 1032) := by
        rw [hN]; exact mul_le_mul_of_nonneg_left (by linarith [Int.natCast_nonneg T]) (by linarith)
      linarith)
    (fun m _ _ r hr => by
      rw [abs_of_pos ht0]
      rcases (mR r).1 hr with ⟨-, h3, h4⟩ | ⟨v, hv, hvz, rfl⟩ | ⟨m, hm, h3, h4, rfl⟩
      · exact ⟨h3.symm, h4.symm⟩
      · have := b1 v hv hvz; constructor <;> linarith
      · have h5 := b1 _ (ptg1 m hm h3 h4) h4
        have h6 := abs_sub_abs_le_abs_sub (f₁ (p m)) t
        rw [abs_of_pos ht0] at h6
        constructor <;> linarith)
    (fun v hv w hw hvw => absurd (hT1 v hv w hw) hvw)
  -- glued
  have sep : ∀ v ∈ C₁, ∀ w ∈ U, |f₁ v| ≠ |f₂ w| := fun v hv w hw e => by
    have hwz : w ≠ z := fun e' => zU (e' ▸ hw)
    by_cases hvz : v = z
    · rw [hvz, q1.zero, abs_zero] at e
      exact w1.ne w (mem_insert_of_mem hw) hwz (abs_eq_zero.1 e.symm)
    by_cases hwT : w ∈ Tg
    · have := b1 v hv hvz
      rw [e, w2 w hwT, abs_of_pos ht0] at this; linarith
    · exact w4 w (mem_insert_of_mem hw) hwz hwT (f₁ v) ((mR _).2 (Or.inr (Or.inl ⟨v, hv, hvz, rfl⟩))) e.symm
  have hg := q1.glue w1 (disjoint_left.2 fun v hv => ((m1 v).1 hv).2) p1 p2 sep
  have hun : C₁ ∪ U = C \ X := by rw [hC₁, sdiff_union_of_subset hUs]
  rw [hun] at hg
  obtain ⟨f, hf1, hf2, hf⟩ : ∃ f : V → ℤ, (∀ v ∈ C₁, f v = f₁ v) ∧ (∀ v ∈ U, f v = f₂ v) ∧ SCons (C \ X) z p' f :=
    ⟨_, fun v hv => if_neg ((m1 v).1 hv).2, fun v hv => if_pos hv, hg⟩
  have cs : ∀ v ∈ C \ X, v ∈ C₁ ∨ v ∈ U := fun v hv => by rw [← hun] at hv; exact mem_union.1 hv
  have fA : ∀ v ∈ A, f v = f₀ v := fun v hv => by rw [hf1 v (A1 v hv).1, q2 v hv]
  refine ⟨f, hf.congr fun v _ hvz => (hp' v hvz).symm, fun m hm => by rw [hf2 m (tgU hm), w2 m hm], fun v hv => ?_, fun v hv hvz hvT => ?_,
    fun v hv hvz hvT hpv => ?_, fun v hv hvz hpv => ?_, fun c hc c' hc' hcz hcz' hcT hcT' hpc hpc' hne h => ?_, fun m hm h3 h4 => ⟨by rw [hf1 _ (ptg1 m hm h3 h4)]; exact b1 _ (ptg1 m hm h3 h4) h4, fun v hv e => ?_⟩⟩
  · rcases cs v hv with h | h
    · rw [hf1 v h]; exact ⟨(q3 v h).1.trans bd1, (q3 v h).2.2⟩
    · rw [hf2 v h]; exact ⟨(w3 v (mem_insert_of_mem h)).1.trans bd2, (w3 v (mem_insert_of_mem h)).2⟩
  · rcases cs v hv with h | h
    · rw [hf1 v h]; exact Or.inl (b1 v h hvz)
    · rw [hf2 v h]
      by_contra h3
      push_neg at h3
      refine w4 v (mem_insert_of_mem h) hvz hvT |f₂ v| ((mR _).2 (Or.inl ⟨?_, by rw [abs_abs]; exact h3.2.1, by rw [abs_abs]; exact h3.2.2⟩))
        (abs_abs _).symm
      rw [hRs]; exact mem_union_left _ (mem_Icc.2 ⟨by linarith [abs_nonneg (f₂ v)], h3.1⟩)
  · have hvA := (mA v).2 ⟨hv, hvz, hvT, hpv⟩
    obtain ⟨-, h4, h5, h6⟩ := k1' v hvA
    rw [fA v hvA]; exact ⟨h5, h6, h4⟩
  · by_contra h3
    push_neg at h3
    by_cases hvT : v ∈ Tg
    · rw [hf2 v (tgU hvT), w2 v hvT, abs_of_pos ht0] at h3; linarith [h3.1]
    have h5 := hpv.resolve_left hvT
    have h6 : |f v| ∈ Rs := by rw [hRs]; exact mem_union_right _ (mem_Icc.2 h3)
    rcases cs v hv with h | h
    · refine q4 v h hvz (fun h' => h5 ((mA v).1 h').2.2.2) |f v| h6 ?_
      rw [abs_abs, hf1 v h]
    · refine w4 v (mem_insert_of_mem h) hvz hvT |f v| ((mR _).2 (Or.inl ⟨h6, ?_, ?_⟩)) (by rw [abs_abs, hf2 v h]) <;>
        rw [abs_abs] <;> intro e <;> linarith [h3.1]
  · have hA1 := (mA c).2 ⟨hc, hcz, hcT, hpc⟩
    have hA2 := (mA c').2 ⟨hc', hcz', hcT', hpc'⟩
    rw [fA c hA1, fA c' hA2, hM]
    have := k3 c hA1 c' hA2 (by
      rw [hgr, hgr]
      have nX : ∀ {a}, a ∈ C \ X → a ∉ X := fun h => (mem_sdiff.1 h).2
      split_ifs with a a' a'
      · exact hne
      · exact fun e => nX hc (e ▸ hpc')
      · exact fun e => nX hc' (e ▸ hpc)
      · refine h.resolve_right fun ⟨m, hm, e⟩ => a' ?_
        rw [hPp]; exact mem_image.2 ⟨m, hm, e⟩)
    refine le_trans (le_of_eq ?_) this
    push_cast; ring
  · have h5 := ptg1 m hm h3 h4
    rw [hf1 _ h5] at e
    have h6 := b1 _ h5 h4
    have h7 := abs_sub_abs_le_abs_sub (f₁ (p m)) t
    rw [abs_of_pos ht0] at h7
    rcases cs v hv with h | h
    · rw [hf1 v h] at e
      have a1 := (q3 v h).2.1
      have a2 := (q3 _ h5).2.1
      rcases abs_eq_abs.1 e with e | e <;> omega
    · rw [hf2 v h] at e
      by_cases hvT : v ∈ Tg
      · rw [w2 v hvT, abs_of_pos ht0] at e; linarith
      · exact w4 v (mem_insert_of_mem h) (fun e' => zU (e' ▸ h)) hvT _ ((mR _).2 (Or.inr (Or.inr ⟨m, hm, h3, h4, rfl⟩))) e

end LargeTrees.ManyLeaves
