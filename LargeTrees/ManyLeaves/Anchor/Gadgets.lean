import LargeTrees.ManyLeaves.Anchor.Path

/-!
# Anchor: the concrete path gadgets

Each gadget is `Good.path` with explicit forms. Labels are affine in the fresh parameter, chosen
in a grid `gridIn lo hi g r`; the caller gives the grid width condition.

* `Good.close`: consume pending `(H, t)` below a vertex of label `p ≠ t`:
  `p+t+v, p+t+2v, v, t+v, p+2t+3v, H, H-(p+2t+3v)`.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ} {st : St}

theorem hid_of {a a' b b' : ℤ} {h : ℕ}
    (H : ∀ P : ℤ, (P = 1 ∨ P = 2 ∨ 4 ≤ P) → a ≠ P * a' ∨ b ≠ P * b') :
    ∀ i ≤ h, a ≠ 2 ^ i * a' ∨ b ≠ 2 ^ i * b' := by
  intro i _
  apply H
  rcases i with _ | _ | i
  · left; norm_num
  · right; left; norm_num
  · right; right
    have h1 := pow_pos (show (0 : ℤ) < 2 by norm_num) i
    have : (2 : ℤ) ^ (i + 2) = 4 * 2 ^ i := by ring
    rw [this]; linarith

theorem ncon_le_m {h m m' X : ℕ} (hm : m ≤ m') : ncon h m X ≤ ncon h m' X := by
  unfold ncon; gcongr

theorem grid_lt {lo hi g r : ℤ} (hg : 0 < g) {n : ℕ} (hn : g * ((n : ℤ) + 2) < hi - lo) :
    n < (gridIn lo hi g r).card := by
  have := card_gridIn_ge (r := r) hg (n + 1) (by push_cast; rw [show (n : ℤ) + 1 + 1 = n + 2 by ring]; exact hn)
  omega

theorem cardK_le (m : ℕ) (J Add : Finset ℕ) (hk : ℕ → ℕ) :
    ((range m \ J) ∪ Add.image hk).card ≤ m + Add.card :=
  (card_union_le _ _).trans
    (add_le_add ((card_le_card sdiff_subset).trans (card_range m).le) card_image_le)

theorem gridC {lo hi g r : ℤ} (hg : 0 < g) {m M X h : ℕ} (J Add : Finset ℕ) (hk : ℕ → ℕ)
    (hM : m + Add.card ≤ M) (hn : g * ((ncon h M X : ℤ) + 2) < hi - lo) :
    ncon h ((range m \ J) ∪ Add.image hk).card X < (gridIn lo hi g r).card :=
  lt_of_le_of_lt (ncon_le_m ((cardK_le m J Add hk).trans hM)) (grid_lt hg hn)

theorem lo_lt_hi {lo hi g : ℤ} (hg : 0 < g) {n : ℕ} (hn : g * ((n : ℤ) + 2) < hi - lo) :
    lo < hi := by
  have : 0 < g * ((n : ℤ) + 2) := by positivity
  linarith

/-! ### Close -/

def closeA : ℕ → ℤ
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 3 | _ => -3

def closeB (p t H : ℤ) : ℕ → ℤ
  | 0 => p + t | 1 => p + t | 2 => 0 | 3 => t | 4 => p + 2 * t | _ => H - p - 2 * t

set_option maxHeartbeats 4000000 in
/-- **Close.** -/
theorem Good.close (hg : Good s par h st) (u : ℕ → ℕ) (w j : ℕ)
    (hu : ∀ i < 7, ∀ i' < 7, u i = u i' → i = i')
    (hN : ∀ i < 7, u i ≠ 0 ∧ u i < s ∧ u i ∉ st.Lb)
    (hw : w ∈ st.Lb) (hp0 : par (u 0) = w) (hchain : ∀ i, i + 1 < 7 → par (u (i + 1)) = u i)
    (hE : ∀ x ∈ st.Lb, x ≠ 0 → par x ∉ (range 7).image u)
    (hj : j ∈ st.act) (lo hi g r : ℤ) (hg0 : 0 < g) (hlo : 0 ≤ lo)
    (hp : 0 < st.f w) (ht : 0 < (st.Q j).2) (hpt : st.f w ≠ (st.Q j).2)
    (hH : st.f w + 2 * (st.Q j).2 + 3 * hi ≤ (st.Q j).1)
    (hC : g * ((ncon h 7 (nseeds st) : ℤ) + 2) < hi - lo) :
    ∃ v : ℤ, lo < v ∧ v < hi ∧ g ∣ v - r ∧ ∃ st' : St, Good s par h st' ∧
      st'.Lb = st.Lb ∪ (range 7).image u ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ (∀ i < 7, st'.lv (u i) = 0) ∧
      st'.f (u 0) = st.f w + (st.Q j).2 + v ∧ st'.f (u 1) = st.f w + (st.Q j).2 + 2 * v ∧
      st'.f (u 2) = v ∧ st'.f (u 3) = (st.Q j).2 + v ∧
      st'.f (u 4) = st.f w + 2 * (st.Q j).2 + 3 * v ∧ st'.f (u 5) = (st.Q j).1 ∧
      st'.f (u 6) = (st.Q j).1 - (st.f w + 2 * (st.Q j).2 + 3 * v) ∧
      st'.act = st.act \ {j} ∧ st'.Q = st.Q ∧ nseeds st' ≤ nseeds st + 7 := by
  classical
  set p := st.f w with hpdef
  set t := (st.Q j).2 with htdef
  set H := (st.Q j).1 with hHdef
  have hlohi := lo_lt_hi hg0 hC
  have hH0 : 0 < H := by linarith
  obtain ⟨v, hvC, st', hg', hLb, hlab, hold, hact, -, hQo, hns⟩ :=
    hg.path 7 u w hu hN hw (fun _ => hp0) hchain ∅ (empty_subset _) (not_mem_empty 0)
      (fun x hx hx0 hpx => absurd hpx (hE x hx hx0)) id
      (fun x hx => absurd hx (not_mem_empty x))
      {5} {j} ∅
      (by simpa using hj) (disjoint_empty_right _)
      (fun _ => j) (fun _ _ => mem_singleton_self j)
      (fun i hi i' hi' _ => by rw [mem_singleton] at hi hi'; rw [hi, hi'])
      (fun _ _ => hH0)
      closeA (closeB p t H) id (fun k hk => absurd hk (not_mem_empty k))
      (fun k hk => absurd hk (not_mem_empty k))
      (by
        intro k hk
        simp only [image_empty, union_empty, mem_sdiff, mem_range, mem_singleton] at hk
        obtain ⟨hk7, hk5⟩ := hk
        interval_cases k <;> simp_all [closeA])
      (by
        intro k hk k' hk' hne
        simp only [image_empty, union_empty, mem_sdiff, mem_range, mem_singleton] at hk hk'
        obtain ⟨hk7, hk5⟩ := hk
        obtain ⟨hk7', hk5'⟩ := hk'
        interval_cases k <;> interval_cases k' <;> first
          | omega
          | (apply hid_of; intro P hP; simp only [closeA, closeB]
             rcases hP with rfl | rfl | hP <;> first | (left; omega) | (right; omega)))
      (fun _ _ => 0) (gridIn lo hi g r)
      (gridC hg0 {5} ∅ id (by simp) hC)
      (by
        intro y hy i hi hiJ
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        rw [mem_singleton] at hiJ
        interval_cases i <;> simp only [closeA, closeB] <;> omega)
      (by
        intro y hy
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        have L0 : plab st {5} (fun _ => j) closeA (closeB p t H) y 0 = p + t + y := by
          simp [plab, closeA, closeB]; ring
        have L1 : plab st {5} (fun _ => j) closeA (closeB p t H) y 1 = p + t + 2 * y := by
          simp [plab, closeA, closeB]; ring
        have L2 : plab st {5} (fun _ => j) closeA (closeB p t H) y 2 = y := by
          simp [plab, closeA, closeB]
        have L3 : plab st {5} (fun _ => j) closeA (closeB p t H) y 3 = t + y := by
          simp [plab, closeA, closeB]; ring
        have L4 : plab st {5} (fun _ => j) closeA (closeB p t H) y 4 = p + 2 * t + 3 * y := by
          simp [plab, closeA, closeB]; ring
        have L5 : plab st {5} (fun _ => j) closeA (closeB p t H) y 5 = H := by
          simp [plab, hHdef]
        have L6 : plab st {5} (fun _ => j) closeA (closeB p t H) y 6 =
            H - (p + 2 * t + 3 * y) := by
          simp [plab, closeA, closeB]; ring
        have hr : Multiset.range 7 = {0, 1, 2, 3, 4, 5, 6} := rfl
        simp only [hr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Finset.empty_val, Multiset.map_zero, add_zero, Finset.singleton_val]
        simp only [pplab, if_pos, Nat.one_ne_zero, OfNat.ofNat_ne_zero, if_false,
          Nat.add_one_sub_one, ite_true, Nat.reduceSub]
        rw [L0, L1, L2, L3, L4, L5, L6]
        rw [show |p + t + y - p| = t + y by rw [abs_of_pos (by linarith)]; ring,
          show |p + t + 2 * y - (p + t + y)| = y by rw [abs_of_pos (by linarith)]; ring,
          show |y - (p + t + 2 * y)| = p + t + y by rw [abs_of_neg (by linarith)]; ring,
          show |t + y - y| = t by rw [abs_of_pos (by linarith)]; ring,
          show |p + 2 * t + 3 * y - (t + y)| = p + t + 2 * y by
            rw [abs_of_pos (by linarith)]; ring,
          show |H - (p + 2 * t + 3 * y)| = H - (p + 2 * t + 3 * y) by
            rw [abs_of_pos (by linarith)],
          show |H - (p + 2 * t + 3 * y) - H| = p + 2 * t + 3 * y by
            rw [abs_of_neg (by linarith)]; ring]
        simp only [← Multiset.singleton_add]
        abel)
  obtain ⟨hvlo, hvhi, hvr⟩ := mem_gridIn hg0 hvC
  refine ⟨v, hvlo, hvhi, hvr, st', hg', hLb, hold, fun i hi => (hlab i hi).2, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, by rw [hact, union_empty], funext fun k => hQo k (not_mem_empty k), by simpa using hns⟩
  · rw [(hlab 0 (by norm_num)).1]; simp [plab, closeA, closeB]; ring
  · rw [(hlab 1 (by norm_num)).1]; simp [plab, closeA, closeB]; ring
  · rw [(hlab 2 (by norm_num)).1]; simp [plab, closeA, closeB]
  · rw [(hlab 3 (by norm_num)).1]; simp [plab, closeA, closeB]; ring
  · rw [(hlab 4 (by norm_num)).1]; simp [plab, closeA, closeB]; ring
  · rw [(hlab 5 (by norm_num)).1]; simp [plab, hHdef]
  · rw [(hlab 6 (by norm_num)).1]; simp [plab, closeA, closeB]; ring

/-! ### Triple -/

def tripA : ℕ → ℤ
  | 0 => 1 | 1 => -1 | _ => -2

def tripB (p : ℤ) : ℕ → ℤ
  | 0 => 0 | _ => p

set_option maxHeartbeats 4000000 in
/-- **Triple.** Path `u 0..u 2` below `w` (label `p`): labels `a, p-a, p-2a`. -/
theorem Good.triple (hg : Good s par h st) (u : ℕ → ℕ) (w : ℕ)
    (hu : ∀ i < 3, ∀ i' < 3, u i = u i' → i = i')
    (hN : ∀ i < 3, u i ≠ 0 ∧ u i < s ∧ u i ∉ st.Lb)
    (hw : w ∈ st.Lb) (hp0 : par (u 0) = w) (hchain : ∀ i, i + 1 < 3 → par (u (i + 1)) = u i)
    (hE : ∀ x ∈ st.Lb, x ≠ 0 → par x ∉ (range 3).image u)
    (lo hi g r : ℤ) (hg0 : 0 < g) (hlo : 0 ≤ lo) (hp : 2 * hi ≤ st.f w)
    (hC : g * ((ncon h 3 (nseeds st) : ℤ) + 2) < hi - lo) :
    ∃ a : ℤ, lo < a ∧ a < hi ∧ g ∣ a - r ∧ ∃ st' : St, Good s par h st' ∧
      st'.Lb = st.Lb ∪ (range 3).image u ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ (∀ i < 3, st'.lv (u i) = 0) ∧
      st'.f (u 0) = a ∧ st'.f (u 1) = st.f w - a ∧ st'.f (u 2) = st.f w - 2 * a ∧
      st'.act = st.act ∧ st'.Q = st.Q ∧ nseeds st' ≤ nseeds st + 3 := by
  classical
  set p := st.f w with hpdef
  have hlohi := lo_lt_hi hg0 hC
  obtain ⟨a, haC, st', hg', hLb, hlab, hold, hact, -, hQo, hns⟩ :=
    hg.path 3 u w hu hN hw (fun _ => hp0) hchain ∅ (empty_subset _) (not_mem_empty 0)
      (fun x hx hx0 hpx => absurd hpx (hE x hx hx0)) id
      (fun x hx => absurd hx (not_mem_empty x))
      ∅ ∅ ∅ (empty_subset _) (disjoint_empty_right _)
      id (fun i hi => absurd hi (not_mem_empty i)) (fun i hi => absurd hi (not_mem_empty i))
      (fun i hi => absurd hi (not_mem_empty i))
      tripA (tripB p) id (fun k hk => absurd hk (not_mem_empty k))
      (fun k hk => absurd hk (not_mem_empty k))
      (by
        intro k hk
        simp only [image_empty, union_empty, sdiff_empty, mem_range] at hk
        interval_cases k <;> simp [tripA])
      (by
        intro k hk k' hk' hne
        simp only [image_empty, union_empty, sdiff_empty, mem_range] at hk hk'
        interval_cases k <;> interval_cases k' <;> first
          | omega
          | (apply hid_of; intro P hP; simp only [tripA, tripB]
             rcases hP with rfl | rfl | hP <;> first | (left; omega) | (right; omega)))
      (fun _ _ => 0) (gridIn lo hi g r)
      (gridC hg0 ∅ ∅ id (by simp) hC)
      (by
        intro y hy i hi _
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        interval_cases i <;> simp only [tripA, tripB] <;> linarith)
      (by
        intro y hy
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        have L0 : plab st ∅ id tripA (tripB p) y 0 = y := by simp [plab, tripA, tripB]
        have L1 : plab st ∅ id tripA (tripB p) y 1 = p - y := by
          simp [plab, tripA, tripB]; ring
        have L2 : plab st ∅ id tripA (tripB p) y 2 = p - 2 * y := by
          simp [plab, tripA, tripB]; ring
        have hr : Multiset.range 3 = {0, 1, 2} := rfl
        simp only [hr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Finset.empty_val, Multiset.map_zero, add_zero]
        simp only [pplab, if_pos, Nat.one_ne_zero, OfNat.ofNat_ne_zero, if_false,
          Nat.add_one_sub_one, ite_true, Nat.reduceSub]
        rw [L0, L1, L2]
        rw [show |y - p| = p - y by rw [abs_of_neg (by linarith)]; ring,
          show |p - y - y| = p - 2 * y by rw [abs_of_pos (by linarith)]; ring,
          show |p - 2 * y - (p - y)| = y by rw [abs_of_neg (by linarith)]; ring]
        simp only [← Multiset.singleton_add]
        abel)
  obtain ⟨halo, hahi, har⟩ := mem_gridIn hg0 haC
  refine ⟨a, halo, hahi, har, st', hg', hLb, hold, fun i hi => (hlab i hi).2, ?_, ?_, ?_,
    by rw [hact, sdiff_empty, union_empty], funext fun k => hQo k (not_mem_empty k),
    by simpa using hns⟩
  · rw [(hlab 0 (by norm_num)).1]; simp [plab, tripA, tripB]
  · rw [(hlab 1 (by norm_num)).1]; simp [plab, tripA, tripB]; ring
  · rw [(hlab 2 (by norm_num)).1]; simp [plab, tripA, tripB]; ring

/-! ### Split -/

def splitA : ℕ → ℤ
  | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1 | _ => -1

def splitB (p t H : ℤ) : ℕ → ℤ
  | 0 => 0 | 1 => t | 2 => 0 | 3 => -p | 4 => H - t | _ => H + p

set_option maxHeartbeats 4000000 in
/-- **Split.** Path `u 0..u 3` below `w` (label `p`) on pending `j = (H, t)`: labels
`z, z+t, H, z-p`; new pending `k₁ = (H-(z+t), z)`, `k₂ = (H-(z-p), z+t)`. -/
theorem Good.split (hg : Good s par h st) (u : ℕ → ℕ) (w j k₁ k₂ : ℕ)
    (hu : ∀ i < 4, ∀ i' < 4, u i = u i' → i = i')
    (hN : ∀ i < 4, u i ≠ 0 ∧ u i < s ∧ u i ∉ st.Lb)
    (hw : w ∈ st.Lb) (hp0 : par (u 0) = w) (hchain : ∀ i, i + 1 < 4 → par (u (i + 1)) = u i)
    (hE : ∀ x ∈ st.Lb, x ≠ 0 → par x ∉ (range 4).image u)
    (hj : j ∈ st.act) (hk12 : k₁ ≠ k₂) (hk₁ : k₁ ∉ st.act) (hk₂ : k₂ ∉ st.act)
    (lo hi g r : ℤ) (hg0 : 0 < g) (hp : 0 < st.f w) (hlo : st.f w ≤ lo) (ht : 0 < (st.Q j).2)
    (hH : hi + (st.Q j).2 ≤ (st.Q j).1)
    (hC : g * ((ncon h 6 (nseeds st) : ℤ) + 2) < hi - lo) :
    ∃ z : ℤ, lo < z ∧ z < hi ∧ g ∣ z - r ∧ ∃ st' : St, Good s par h st' ∧
      st'.Lb = st.Lb ∪ (range 4).image u ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ (∀ i < 4, st'.lv (u i) = 0) ∧
      st'.f (u 0) = z ∧ st'.f (u 1) = z + (st.Q j).2 ∧ st'.f (u 2) = (st.Q j).1 ∧
      st'.f (u 3) = z - st.f w ∧
      st'.act = (st.act \ {j}) ∪ {k₁, k₂} ∧
      st'.Q k₁ = ((st.Q j).1 - (z + (st.Q j).2), z) ∧
      st'.Q k₂ = ((st.Q j).1 - (z - st.f w), z + (st.Q j).2) ∧
      (∀ k, k ≠ k₁ → k ≠ k₂ → st'.Q k = st.Q k) ∧ nseeds st' ≤ nseeds st + 6 := by
  classical
  set p := st.f w with hpdef
  set t := (st.Q j).2 with htdef
  set H := (st.Q j).1 with hHdef
  have hlohi := lo_lt_hi hg0 hC
  have hH0 : 0 < H := by linarith
  set hk : ℕ → ℕ := fun k => if k = k₁ then 4 else 5 with hkdef
  have hAv : ({k₁, k₂} : Finset ℕ).val = {k₁, k₂} := by
    rw [insert_val_of_not_mem (by simpa using hk12)]; rfl
  have hKeq : (range 4 \ {2}) ∪ ({k₁, k₂} : Finset ℕ).image hk = {0, 1, 3, 4, 5} := by
    ext k
    simp only [mem_union, mem_sdiff, mem_range, mem_singleton, mem_image, mem_insert, hkdef]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨a, ha | ha, rfl⟩)
      · omega
      · simp [ha]
      · simp [ha, Ne.symm hk12]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · left; omega
      · left; omega
      · left; omega
      · right; exact ⟨k₁, Or.inl rfl, by simp⟩
      · right; exact ⟨k₂, Or.inr rfl, by simp [Ne.symm hk12]⟩
  let T : ℤ → ℕ → ℤ := fun y k => if k = k₁ then y else y + t
  obtain ⟨z, hzC, st', hg', hLb, hlab, hold, hact, hQa, hQo, hns⟩ :=
    hg.path 4 u w hu hN hw (fun _ => hp0) hchain ∅ (empty_subset _) (not_mem_empty 0)
      (fun x hx hx0 hpx => absurd hpx (hE x hx hx0)) id
      (fun x hx => absurd hx (not_mem_empty x))
      {2} {j} {k₁, k₂}
      (by simpa using hj)
      (by rw [disjoint_left]; intro k hka hk'; simp only [mem_insert, mem_singleton] at hk'
          rcases hk' with h1 | h1
          · exact hk₁ (h1 ▸ hka)
          · exact hk₂ (h1 ▸ hka))
      (fun _ => j) (fun _ _ => mem_singleton_self j)
      (fun i hi i' hi' _ => by rw [mem_singleton] at hi hi'; rw [hi, hi'])
      (fun _ _ => hH0)
      splitA (splitB p t H) hk
      (by intro k hk'; simp only [mem_insert, mem_singleton] at hk'
          rcases hk' with rfl | rfl <;> simp [hkdef, hk12, Ne.symm hk12])
      (by intro k hk' k' hk'' he
          simp only [mem_insert, mem_singleton] at hk' hk''
          rcases hk' with rfl | rfl <;> rcases hk'' with rfl | rfl <;>
            simp_all [hkdef, Ne.symm hk12])
      (by
        rw [hKeq]; intro k hk'
        simp only [mem_insert, mem_singleton] at hk'
        rcases hk' with rfl | rfl | rfl | rfl | rfl <;> simp [splitA])
      (by
        rw [hKeq]; intro k hk' k' hk'' hne
        simp only [mem_insert, mem_singleton] at hk' hk''
        rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
          rcases hk'' with rfl | rfl | rfl | rfl | rfl <;> first
          | omega
          | (apply hid_of; intro P hP; simp only [splitA, splitB]
             rcases hP with rfl | rfl | hP <;> first | (left; omega) | (right; omega)))
      T (gridIn lo hi g r)
      (gridC hg0 {2} {k₁, k₂} hk (by rw [card_pair hk12]) hC)
      (by
        intro y hy i hi hiJ
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        rw [mem_singleton] at hiJ
        interval_cases i <;> simp only [splitA, splitB] <;> omega)
      (by
        intro y hy
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        have L0 : plab st {2} (fun _ => j) splitA (splitB p t H) y 0 = y := by
          simp [plab, splitA, splitB]
        have L1 : plab st {2} (fun _ => j) splitA (splitB p t H) y 1 = y + t := by
          simp [plab, splitA, splitB]
        have L2 : plab st {2} (fun _ => j) splitA (splitB p t H) y 2 = H := by
          simp [plab, hHdef]
        have L3 : plab st {2} (fun _ => j) splitA (splitB p t H) y 3 = y - p := by
          simp [plab, splitA, splitB]; ring
        have A1 : splitA (hk k₁) * y + splitB p t H (hk k₁) = H - (y + t) := by
          simp [hkdef, splitA, splitB]; ring
        have A2 : splitA (hk k₂) * y + splitB p t H (hk k₂) = H - (y - p) := by
          simp [hkdef, Ne.symm hk12, splitA, splitB]; ring
        have T1 : T y k₁ = y := by simp [T]
        have T2 : T y k₂ = y + t := by simp [T, Ne.symm hk12]
        have hr : Multiset.range 4 = {0, 1, 2, 3} := rfl
        simp only [hr, hAv, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Finset.empty_val, Multiset.map_zero, add_zero, Finset.singleton_val]
        simp only [pplab, if_pos, Nat.one_ne_zero, OfNat.ofNat_ne_zero, if_false,
          Nat.add_one_sub_one, ite_true, Nat.reduceSub]
        rw [L0, L1, L2, L3, A1, A2, T1, T2]
        rw [show |y - p| = y - p by rw [abs_of_pos (by linarith)],
          show |y + t - y| = t by rw [abs_of_pos (by linarith)]; ring,
          show |H - (y + t)| = H - (y + t) by rw [abs_of_pos (by linarith)],
          show |y - p - H| = H - (y - p) by rw [abs_of_neg (by linarith)]; ring]
        simp only [← Multiset.singleton_add]
        abel)
  obtain ⟨hzlo, hzhi, hzr⟩ := mem_gridIn hg0 hzC
  refine ⟨z, hzlo, hzhi, hzr, st', hg', hLb, hold, fun i hi => (hlab i hi).2, ?_, ?_, ?_, ?_,
    hact, ?_, ?_, fun k h1 h2 => hQo k (by simp [h1, h2]), by
      have := card_pair hk12; omega⟩
  · rw [(hlab 0 (by norm_num)).1]; simp [plab, splitA, splitB]
  · rw [(hlab 1 (by norm_num)).1]; simp [plab, splitA, splitB]
  · rw [(hlab 2 (by norm_num)).1]; simp [plab, hHdef]
  · rw [(hlab 3 (by norm_num)).1]; simp [plab, splitA, splitB]; ring
  · rw [hQa k₁ (by simp)]; simp [hkdef, splitA, splitB, T]; ring
  · rw [hQa k₂ (by simp)]; simp [hkdef, Ne.symm hk12, splitA, splitB, T]; ring

/-! ### Connection -/

def connA : ℕ → ℤ
  | 0 => 1 | 1 => -1 | 2 => -2 | _ => -1

def connB (U S c : ℤ) : ℕ → ℤ
  | 0 => 0 | 1 => U | 2 => U | 3 => S | _ => c + S

set_option maxHeartbeats 4000000 in
/-- **Connection.** Path `u 0..u 4` below `w` (label `U = c + 2S`) ending at the labelled,
still detached vertex `e` (label `c`, `par e = u 4`): labels `Y, U-Y, U-2Y, S-Y, c+S-Y`. -/
theorem Good.connect (hg : Good s par h st) (u : ℕ → ℕ) (w e : ℕ) (S : ℤ)
    (hu : ∀ i < 5, ∀ i' < 5, u i = u i' → i = i')
    (hN : ∀ i < 5, u i ≠ 0 ∧ u i < s ∧ u i ∉ st.Lb)
    (hw : w ∈ st.Lb) (hp0 : par (u 0) = w) (hchain : ∀ i, i + 1 < 5 → par (u (i + 1)) = u i)
    (he : e ∈ st.Lb) (he0 : e ≠ 0) (hpe : par e = u 4)
    (hE : ∀ x ∈ st.Lb, x ≠ 0 → par x ∈ (range 5).image u → x = e)
    (lo hi g r : ℤ) (hg0 : 0 < g) (hc : 0 < st.f e) (hS : st.f w = st.f e + 2 * S)
    (hlo : S ≤ 3 * lo) (hhi : 3 * hi ≤ 2 * S)
    (hC : g * ((ncon h 5 (nseeds st) : ℤ) + 2) < hi - lo) :
    ∃ Y : ℤ, lo < Y ∧ Y < hi ∧ g ∣ Y - r ∧ ∃ st' : St, Good s par h st' ∧
      st'.Lb = st.Lb ∪ (range 5).image u ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ (∀ i < 5, st'.lv (u i) = 0) ∧
      st'.f (u 0) = Y ∧ st'.f (u 1) = st.f w - Y ∧ st'.f (u 2) = st.f w - 2 * Y ∧
      st'.f (u 3) = S - Y ∧ st'.f (u 4) = st.f e + S - Y ∧
      st'.act = st.act ∧ st'.Q = st.Q ∧ nseeds st' ≤ nseeds st + 5 := by
  classical
  set U := st.f w with hUdef
  set c := st.f e with hcdef
  have hlohi := lo_lt_hi hg0 hC
  have hS0 : 0 < S := by linarith
  obtain ⟨Y, hYC, st', hg', hLb, hlab, hold, hact, -, hQo, hns⟩ :=
    hg.path 5 u w hu hN hw (fun _ => hp0) hchain {e} (by simpa using he) (by simpa using Ne.symm he0)
      (fun x hx hx0 hpx => mem_singleton.2 (hE x hx hx0 hpx)) (fun _ => 4)
      (fun x hx => by rw [mem_singleton] at hx; subst hx; exact ⟨by norm_num, hpe⟩)
      ∅ ∅ ∅ (empty_subset _) (disjoint_empty_right _)
      id (fun i hi => absurd hi (not_mem_empty i)) (fun i hi => absurd hi (not_mem_empty i))
      (fun i hi => absurd hi (not_mem_empty i))
      connA (connB U S c) id (fun k hk => absurd hk (not_mem_empty k))
      (fun k hk => absurd hk (not_mem_empty k))
      (by
        intro k hk
        simp only [image_empty, union_empty, sdiff_empty, mem_range] at hk
        interval_cases k <;> simp [connA])
      (by
        intro k hk k' hk' hne
        simp only [image_empty, union_empty, sdiff_empty, mem_range] at hk hk'
        interval_cases k <;> interval_cases k' <;> first
          | omega
          | (apply hid_of; intro P hP; simp only [connA, connB]
             rcases hP with rfl | rfl | hP <;> first | (left; omega) | (right; omega)))
      (fun _ _ => 0) (gridIn lo hi g r)
      (gridC hg0 ∅ ∅ id (by simp) hC)
      (by
        intro y hy i hi _
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        interval_cases i <;> simp only [connA, connB] <;> linarith)
      (by
        intro y hy
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        have L0 : plab st ∅ id connA (connB U S c) y 0 = y := by simp [plab, connA, connB]
        have L1 : plab st ∅ id connA (connB U S c) y 1 = U - y := by
          simp [plab, connA, connB]; ring
        have L2 : plab st ∅ id connA (connB U S c) y 2 = U - 2 * y := by
          simp [plab, connA, connB]; ring
        have L3 : plab st ∅ id connA (connB U S c) y 3 = S - y := by
          simp [plab, connA, connB]; ring
        have L4 : plab st ∅ id connA (connB U S c) y 4 = c + S - y := by
          simp [plab, connA, connB]; ring
        have hr : Multiset.range 5 = {0, 1, 2, 3, 4} := rfl
        simp only [hr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Finset.empty_val, Multiset.map_zero, add_zero, Finset.singleton_val]
        simp only [pplab, if_pos, Nat.one_ne_zero, OfNat.ofNat_ne_zero, if_false,
          Nat.add_one_sub_one, ite_true, Nat.reduceSub]
        rw [L0, L1, L2, L3, L4]
        rw [show |y - U| = U - y by rw [abs_of_neg (by linarith)]; ring,
          show |U - y - y| = U - 2 * y by rw [abs_of_pos (by linarith)]; ring,
          show |U - 2 * y - (U - y)| = y by rw [abs_of_neg (by linarith)]; ring,
          show |S - y - (U - 2 * y)| = c + S - y by rw [abs_of_neg (by linarith)]; linarith,
          show |c + S - y - (S - y)| = c by rw [abs_of_pos (by linarith)]; ring,
          show |c - (c + S - y)| = S - y by rw [abs_of_neg (by linarith)]; ring]
        simp only [← Multiset.singleton_add]
        abel)
  obtain ⟨hYlo, hYhi, hYr⟩ := mem_gridIn hg0 hYC
  refine ⟨Y, hYlo, hYhi, hYr, st', hg', hLb, hold, fun i hi => (hlab i hi).2, ?_, ?_, ?_, ?_, ?_,
    by rw [hact, sdiff_empty, union_empty], funext fun k => hQo k (not_mem_empty k),
    by simpa using hns⟩
  · rw [(hlab 0 (by norm_num)).1]; simp [plab, connA, connB]
  · rw [(hlab 1 (by norm_num)).1]; simp [plab, connA, connB]; ring
  · rw [(hlab 2 (by norm_num)).1]; simp [plab, connA, connB]; ring
  · rw [(hlab 3 (by norm_num)).1]; simp [plab, connA, connB]; ring
  · rw [(hlab 4 (by norm_num)).1]; simp [plab, connA, connB]; ring

/-! ### Single vertices -/

def pendA : ℕ → ℤ
  | 0 => 1 | _ => -1

def pendB (P : ℤ) : ℕ → ℤ
  | 0 => 0 | _ => P

set_option maxHeartbeats 2000000 in
/-- **Opening step.** One vertex `u` below `w` (label `P`) gets `y < P`; new pending
`k = (P - y, y)`. -/
theorem Good.pend1 (hg : Good s par h st) (u w k : ℕ)
    (hN : u ≠ 0 ∧ u < s ∧ u ∉ st.Lb) (hw : w ∈ st.Lb) (hp0 : par u = w)
    (hE : ∀ x ∈ st.Lb, x ≠ 0 → par x ≠ u) (hk : k ∉ st.act)
    (lo hi g r : ℤ) (hg0 : 0 < g) (hlo : 0 ≤ lo) (hP : hi ≤ st.f w)
    (hC : g * ((ncon h 2 (nseeds st) : ℤ) + 2) < hi - lo) :
    ∃ y : ℤ, lo < y ∧ y < hi ∧ g ∣ y - r ∧ ∃ st' : St, Good s par h st' ∧
      st'.Lb = insert u st.Lb ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ st'.lv u = 0 ∧ st'.f u = y ∧
      st'.act = insert k st.act ∧ st'.Q k = (st.f w - y, y) ∧
      (∀ k', k' ≠ k → st'.Q k' = st.Q k') ∧ nseeds st' ≤ nseeds st + 2 := by
  classical
  set P := st.f w with hPdef
  have hlohi := lo_lt_hi hg0 hC
  obtain ⟨y, hyC, st', hg', hLb, hlab, hold, hact, hQa, hQo, hns⟩ :=
    hg.path 1 (fun _ => u) w (fun i hi i' hi' _ => by omega) (fun _ _ => hN) hw (fun _ => hp0)
      (fun i hi => by omega) ∅ (empty_subset _) (not_mem_empty 0)
      (fun x hx hx0 hpx => by simp at hpx; exact absurd hpx (hE x hx hx0)) id
      (fun x hx => absurd hx (not_mem_empty x))
      ∅ ∅ {k} (empty_subset _) (by simpa using hk)
      id (fun i hi => absurd hi (not_mem_empty i)) (fun i hi => absurd hi (not_mem_empty i))
      (fun i hi => absurd hi (not_mem_empty i))
      pendA (pendB P) (fun _ => 1) (fun _ _ => le_rfl)
      (fun k1 hk1 k2 hk2 _ => by rw [mem_singleton] at hk1 hk2; rw [hk1, hk2])
      (by
        intro k' hk'
        simp only [sdiff_empty, image_singleton, mem_union, mem_range, mem_singleton] at hk'
        rcases hk' with hk' | rfl
        · interval_cases k'; simp [pendA]
        · simp [pendA])
      (by
        intro k1 hk1 k2 hk2 hne
        simp only [sdiff_empty, image_singleton, mem_union, mem_range, mem_singleton] at hk1 hk2
        have h1 : k1 = 0 ∨ k1 = 1 := by omega
        have h2 : k2 = 0 ∨ k2 = 1 := by omega
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first
          | omega
          | (apply hid_of; intro P' hP'; simp only [pendA, pendB]
             rcases hP' with rfl | rfl | hP' <;> (left; omega)))
      (fun y _ => y) (gridIn lo hi g r)
      (gridC hg0 ∅ {k} (fun _ => 1) (by simp) hC)
      (by
        intro y hy i hi _
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        interval_cases i; simp only [pendA, pendB]; linarith)
      (by
        intro y hy
        obtain ⟨hylo, hyhi, -⟩ := mem_gridIn hg0 hy
        have hr : Multiset.range 1 = {0} := rfl
        simp only [hr, Multiset.map_singleton, Finset.empty_val, Multiset.map_zero, add_zero,
          Finset.singleton_val, pplab, if_pos, plab, not_mem_empty, if_false, pendA, pendB]
        rw [← hPdef, show |1 * y - P| = P - y by rw [abs_of_neg (by linarith)]; ring,
          one_mul, show -1 * y + P = P - y by ring]
        exact add_comm _ _)
  obtain ⟨hylo, hyhi, hyr⟩ := mem_gridIn hg0 hyC
  refine ⟨y, hylo, hyhi, hyr, st', hg', by rw [hLb]; ext x; simp [or_comm], hold,
    (hlab 0 (by norm_num)).2, ?_, by rw [hact, sdiff_empty]; ext x; simp [or_comm], ?_,
    fun k' hk' => hQo k' (by simpa using hk'), by simpa using hns⟩
  · rw [(hlab 0 (by norm_num)).1]; simp [plab, pendA, pendB]
  · rw [hQa k (mem_singleton_self k)]; simp [pendA, pendB]; ring

def rootA : ℕ → ℤ := fun _ => 1
def rootB : ℕ → ℤ := fun _ => 0

set_option maxHeartbeats 2000000 in
/-- **Root child.** A child `u` of the root gets a fresh label `y` (length `y`). -/
theorem Good.rootChild (hg : Good s par h st) (u : ℕ)
    (hN : u ≠ 0 ∧ u < s ∧ u ∉ st.Lb) (hp0 : par u = 0)
    (hE : ∀ x ∈ st.Lb, x ≠ 0 → par x ≠ u)
    (lo hi g r : ℤ) (hg0 : 0 < g) (hlo : 0 ≤ lo)
    (hC : g * ((ncon h 1 (nseeds st) : ℤ) + 2) < hi - lo) :
    ∃ y : ℤ, lo < y ∧ y < hi ∧ g ∣ y - r ∧ ∃ st' : St, Good s par h st' ∧
      st'.Lb = insert u st.Lb ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ st'.lv u = 0 ∧ st'.f u = y ∧
      st'.act = st.act ∧ st'.Q = st.Q ∧ nseeds st' ≤ nseeds st + 1 := by
  classical
  obtain ⟨y, hyC, st', hg', hLb, hlab, hold, hact, -, hQo, hns⟩ :=
    hg.path 1 (fun _ => u) 0 (fun i hi i' hi' _ => by omega) (fun _ _ => hN) hg.root
      (fun _ => hp0) (fun i hi => by omega) ∅ (empty_subset _) (not_mem_empty 0)
      (fun x hx hx0 hpx => by simp at hpx; exact absurd hpx (hE x hx hx0)) id
      (fun x hx => absurd hx (not_mem_empty x))
      ∅ ∅ ∅ (empty_subset _) (disjoint_empty_right _)
      id (fun i hi => absurd hi (not_mem_empty i)) (fun i hi => absurd hi (not_mem_empty i))
      (fun i hi => absurd hi (not_mem_empty i))
      rootA rootB id (fun k hk => absurd hk (not_mem_empty k))
      (fun k hk => absurd hk (not_mem_empty k))
      (fun k _ => by simp [rootA])
      (by
        intro k1 hk1 k2 hk2 hne
        simp only [sdiff_empty, image_empty, union_empty, mem_range] at hk1 hk2
        omega)
      (fun _ _ => 0) (gridIn lo hi g r)
      (gridC hg0 ∅ ∅ id (by simp) hC)
      (by
        intro y hy i hi _
        obtain ⟨hylo, -, -⟩ := mem_gridIn hg0 hy
        simp only [rootA, rootB]; linarith)
      (by
        intro y hy
        obtain ⟨hylo, -, -⟩ := mem_gridIn hg0 hy
        have hr : Multiset.range 1 = {0} := rfl
        simp only [hr, Multiset.map_singleton, Finset.empty_val, Multiset.map_zero, add_zero,
          pplab, if_pos, plab, not_mem_empty, if_false, rootA, rootB, hg.f0]
        rw [sub_zero, abs_of_pos (by linarith)])
  obtain ⟨hylo, hyhi, hyr⟩ := mem_gridIn hg0 hyC
  refine ⟨y, hylo, hyhi, hyr, st', hg', by rw [hLb]; ext x; simp [or_comm], hold,
    (hlab 0 (by norm_num)).2, ?_, by rw [hact, sdiff_empty, union_empty],
    funext fun k => hQo k (not_mem_empty k), by simpa using hns⟩
  rw [(hlab 0 (by norm_num)).1]; simp [plab, rootA, rootB]

set_option maxHeartbeats 2000000 in
/-- **Detached vertex.** A vertex `u` whose parent is unlabelled gets a fresh label `y`. -/
theorem Good.detached (hg : Good s par h st) (u : ℕ)
    (hN : u ≠ 0 ∧ u < s ∧ u ∉ st.Lb) (hpu : par u ∉ st.Lb) (hpu' : par u ≠ u)
    (hE : ∀ x ∈ st.Lb, x ≠ 0 → par x ≠ u)
    (lo hi g r : ℤ) (hg0 : 0 < g) (hlo : 0 ≤ lo)
    (hC : g * ((ncon h 1 (nseeds st) : ℤ) + 2) < hi - lo) :
    ∃ y : ℤ, lo < y ∧ y < hi ∧ g ∣ y - r ∧ ∃ st' : St, Good s par h st' ∧
      st'.Lb = insert u st.Lb ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ st'.lv u = 0 ∧ st'.f u = y ∧
      st'.act = st.act ∧ st'.Q = st.Q ∧ nseeds st' ≤ nseeds st + 1 := by
  classical
  have hnew : newAtt par st.Lb ({u} ∪ ∅) = ∅ := by
    rw [union_empty]
    ext x
    simp only [newAtt, mem_union, mem_filter, mem_singleton, not_mem_empty, iff_false]
    rintro (⟨rfl, hp | hp⟩ | ⟨hx, hx0, hp⟩)
    · exact hpu hp
    · exact hpu' hp
    · exact hE x hx hx0 hp
  obtain ⟨y, hyC, st', hg', hLb, hf, hlvN, hlvo, hact, -, hQo, hns⟩ :=
    hg.step {u} ∅ ∅ ∅ {0} (fun x hx => by rw [mem_singleton] at hx; subst hx; exact hN)
      (fun x hx => absurd hx (not_mem_empty x)) (empty_subset _)
      (disjoint_empty_right _) rootA rootB (fun k _ => by simp [rootA])
      (fun k hk k' hk' hne => by rw [mem_singleton] at hk hk'; omega)
      (fun _ => 0) (fun _ _ => mem_singleton_self 0)
      (fun x hx x' hx' _ => by rw [mem_singleton] at hx hx'; rw [hx, hx'])
      id (fun k hk => absurd hk (not_mem_empty k)) (fun k hk => absurd hk (not_mem_empty k))
      (fun _ _ k hk => absurd hk (not_mem_empty k))
      id (fun x hx => absurd hx (not_mem_empty x)) (fun x hx => absurd hx (not_mem_empty x))
      (fun x hx => absurd hx (not_mem_empty x))
      (fun y x => if x = u then y else st.f x)
      (fun y x hx => by rw [mem_singleton] at hx; simp [hx, rootA, rootB])
      (fun y x hx => absurd hx (not_mem_empty x))
      (fun y x hx _ => by rw [mem_singleton] at hx; simp [hx])
      (fun _ _ => 0) (gridIn lo hi g r)
      (by have := grid_lt (r := r) hg0 hC; simpa using this)
      (by
        intro y hy x _
        obtain ⟨hylo, -, -⟩ := mem_gridIn hg0 hy
        simp only [rootA, rootB]; linarith)
      (by intro y _; rw [hnew]; simp)
  obtain ⟨hylo, hyhi, hyr⟩ := mem_gridIn hg0 hyC
  refine ⟨y, hylo, hyhi, hyr, st', hg', by rw [hLb]; ext x; simp [or_comm], fun x hx => ⟨?_, hlvo x hx⟩,
    hlvN u (by simp), by rw [hf]; simp, by rw [hact, sdiff_empty, union_empty],
    funext fun k => hQo k (not_mem_empty k), by simpa using hns⟩
  rw [hf]
  have : x ≠ u := fun h' => hN.2.2 (h' ▸ hx)
  simp [this]

end LargeTrees.ManyLeaves.Anchor
