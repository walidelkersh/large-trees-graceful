import LargeTrees.ManyLeaves.Anchor.Forest
import LargeTrees.ManyLeaves.Anchor.Gadgets
import LargeTrees.ManyLeaves.Anchor.Setup

/-!
# Anchor: the detached phase

Paths are processed in the order `π` (lightest first). Path number `i` (from 1) works at scale
`i * u`: a detached label `c ∈ (60iu, 61iu)` at position 15, then for `i < R` a split of pending
entry `i` at positions 16–19 (`z ∈ (120iu, 121iu)`, new entries `2i`, `2i+1`), for `i = R` a triple
at positions 16–18; then the forest below is filled.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ}

/-! ### Forest fill with label bound and divisibility -/

theorem le_of_pow_mul_le {B x : ℤ} {n : ℕ} (hx : 0 ≤ x) (h : 3 ^ n * B ≤ x) : B ≤ x := by
  rcases le_total B 0 with hB | hB
  · exact hB.trans hx
  · exact (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))).trans h

set_option maxHeartbeats 1000000 in
/-- Labels a detached set `W`, with bounds `B ≤ f ≤ M` for the new
labels (a label is more than a third of its parent's) and the divisibility just below the tops. -/
theorem Good.fillB {h : ℕ} {st : St} (hg : Good s par h st) (W : Finset ℕ) (D : ℕ) (hDh : D ≤ h)
    (X : ℕ) (M B : ℤ) (hX : nseeds st + W.card ≤ X)
    (hW : ∀ v ∈ W, v ≠ 0 ∧ v < s ∧ v ∉ st.Lb ∧ par v < v)
    (hexit : ∀ v ∈ W, ∃ e ≤ D, par^[e] v ∉ W)
    (htop : ∀ v ∈ W, par v ∉ W → par v ∈ st.Lb ∧ par v ≠ 0 ∧ st.lv (par v) = 0 ∧
      (2 : ℤ) ^ D ∣ st.f (par v) ∧ need h X D ≤ st.f (par v) ∧ st.f (par v) ≤ M ∧
      3 ^ D * B ≤ st.f (par v))
    (hch : ∀ v ∈ st.Lb, v ≠ 0 → par v ∉ W)
    (hnh : ∀ v ∈ st.Lb, 0 < st.lv v → ∀ u ∈ W, par u ≠ par v) :
    ∃ st' : St, Good s par h st' ∧ st'.Lb = st.Lb ∪ W ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      nseeds st' ≤ nseeds st + W.card ∧
      ∀ v ∈ W, st'.f v ≤ M ∧ B ≤ st'.f v ∧ (par v ∉ W → (2 : ℤ) ^ (D - 1) ∣ st'.f v) := by
  classical
  let dep : ℕ → ℕ := fun v => if hv : ∃ m, par^[m] v ∉ W then Nat.find hv else 0
  have hsucc : ∀ v ∈ W, dep v = dep (par v) + 1 := by
    intro v hv
    obtain ⟨e, -, he⟩ := hexit v hv
    have h1 : ∃ m, par^[m] v ∉ W := ⟨e, he⟩
    have h2 : ∃ m, par^[m] (par v) ∉ W := by
      rcases e with _ | e
      · exact absurd hv he
      · exact ⟨e, he⟩
    simp only [dep, dif_pos h1, dif_pos h2]
    refine (Nat.find_eq_iff h1).2 ⟨Nat.find_spec h2, fun n hn => ?_⟩
    rcases n with _ | n
    · exact not_not.2 hv
    · exact Nat.find_min h2 (by omega)
  have hzero : ∀ v, v ∉ W → dep v = 0 := by
    intro v hv
    have h1 : ∃ m, par^[m] v ∉ W := ⟨0, hv⟩
    simp only [dep, dif_pos h1]
    exact (Nat.find_eq_zero h1).2 hv
  have hD : ∀ v ∈ W, dep v ≤ D := by
    intro v hv
    obtain ⟨e, he, hev⟩ := hexit v hv
    have h1 : ∃ m, par^[m] v ∉ W := ⟨e, hev⟩
    simp only [dep, dif_pos h1]
    exact (Nat.find_min' h1 hev).trans he
  clear_value dep
  -- label the children of `0, 1, …, m - 1` in turn
  have key : ∀ m : ℕ, ∃ st' : St, Good s par h st' ∧
      st'.Lb = st.Lb ∪ W.filter (fun v => par v < m) ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      nseeds st' ≤ nseeds st + (W.filter (fun v => par v < m)).card ∧
      ∀ v ∈ W, par v < m → st'.lv v ≤ dep v ∧ (2 : ℤ) ^ (D - dep v) ∣ st'.f v ∧
        need h X (D - dep v) ≤ st'.f v ∧ st'.f v ≤ M ∧ 3 ^ (D - dep v) * B ≤ st'.f v := by
    intro m
    induction m with
    | zero =>
      exact ⟨st, hg, by simp, fun v _ => ⟨rfl, rfl⟩, rfl, rfl, by simp,
        fun v _ hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨sm, hgm, hLm, hfom, ham, hQm, hnsm, hpm⟩ := ih
      set Ch := W.filter (fun v => par v = m) with hChdef
      have hsplit : W.filter (fun v => par v < m + 1) = W.filter (fun v => par v < m) ∪ Ch := by
        ext v
        simp only [mem_union, mem_filter, Ch, Nat.lt_add_one_iff, le_iff_lt_or_eq]
        tauto
      have hdisj : Disjoint (W.filter (fun v => par v < m)) Ch := by
        rw [disjoint_left]
        intro v h1 h2
        have a := (mem_filter.1 h1).2
        have b := (mem_filter.1 h2).2
        omega
      have hcard : (W.filter (fun v => par v < m + 1)).card =
          (W.filter (fun v => par v < m)).card + Ch.card := by
        rw [hsplit, card_union_of_disjoint hdisj]
      have hcardW : (W.filter (fun v => par v < m + 1)).card ≤ W.card := card_filter_le _ _
      by_cases hCe : Ch = ∅
      · refine ⟨sm, hgm, by rw [hLm, hsplit, hCe, union_empty], hfom, ham, hQm, ?_, ?_⟩
        · rw [hcard, hCe, card_empty]; omega
        · intro v hv hpv
          rcases Nat.lt_succ_iff_lt_or_eq.1 hpv with hlt | heq
          · exact hpm v hv hlt
          · exfalso
            have : v ∈ Ch := mem_filter.2 ⟨hv, heq⟩
            rw [hCe] at this
            exact not_mem_empty _ this
      obtain ⟨u0, hu0⟩ := nonempty_iff_ne_empty.2 hCe
      obtain ⟨hu0W, hpu0⟩ := mem_filter.1 hu0
      -- the parent `m` is labelled, with depth `d` (tops: `d = 0`)
      have hw : m ∈ sm.Lb ∧ m ≠ 0 ∧ sm.lv m ≤ dep m ∧ (2 : ℤ) ^ (D - dep m) ∣ sm.f m ∧
          need h X (D - dep m) ≤ sm.f m ∧ sm.f m ≤ M ∧ 3 ^ (D - dep m) * B ≤ sm.f m := by
        by_cases hmW : m ∈ W
        · obtain ⟨hm0, -, hmL, hpm'⟩ := hW m hmW
          exact ⟨by rw [hLm]; exact mem_union_right _ (mem_filter.2 ⟨hmW, hpm'⟩), hm0,
            hpm m hmW hpm'⟩
        · obtain ⟨hL, h0, hl0, hdv, hnd, hM, hB⟩ := htop u0 hu0W (by rw [hpu0]; exact hmW)
          rw [hpu0] at hL h0 hl0 hdv hnd hM hB
          rw [hzero m hmW, Nat.sub_zero, (hfom m hL).1, (hfom m hL).2]
          exact ⟨by rw [hLm]; exact mem_union_left _ hL, h0, hl0.le, hdv, hnd, hM, hB⟩
      have hdCh : ∀ u ∈ Ch, dep u = dep m + 1 := fun u hu => by
        obtain ⟨huW, hpu⟩ := mem_filter.1 hu
        rw [hsucc u huW, hpu]
      generalize dep m = d at hw hdCh
      obtain ⟨hmL, hm0, hlvm, hdvm, hndm, hMm, hBm⟩ := hw
      have hdD : d + 1 ≤ D := by
        have := hD u0 hu0W
        rwa [hdCh u0 hu0] at this
      obtain ⟨e, he⟩ : ∃ e, e + 1 = D - d := ⟨D - d - 1, by omega⟩
      rw [← he] at hdvm hndm hBm
      have hX' : nseeds sm + Ch.card ≤ X := by omega
      have hCh' : ∀ u ∈ Ch, u < s ∧ u ∉ sm.Lb ∧ par u = m := by
        intro u hu
        obtain ⟨huW, hpu⟩ := mem_filter.1 hu
        obtain ⟨-, hus, huL, -⟩ := hW u huW
        refine ⟨hus, ?_, hpu⟩
        rw [hLm, mem_union, mem_filter]
        rintro (h1 | ⟨-, h2⟩)
        · exact huL h1
        · omega
      have hch' : ∀ v ∈ sm.Lb, v ≠ 0 → par v ∉ Ch := by
        intro v hv hv0 hpv
        obtain ⟨hpvW, hppv⟩ := mem_filter.1 hpv
        rw [hLm, mem_union] at hv
        rcases hv with hv | hv
        · exact hch v hv hv0 hpvW
        · have h1 := (mem_filter.1 hv).2
          have h2 := (hW (par v) hpvW).2.2.2
          omega
      have hnh' : ∀ v ∈ sm.Lb, 0 < sm.lv v → par v ≠ m := by
        intro v hv hl hpv
        rw [hLm, mem_union] at hv
        rcases hv with hv | hv
        · rw [(hfom v hv).2] at hl
          exact hnh v hv hl u0 hu0W (by rw [hpu0, hpv])
        · have := (mem_filter.1 hv).2
          omega
      obtain ⟨st2, hg2, hL2, hfo2, ha2, hQ2, hns2, hprop⟩ :=
        Good.children (w := m) e Ch.card sm Ch rfl hgm hmL hm0 hCh' hch' hnh' hdvm
          (by omega) ((big_le_need h e _ X hX').trans hndm)
      refine ⟨st2, hg2, by rw [hL2, hLm, hsplit, union_assoc], ?_, by rw [ha2, ham],
        by rw [hQ2, hQm], by rw [hcard]; omega, ?_⟩
      · intro v hv
        have hv' : v ∈ sm.Lb := by rw [hLm]; exact mem_union_left _ hv
        rw [(hfo2 v hv').1, (hfo2 v hv').2]
        exact hfom v hv
      · intro v hv hpv
        rcases Nat.lt_succ_iff_lt_or_eq.1 hpv with hlt | heq
        · have hv' : v ∈ sm.Lb := by rw [hLm]; exact mem_union_right _ (mem_filter.2 ⟨hv, hlt⟩)
          rw [(hfo2 v hv').1, (hfo2 v hv').2]
          exact hpm v hv hlt
        · have hvC : v ∈ Ch := mem_filter.2 ⟨hv, heq⟩
          obtain ⟨a1, a2, a3, a4⟩ := hprop v hvC
          have hdv := hdCh v hvC
          have hDv : D - dep v = e := by omega
          rw [hDv]
          have h1 := need_succ h X e
          have h2 := need_nonneg h X e
          rw [pow_succ] at hBm
          exact ⟨by omega, a3, by linarith, by linarith, by linarith⟩
  obtain ⟨st', hg', hL, hfo, ha, hQ, hns, hp⟩ := key s
  have hlt : ∀ v ∈ W, par v < s := fun v hv => by obtain ⟨-, h1, -, h2⟩ := hW v hv; omega
  rw [filter_true_of_mem hlt] at hL hns
  refine ⟨st', hg', hL, hfo, ha, hQ, hns, fun v hv => ?_⟩
  obtain ⟨-, h2, h3, h4, h5⟩ := hp v hv (hlt v hv)
  refine ⟨h4, le_of_pow_mul_le ((need_nonneg _ _ _).trans h3) h5, fun hpv => ?_⟩
  rwa [hsucc v hv, hzero _ hpv] at h2

/-! ### Numerics -/

theorem num_step {R i s X : ℕ} {u F : ℤ} (hX : R * X ≤ 6 * (i * s)) (hR : 1 ≤ R) (hRs : R ≤ s)
    (hi : 1 ≤ i) (hF : F = R * u) (hu : kap * ((s : ℤ) + 1) ≤ F) :
    (2 : ℤ) ^ 21 * ((ncon 21 6 X : ℤ) + 2) < i * u ∧ need 21 X 21 ≤ i * u := by
  have hR' : (0 : ℤ) < R := by exact_mod_cast hR
  have hi' : (1 : ℤ) ≤ i := by exact_mod_cast hi
  have hiF : (R : ℤ) * (i * u) = i * F := by rw [hF]; ring
  have hX' : (R : ℤ) * X ≤ 6 * (i * s) := by exact_mod_cast hX
  have hRis : (R : ℤ) ≤ i * s := by
    exact_mod_cast hRs.trans (Nat.le_mul_of_pos_left s (by omega))
  have h1 : (i : ℤ) * (kap * (s + 1)) ≤ i * F := mul_le_mul_of_nonneg_left hu (by omega)
  have h2 : (i : ℤ) * (kap * (s + 1)) = kap * (i * s) + kap * i := by ring
  have hn1 : ((ncon 21 6 X : ℕ) : ℤ) = 264 * X + 792 := by unfold ncon; push_cast; ring
  have hn2 : ((ncon 21 2 X : ℕ) : ℤ) = 88 * X + 88 := by unfold ncon; push_cast; ring
  rw [h2] at h1
  rw [need, hn1, hn2]
  generalize (i : ℤ) * s = P at *
  generalize hY : (R : ℤ) * X = Y at *
  norm_num [kap] at h1
  constructor
  · refine lt_of_mul_lt_mul_left (a := (R : ℤ)) ?_ hR'.le
    rw [hiF, show (R : ℤ) * (2 ^ 21 * (264 * X + 792 + 2)) = 2 ^ 21 * (264 * (R * X) + 794 * R) by
      ring, hY]
    norm_num
    linarith
  · refine le_of_mul_le_mul_left (a := (R : ℤ)) ?_ hR'
    rw [hiF, show (R : ℤ) * (6 ^ 21 * (88 * X + 88 + 4)) = 6 ^ 21 * (88 * (R * X) + 92 * R) by
      ring, hY]
    norm_num
    linarith

theorem grid_mono {m n X : ℕ} {G : ℤ} (hm : m ≤ 6) (hn : n ≤ X)
    (hN : (2 : ℤ) ^ 21 * ((ncon 21 6 X : ℤ) + 2) < G) :
    (2 : ℤ) ^ 21 * ((ncon 21 m n : ℤ) + 2) < G := by
  have : ((ncon 21 m n : ℕ) : ℤ) ≤ (ncon 21 6 X : ℕ) := by
    exact_mod_cast (ncon_mono 21 m hn).trans (ncon_le_m hm)
  norm_num at hN ⊢
  linarith

/-! ### Structure of a new block -/

namespace Sel
variable {S : Sel s par}

theorem pos_Blk {k j : ℕ} (h1 : 15 ≤ j) (h2 : j < 20) : S.σ k j ∈ S.Blk k :=
  mem_union_left _ (mem_pos.2 ⟨j, h1, h2, rfl⟩)

theorem σ14_not_Blk {k k' : ℕ} (hk : k < S.R) (hk' : k' < S.R) : S.σ k' 14 ∉ S.Blk k := by
  intro h
  obtain ⟨j, h1, h2, he⟩ := mem_pos.1 (Blk_cov h (σ_cov hk' (by norm_num)))
  have := (S.hinj k hk j h2 k' hk' 14 (by norm_num) he).2
  omega

theorem Blk_par (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {k v : ℕ} (hk : k < S.R)
    (hv : v ∈ S.Blk k) : par v ∈ S.Blk k ∨ par v = S.σ k 14 := by
  rcases mem_union.1 hv with hv | hv
  · obtain ⟨j, h1, h2, rfl⟩ := mem_pos.1 hv
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [S.hch k hk j h2]
    rcases Nat.lt_or_ge j 15 with h | h
    · obtain rfl : j = 14 := by omega
      exact Or.inr rfl
    · exact Or.inl (pos_Blk h (by omega))
  · exact Or.inl (mem_union.2 (Wd_par hpar hv).symm)

theorem pos_succ (k n : ℕ) :
    S.pos k 15 (16 + n) = insert (S.σ k 15) ((range n).image fun i => S.σ k (16 + i)) := by
  ext x
  simp only [mem_pos, mem_insert, mem_image, mem_range]
  constructor
  · rintro ⟨j, h1, h2, rfl⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr ⟨j - 16, by omega, by rw [show 16 + (j - 16) = j by omega]⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨15, le_rfl, by omega, rfl⟩
    · exact ⟨16 + i, by omega, by omega, rfl⟩

theorem card_Blk {k : ℕ} (hk : k < S.R) : (S.Blk k).card = 5 + (S.Wd k).card := by
  have h1 : (S.pos k 15 20).card = 5 := by
    rw [pos, card_image_of_injOn]
    · simp
    · intro a ha b hb he
      simp only [coe_Ico, Set.mem_Ico] at ha hb
      exact (S.hinj k hk a ha.2 k hk b hb.2 he).2
  rw [Blk, card_union_of_disjoint, h1]
  rw [disjoint_left]
  exact fun x hx hx' => (mem_Wd.1 hx').2.1 (pos_cov hk le_rfl hx)

end Sel

open Sel

/-- Block `k` is untouched by the labelled set `L`. -/
structure FreshAt (S : Sel s par) (k : ℕ) (L : Finset ℕ) : Prop where
  new : ∀ x ∈ S.Blk k, x ∉ L
  up : ∀ x ∈ L, x ≠ 0 → par x ∉ S.Blk k
  prev : S.σ k 14 ∉ L

theorem freshAt (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {S : Sel s par} {π : ℕ → ℕ}
    (hπ : ∀ j < S.R, π j < S.R) (hπi : ∀ j < S.R, ∀ j' < S.R, π j = π j' → j = j')
    {LI : Finset ℕ} (hsub : LI ⊆ S.I) (hcl : ∀ v ∈ LI, v ≠ 0 → par v ∈ LI) {i : ℕ}
    (hi : i < S.R) : FreshAt S (π i) (LI ∪ (range i).biUnion fun j => S.Blk (π j)) := by
  have hk := hπ i hi
  have key : ∀ j < i, ∀ x ∈ S.Blk (π j), x ∉ S.Blk (π i) := fun j hj x hx hx' => by
    have := hπi j (hj.trans hi) i hi (Blk_inj (hπ j (hj.trans hi)) hk hx hx')
    omega
  refine ⟨fun x hx hL => ?_, fun x hL hx0 hp => ?_, fun hL => ?_⟩ <;>
    simp only [mem_union, mem_biUnion, mem_range] at hL <;> rcases hL with hL | ⟨j, hj, hL⟩
  · exact Blk_not_I hk hx (hsub hL)
  · exact key j hj x hL hx
  · exact Blk_not_I hk hp (hsub (hcl x hL hx0))
  · rcases Blk_par hpar (hπ j (hj.trans hi)) hL with h | h
    · exact key j hj _ h hp
    · rw [h] at hp
      exact σ14_not_Blk hk (hπ j (hj.trans hi)) hp
  · exact (S.hσ _ hk 14 (by norm_num)).2 (hsub hL)
  · exact σ14_not_Blk (hπ j (hj.trans hi)) hk hL

/-! ### The forest below a labelled block end -/

/-- Positions `15 ≤ j < m` (`m = 19, 20`) of path `k` are labelled: label the rest of the block. -/
theorem fill_block (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (S : Sel s par) {k m : ℕ}
    (hk : k < S.R) (hm : 19 ≤ m) (hm' : m ≤ 20) {L : Finset ℕ} (hfr : FreshAt S k L) {st : St}
    (hg : Good s par 21 st) (hL : st.Lb = L ∪ S.pos k 15 m) {X : ℕ} {M B : ℤ}
    (hnew : ∀ x ∈ S.pos k 15 m, st.lv x = 0 ∧ (2 : ℤ) ^ 21 ∣ st.f x ∧ need 21 X 21 ≤ st.f x ∧
      st.f x ≤ M ∧ 3 ^ 21 * B ≤ st.f x)
    (hX : nseeds st + (20 - m) + (S.Wd k).card ≤ X) :
    ∃ st' : St, Good s par 21 st' ∧ st'.Lb = L ∪ S.Blk k ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      nseeds st' ≤ X ∧ ∀ x ∈ S.Blk k, st'.f x ≤ M ∧ B ≤ st'.f x ∧
        (x ∈ S.Cov → (2 : ℤ) ^ 20 ∣ st'.f x) := by
  set W := S.pos k m 20 ∪ S.Wd k with hWdef
  have hWB : ∀ x ∈ W, x ∈ S.Blk k := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨j, h1, h2, rfl⟩ := mem_pos.1 hx
      exact pos_Blk (by omega) h2
    · exact mem_union_right _ hx
  have hBlk : S.pos k 15 m ∪ W = S.Blk k := by
    ext x
    constructor
    · intro hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨j, h1, h2, rfl⟩ := mem_pos.1 hx
        exact pos_Blk h1 (by omega)
      · exact hWB x hx
    · intro hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨j, h1, h2, rfl⟩ := mem_pos.1 hx
        rcases Nat.lt_or_ge j m with h | h
        · exact mem_union_left _ (mem_pos.2 ⟨j, h1, h, rfl⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_pos.2 ⟨j, h, h2, rfl⟩))
      · exact mem_union_right _ (mem_union_right _ hx)
  -- a covered position below `m` is not in `W`
  have hnW : ∀ j < m, S.σ k j ∉ W := by
    intro j hj hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨j', h1, h2, he⟩ := mem_pos.1 hx
      have := (S.hinj k hk j' h2 k hk j (by omega) he).2
      omega
    · exact (mem_Wd.1 hx).2.1 (σ_cov hk (by omega))
  have hcW : ∀ x ∈ W, x ∈ S.Cov → x = S.σ k 19 := by
    intro x hx hc
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨j, h1, h2, rfl⟩ := mem_pos.1 hx
      obtain rfl : j = 19 := by omega
      rfl
    · exact absurd hc (mem_Wd.1 hx).2.1
  have h18 : par (S.σ k 19) = S.σ k 18 := S.hch k hk 18 (by norm_num)
  have hparW : ∀ v ∈ W, par v ∈ S.Blk k := by
    intro v hv
    rcases mem_union.1 hv with hv' | hv'
    · rw [hcW v hv (pos_cov hk le_rfl hv'), h18]
      exact pos_Blk (by norm_num) (by norm_num)
    · exact mem_union.2 (Wd_par hpar hv').symm
  have hcard : W.card ≤ (20 - m) + (S.Wd k).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)
  have hold : ∀ v ∈ st.Lb, v ≠ 0 → par v ∉ W := by
    intro v hv hv0 hp
    rw [hL] at hv
    rcases mem_union.1 hv with hv | hv
    · exact hfr.up v hv hv0 (hWB _ hp)
    · obtain ⟨j, h1, h2, rfl⟩ := mem_pos.1 hv
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [S.hch k hk j (by omega)] at hp
      exact hnW j (by omega) hp
  obtain ⟨st', hg', hL', hfo, ha, hQ, hns, hnw⟩ := hg.fillB W 21 le_rfl X M B (by omega)
    (fun v hv => by
      obtain ⟨h1, h2⟩ := Blk_lt hk (hWB v hv)
      refine ⟨h2, h1, fun hv' => ?_, hpar v (by omega) h1⟩
      rw [hL] at hv'
      rcases mem_union.1 hv' with hv' | hv'
      · exact hfr.new v (hWB v hv) hv'
      · obtain ⟨j, -, h3, rfl⟩ := mem_pos.1 hv'
        exact hnW j h3 hv)
    (fun v hv => by
      have h19 : S.σ k 18 ∉ W := hnW 18 (by omega)
      by_cases hc : v ∈ S.Cov
      · refine ⟨1, by norm_num, ?_⟩
        rw [hcW v hv hc]
        simpa only [Function.iterate_one, h18] using h19
      · obtain ⟨e, he, hec⟩ := S.hexit v (Blk_lt hk (hWB v hv)).1 hc
        by_cases heW : par^[e] v ∈ W
        · refine ⟨e + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply', hcW _ heW hec, h18]
          exact h19
        · exact ⟨e, by omega, heW⟩)
    (fun v hv hp => by
      have h1 := hparW v hv
      have h2 : par v ∈ S.pos k 15 m := by
        rw [← hBlk] at h1
        exact (mem_union.1 h1).resolve_right hp
      obtain ⟨a, b, c, d, e⟩ := hnew _ h2
      exact ⟨by rw [hL]; exact mem_union_right _ h2, (Blk_lt hk h1).2, a, b, c, d, e⟩)
    hold
    (fun v hv hl u hu he => by
      rw [hL] at hv
      rcases mem_union.1 hv with hv | hv
      · have hv0 : v ≠ 0 := by rintro rfl; rw [hg.lv0] at hl; omega
        exact hfr.up v hv hv0 (he ▸ hparW u hu)
      · rw [(hnew v hv).1] at hl; omega)
  refine ⟨st', hg', by rw [hL', hL, union_assoc, hBlk], hfo, ha, hQ, by omega, fun x hx => ?_⟩
  rw [← hBlk] at hx
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨-, b, c, d, e⟩ := hnew x hx
    rw [(hfo x (by rw [hL]; exact mem_union_right _ hx)).1]
    exact ⟨d, le_of_pow_mul_le ((need_nonneg _ _ _).trans c) e,
      fun _ => (pow_dvd_pow 2 (by norm_num)).trans b⟩
  · obtain ⟨a, b, c⟩ := hnw x hx
    refine ⟨a, b, fun hc => c ?_⟩
    rw [hcW x hx hc, h18]
    exact hnW 18 (by omega)

/-! ### The two path gadgets -/

/-- Position 15 gets a detached label `c ∈ (60G, 61G)`. -/
theorem path_det (S : Sel s par) {k : ℕ} (hk : k < S.R) {st : St} (hg : Good s par 21 st)
    (hfr : FreshAt S k st.Lb) {X : ℕ} {G : ℤ} (hX : nseeds st ≤ X)
    (hN : (2 : ℤ) ^ 21 * ((ncon 21 6 X : ℤ) + 2) < G) :
    ∃ st' : St, Good s par 21 st' ∧ st'.Lb = insert (S.σ k 15) st.Lb ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ st'.lv (S.σ k 15) = 0 ∧
      60 * G < st'.f (S.σ k 15) ∧ st'.f (S.σ k 15) < 61 * G ∧
      (2 : ℤ) ^ 21 ∣ st'.f (S.σ k 15) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      nseeds st' ≤ nseeds st + 1 ∧
      (∀ i < 4, S.σ k (16 + i) ≠ 0 ∧ S.σ k (16 + i) < s ∧ S.σ k (16 + i) ∉ st'.Lb) ∧
      ∀ x ∈ st'.Lb, x ≠ 0 → ∀ i < 4, par x ≠ S.σ k (16 + i) := by
  have h15 : par (S.σ k 15) = S.σ k 14 := S.hch k hk 14 (by norm_num)
  have hB := pos_Blk (S := S) (k := k) (j := 15) le_rfl (by norm_num)
  obtain ⟨c, h1, h2, h3, st', hg', hL, ho, hl, hf, ha, hQ, hn⟩ :=
    hg.detached (S.σ k 15) ⟨(Blk_lt hk hB).2, (Blk_lt hk hB).1, hfr.new _ hB⟩
      (by rw [h15]; exact hfr.prev)
      (by rw [h15]; intro he
          have := (S.hinj k hk 14 (by norm_num) k hk 15 (by norm_num) he).2
          omega)
      (fun x hx hx0 he => hfr.up x hx hx0 (he ▸ hB)) (60 * G) (61 * G) (2 ^ 21) 0 (by norm_num)
      (by linarith) (by rw [show 61 * G - 60 * G = G by ring]; exact grid_mono (by norm_num) hX hN)
  rw [sub_zero] at h3
  refine ⟨st', hg', hL, ho, hl, by rw [hf]; exact h1, by rw [hf]; exact h2, by rw [hf]; exact h3,
    ha, hQ, hn, fun i hi => ?_, fun x hx hx0 i hi he => ?_⟩
  · have hB' := pos_Blk (S := S) (k := k) (j := 16 + i) (by omega) (by omega)
    refine ⟨(Blk_lt hk hB').2, (Blk_lt hk hB').1, fun hx => ?_⟩
    rw [hL] at hx
    rcases mem_insert.1 hx with he | hx
    · have := (S.hinj k hk _ (by omega) k hk 15 (by norm_num) he).2
      omega
    · exact hfr.new _ hB' hx
  · rw [hL] at hx
    rcases mem_insert.1 hx with rfl | hx
    · rw [h15] at he
      have := (S.hinj k hk 14 (by norm_num) k hk _ (by omega) he).2
      omega
    · exact hfr.up x hx hx0 (he ▸ pos_Blk (by omega) (by omega))

/-- Detached vertex and split of pending `j` at positions 15–19. -/
theorem path_split (S : Sel s par) {k : ℕ} (hk : k < S.R) {st : St} (hg : Good s par 21 st)
    (hfr : FreshAt S k st.Lb) {X : ℕ} {G F A : ℤ} (hGF : G ≤ F) (hA : 4096 * F ≤ A)
    (hX : nseeds st + 1 ≤ X) (hN : (2 : ℤ) ^ 21 * ((ncon 21 6 X : ℤ) + 2) < G) {j k₁ k₂ : ℕ}
    (hj : j ∈ st.act) (hk12 : k₁ ≠ k₂) (hk₁ : k₁ ∉ st.act) (hk₂ : k₂ ∉ st.act) {H t : ℤ}
    (hQj : st.Q j = (H, t)) (ht : 0 < t) (ht' : t ≤ 9 * F + 121 * G)
    (hgap : A - 18 * F - 242 * G ≤ H - t) (hH : H ≤ A) (hdH : (2 : ℤ) ^ 21 ∣ H)
    (hdt : (2 : ℤ) ^ 21 ∣ t) :
    ∃ (c z : ℤ) (st' : St), Good s par 21 st' ∧ st'.Lb = st.Lb ∪ S.pos k 15 20 ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧
      (∀ x ∈ S.pos k 15 20, st'.lv x = 0 ∧ (2 : ℤ) ^ 21 ∣ st'.f x ∧ 2 * G ≤ st'.f x ∧
        st'.f x ≤ A) ∧
      st'.f (S.σ k 15) = c ∧ st'.f (S.σ k 16) = z ∧ st'.f (S.σ k 17) = z + t ∧
      60 * G < c ∧ c < 61 * G ∧ 120 * G < z ∧ z < 121 * G ∧ (2 : ℤ) ^ 21 ∣ c ∧ (2 : ℤ) ^ 21 ∣ z ∧
      st'.act = (st.act \ {j}) ∪ {k₁, k₂} ∧ st'.Q k₁ = (H - (z + t), z) ∧
      st'.Q k₂ = (H - (z - c), z + t) ∧ (∀ i, i ≠ k₁ → i ≠ k₂ → st'.Q i = st.Q i) ∧
      nseeds st' ≤ nseeds st + 7 := by
  obtain ⟨sa, hga, hLa, hoa, hla, hc1, hc2, hdc, haa, hQa, hna, hnew, hup⟩ :=
    path_det S hk hg hfr (by omega) hN
  obtain ⟨z, hz1, hz2, hdz, st', hg', hL, ho, hl, f0, f1, f2, f3, ha, hq1, hq2, hqo, hn⟩ :=
    hga.split (fun i => S.σ k (16 + i)) (S.σ k 15) j k₁ k₂
      (fun i hi i' hi' he => by
        have := (S.hinj k hk _ (by omega) k hk _ (by omega) he).2
        omega)
      hnew (by rw [hLa]; exact mem_insert_self _ _) (S.hch k hk 15 (by norm_num))
      (fun i hi => S.hch k hk (16 + i) (by omega))
      (fun x hx hx0 hp => by
        obtain ⟨i, hi, he⟩ := mem_image.1 hp
        exact hup x hx hx0 i (mem_range.1 hi) he.symm)
      (by rw [haa]; exact hj) hk12 (by rw [haa]; exact hk₁) (by rw [haa]; exact hk₂)
      (120 * G) (121 * G) (2 ^ 21) 0 (by norm_num) (by linarith) (by linarith)
      (by rw [hQa, hQj]; exact ht) (by rw [hQa, hQj]; show 121 * G + t ≤ H; linarith)
      (by rw [show 121 * G - 120 * G = G by ring]; exact grid_mono le_rfl (by omega) hN)
  rw [hQa, hQj] at f1 f2 hq1 hq2
  rw [sub_zero] at hdz
  have h15 : S.σ k 15 ∈ sa.Lb := by rw [hLa]; exact mem_insert_self _ _
  have hf15 := ho _ h15
  refine ⟨sa.f (S.σ k 15), z, st', hg', ?_, ?_, ?_, hf15.1, f0, f1, hc1, hc2, hz1, hz2, hdc, hdz,
    by rw [ha, haa], hq1, hq2, fun i h1 h2 => by rw [hqo i h1 h2, hQa], by omega⟩
  · rw [hL, hLa, pos_succ k 4, insert_union, union_insert]
  · intro x hx
    have hx' : x ∈ sa.Lb := by rw [hLa]; exact mem_insert_of_mem hx
    rw [(ho x hx').1, (ho x hx').2]
    exact hoa x hx
  · intro x hx
    rw [show 20 = 16 + 4 from rfl, pos_succ, mem_insert, mem_image] at hx
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · rw [hf15.1, hf15.2]
      exact ⟨hla, hdc, by linarith, by linarith⟩
    · have hi4 := mem_range.1 hi
      refine ⟨hl i hi4, ?_⟩
      interval_cases i
      · rw [f0]; exact ⟨hdz, by linarith, by linarith⟩
      · rw [f1]; exact ⟨dvd_add hdz hdt, by linarith, by linarith⟩
      · rw [f2]; exact ⟨hdH, by linarith, hH⟩
      · rw [f3]; exact ⟨dvd_sub hdz hdc, by linarith, by linarith⟩

/-- Detached vertex and triple at positions 15–18. -/
theorem path_triple (S : Sel s par) {k : ℕ} (hk : k < S.R) {st : St} (hg : Good s par 21 st)
    (hfr : FreshAt S k st.Lb) {X : ℕ} {F A : ℤ} (hA : 4096 * F ≤ A)
    (hX : nseeds st + 1 ≤ X) (hN : (2 : ℤ) ^ 21 * ((ncon 21 6 X : ℤ) + 2) < F) :
    ∃ st' : St, Good s par 21 st' ∧ st'.Lb = st.Lb ∪ S.pos k 15 19 ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧
      (∀ x ∈ S.pos k 15 19, st'.lv x = 0 ∧ (2 : ℤ) ^ 21 ∣ st'.f x ∧ 2 * F ≤ st'.f x ∧
        st'.f x ≤ A) ∧
      st'.f (S.σ k 15) ≤ 61 * F ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      nseeds st' ≤ nseeds st + 4 := by
  obtain ⟨sa, hga, hLa, hoa, hla, hc1, hc2, hdc, haa, hQa, hna, hnew, hup⟩ :=
    path_det S hk hg hfr (by omega) hN
  have hd1 := Int.ediv_mul_le (sa.f (S.σ k 15)) (show (4 : ℤ) ≠ 0 by norm_num)
  have hd2 := Int.ediv_mul_le (sa.f (S.σ k 15)) (show (3 : ℤ) ≠ 0 by norm_num)
  have hd3 := Int.lt_ediv_add_one_mul_self (sa.f (S.σ k 15)) (show (0 : ℤ) < 4 by norm_num)
  have hd4 := Int.lt_ediv_add_one_mul_self (sa.f (S.σ k 15)) (show (0 : ℤ) < 3 by norm_num)
  obtain ⟨a, ha1, ha2, hda, st', hg', hL, ho, hl, f0, f1, f2, ha, hQ, hn⟩ :=
    hga.triple (fun i => S.σ k (16 + i)) (S.σ k 15)
      (fun i hi i' hi' he => by
        have := (S.hinj k hk _ (by omega) k hk _ (by omega) he).2
        omega)
      (fun i hi => hnew i (by omega)) (by rw [hLa]; exact mem_insert_self _ _)
      (S.hch k hk 15 (by norm_num)) (fun i hi => S.hch k hk (16 + i) (by omega))
      (fun x hx hx0 hp => by
        obtain ⟨i, hi, he⟩ := mem_image.1 hp
        have := mem_range.1 hi
        exact hup x hx hx0 i (by omega) he.symm)
      (sa.f (S.σ k 15) / 4) (sa.f (S.σ k 15) / 3) (2 ^ 21) 0 (by norm_num) (by omega) (by omega)
      ((grid_mono (by norm_num) (by omega) hN).trans (by omega))
  rw [sub_zero] at hda
  have h15 : S.σ k 15 ∈ sa.Lb := by rw [hLa]; exact mem_insert_self _ _
  have hf15 := ho _ h15
  refine ⟨st', hg', ?_, ?_, ?_, by rw [hf15.1]; exact hc2.le, by rw [ha, haa], by rw [hQ, hQa],
    by omega⟩
  · rw [hL, hLa, pos_succ k 3, insert_union, union_insert]
  · intro x hx
    have hx' : x ∈ sa.Lb := by rw [hLa]; exact mem_insert_of_mem hx
    rw [(ho x hx').1, (ho x hx').2]
    exact hoa x hx
  · intro x hx
    rw [show 19 = 16 + 3 from rfl, pos_succ, mem_insert, mem_image] at hx
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · rw [hf15.1, hf15.2]
      exact ⟨hla, hdc, by linarith, by linarith⟩
    · have hi3 := mem_range.1 hi
      refine ⟨hl i hi3, ?_⟩
      interval_cases i
      · rw [f0]; exact ⟨hda, by omega, by omega⟩
      · rw [f1]; exact ⟨dvd_sub hdc hda, by omega, by omega⟩
      · rw [f2]; exact ⟨dvd_sub hdc (hda.mul_left 2), by omega, by omega⟩

/-! ### Invariant -/

/-- State after `i` processed paths, without the pending pairs; `f₀` is the start labelling. -/
structure DInv (S : Sel s par) (π : ℕ → ℕ) (F A B : ℤ) (f₀ : ℕ → ℤ) (LI : Finset ℕ) (i : ℕ)
    (st : St) : Prop where
  good : Good s par 21 st
  lb : st.Lb = LI ∪ (range i).biUnion fun j => S.Blk (π j)
  old : ∀ v ∈ LI, st.f v = f₀ v
  lv0 : ∀ v ∈ LI, st.lv v = 0
  dvd : ∀ v ∈ st.Lb, v ∈ S.Cov → (2 : ℤ) ^ 20 ∣ st.f v
  ends : ∀ j < i, st.f (S.σ (π j) 15) ≤ 61 * F
  le : ∀ v ∈ st.Lb, st.f v ≤ A
  low : ∀ j < i, S.R ≤ 2 * (j + 1) → ∀ v ∈ S.Blk (π j), B ≤ st.f v
  cnt : nseeds st ≤ 3 + 2 * i + ∑ j ∈ range i, (S.Blk (π j)).card

/-- Pending pair `k` at scale `k * u`. -/
def Ent (F A u : ℤ) (st : St) (k : ℕ) : Prop :=
  0 < (st.Q k).2 ∧ (st.Q k).2 ≤ 9 * F + 121 * (k * u) ∧
  A - 18 * F - 242 * (k * u) ≤ (st.Q k).1 - (st.Q k).2 ∧ (st.Q k).1 ≤ A ∧
  (2 : ℤ) ^ 21 ∣ (st.Q k).1 ∧ (2 : ℤ) ^ 21 ∣ (st.Q k).2 ∧ (∃ x ∈ st.Lb, st.f x = (st.Q k).2) ∧
  (k = 1 → 8 * F < (st.Q k).2) ∧ (2 ≤ k → 120 * (((k / 2 : ℕ) : ℤ) * u) < (st.Q k).2)

/-- After a path gadget (`st₁`), the forest fill gives the invariant for `i + 1`. -/
theorem DInv.fill (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {S : Sel s par} {π : ℕ → ℕ}
    {F A B : ℤ} {f₀ : ℕ → ℤ} {LI : Finset ℕ} {i : ℕ} {st : St} (hI : DInv S π F A B f₀ LI i st) (hk : π i < S.R)
    (hfr : FreshAt S (π i) st.Lb) {m : ℕ} (hm : 19 ≤ m) (hm' : m ≤ 20) {st₁ : St}
    (hg : Good s par 21 st₁) (hL : st₁.Lb = st.Lb ∪ S.pos (π i) 15 m)
    (ho : ∀ x ∈ st.Lb, st₁.f x = st.f x ∧ st₁.lv x = st.lv x) {G : ℤ}
    (hnew : ∀ x ∈ S.pos (π i) 15 m, st₁.lv x = 0 ∧ (2 : ℤ) ^ 21 ∣ st₁.f x ∧ 2 * G ≤ st₁.f x ∧
      st₁.f x ≤ A)
    (hG : need 21 (3 + 2 * (i + 1) + ∑ j ∈ range (i + 1), (S.Blk (π j)).card) 21 ≤ G)
    (hB : S.R ≤ 2 * (i + 1) → 3 ^ 21 * B ≤ 2 * G)
    (h15 : st₁.f (S.σ (π i) 15) ≤ 61 * F) (hn : nseeds st₁ + (20 - m) ≤ nseeds st + 7) :
    ∃ st' : St, DInv S π F A B f₀ LI (i + 1) st' ∧ st'.act = st₁.act ∧ st'.Q = st₁.Q ∧
      ∀ v ∈ st₁.Lb, v ∈ st'.Lb ∧ st'.f v = st₁.f v := by
  have hcnt := hI.cnt
  have hsum := sum_range_succ (fun j => (S.Blk (π j)).card) i
  have hcB := card_Blk hk
  have hG0 := (need_nonneg _ _ _).trans hG
  obtain ⟨st', hg', hL', ho', ha, hQ, hns, hN⟩ := fill_block hpar S hk hm hm' hfr hg hL
    (B := if S.R ≤ 2 * (i + 1) then B else 0) (fun x hx => by
      obtain ⟨a, b, c, d⟩ := hnew x hx
      refine ⟨a, b, hG.trans (by linarith), d, ?_⟩
      split_ifs with h
      · exact (hB h).trans c
      · linarith) (by omega)
  have hsub1 : ∀ v ∈ st.Lb, v ∈ st₁.Lb := fun v hv => by rw [hL]; exact mem_union_left _ hv
  have hold : ∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v := fun v hv => by
    rw [(ho' v (hsub1 v hv)).1, (ho' v (hsub1 v hv)).2]; exact ho v hv
  have hLI : ∀ v ∈ LI, v ∈ st.Lb := fun v hv => by rw [hI.lb]; exact mem_union_left _ hv
  have hp15 : S.σ (π i) 15 ∈ st₁.Lb := by
    rw [hL]; exact mem_union_right _ (mem_pos.2 ⟨15, le_rfl, by omega, rfl⟩)
  refine ⟨st', ⟨hg', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hns⟩, ha, hQ, fun v hv => ⟨?_, (ho' v hv).1⟩⟩
  · rw [hL', hI.lb, range_succ, biUnion_insert, union_assoc, union_comm (S.Blk (π i))]
  · intro v hv; rw [(hold v (hLI v hv)).1]; exact hI.old v hv
  · intro v hv; rw [(hold v (hLI v hv)).2]; exact hI.lv0 v hv
  · intro v hv hc
    rw [hL'] at hv
    rcases mem_union.1 hv with hv | hv
    · rw [(hold v hv).1]; exact hI.dvd v hv hc
    · exact (hN v hv).2.2 hc
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have : S.σ (π j) 15 ∈ st.Lb := by
        rw [hI.lb]
        exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj, pos_Blk le_rfl (by norm_num)⟩)
      rw [(hold _ this).1]; exact hI.ends j hj
    · rw [(ho' _ hp15).1]; exact h15
  · intro v hv
    rw [hL'] at hv
    rcases mem_union.1 hv with hv | hv
    · rw [(hold v hv).1]; exact hI.le v hv
    · exact (hN v hv).1
  · intro j hj hjR v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have : v ∈ st.Lb := by
        rw [hI.lb]; exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj, hv⟩)
      rw [(hold v this).1]; exact hI.low j hj hjR v hv
    · simpa only [if_pos hjR] using (hN v hv).2.1
  · rw [hL']
    rw [hL] at hv
    rcases mem_union.1 hv with hv | hv
    · exact mem_union_left _ hv
    · obtain ⟨j, h1, h2, rfl⟩ := mem_pos.1 hv
      exact mem_union_right _ (pos_Blk h1 (by omega))

/-- One path with a split of pending `i + 1`. -/
theorem DInv.split (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {S : Sel s par} {π : ℕ → ℕ}
    {F A B u : ℤ} {f₀ : ℕ → ℤ} {LI : Finset ℕ} {i : ℕ} {st : St} (hI : DInv S π F A B f₀ LI i st) (hk : π i < S.R)
    (hfr : FreshAt S (π i) st.Lb) (hG : 0 < ((i + 1 : ℕ) : ℤ) * u)
    (hGF : ((i + 1 : ℕ) : ℤ) * u ≤ F) (hA : 4096 * F ≤ A)
    (hB : S.R ≤ 2 * (i + 1) → 3 ^ 21 * B ≤ 2 * (((i + 1 : ℕ) : ℤ) * u))
    (hnum : (2 : ℤ) ^ 21 * ((ncon 21 6 (3 + 2 * (i + 1) +
        ∑ j ∈ range (i + 1), (S.Blk (π j)).card) : ℤ) + 2) < ((i + 1 : ℕ) : ℤ) * u ∧
      need 21 (3 + 2 * (i + 1) + ∑ j ∈ range (i + 1), (S.Blk (π j)).card) 21 ≤
        ((i + 1 : ℕ) : ℤ) * u)
    (hact : st.act = Ico (i + 1) (2 * (i + 1))) (hE : ∀ k ∈ st.act, Ent F A u st k) :
    ∃ st' : St, DInv S π F A B f₀ LI (i + 1) st' ∧ st'.act = Ico (i + 2) (2 * (i + 2)) ∧
      ∀ k ∈ st'.act, Ent F A u st' k := by
  have hsum := sum_range_succ (fun j => (S.Blk (π j)).card) i
  have hcnt := hI.cnt
  have hj : i + 1 ∈ st.act := by rw [hact, mem_Ico]; omega
  obtain ⟨e1, e2, e3, e4, e5, e6, -, -, -⟩ := hE _ hj
  obtain ⟨c, z, st₁, hg, hL, ho, hnew, f15, f16, f17, hc1, hc2, hz1, hz2, hdc, hdz, ha, hq1, hq2,
    hqo, hn⟩ := path_split S hk hI.good hfr hGF hA (by omega) hnum.1 hj
      (k₁ := 2 * (i + 1)) (k₂ := 2 * (i + 1) + 1) (by omega) (by rw [hact, mem_Ico]; omega)
      (by rw [hact, mem_Ico]; omega) rfl e1 e2 e3 e4 e5 e6
  obtain ⟨st', hI', ha', hQ', ho'⟩ := hI.fill hpar hk hfr (by norm_num) le_rfl hg hL ho hnew hnum.2
    hB (by rw [f15]; linarith) (by omega)
  have hmem : ∀ j, 15 ≤ j → j < 20 → S.σ (π i) j ∈ st₁.Lb := fun j h1 h2 => by
    rw [hL]; exact mem_union_right _ (mem_pos.2 ⟨j, h1, h2, rfl⟩)
  have hact' : st'.act = Ico (i + 2) (2 * (i + 2)) := by
    rw [ha', ha, hact]; ext k
    simp only [mem_union, mem_sdiff, mem_Ico, mem_singleton, mem_insert]; omega
  refine ⟨st', hI', hact', fun k hk' => ?_⟩
  have hu2 : ((2 * (i + 1) : ℕ) : ℤ) * u = 2 * (((i + 1 : ℕ) : ℤ) * u) := by push_cast; ring
  have hu3 : ((2 * (i + 1) + 1 : ℕ) : ℤ) * u = 2 * (((i + 1 : ℕ) : ℤ) * u) + u := by
    push_cast; ring
  have hu0 : 0 < u := (mul_pos_iff_of_pos_left (by positivity)).1 hG
  by_cases h1 : k = 2 * (i + 1)
  · subst h1
    have hx := ho' _ (hmem 16 (by norm_num) (by norm_num))
    rw [Ent, hQ', hq1, hu2, show 2 * (i + 1) / 2 = i + 1 by omega]
    generalize ((i + 1 : ℕ) : ℤ) * u = G at *
    dsimp only
    exact ⟨by linarith, by linarith, by linarith, by linarith, dvd_sub e5 (dvd_add hdz e6), hdz,
      ⟨_, hx.1, hx.2.trans f16⟩, fun h => by omega, fun _ => hz1⟩
  by_cases h2 : k = 2 * (i + 1) + 1
  · subst h2
    have hx := ho' _ (hmem 17 (by norm_num) (by norm_num))
    rw [Ent, hQ', hq2, hu3, show (2 * (i + 1) + 1) / 2 = i + 1 by omega]
    generalize ((i + 1 : ℕ) : ℤ) * u = G at *
    dsimp only
    exact ⟨by linarith, by linarith, by linarith, by linarith, dvd_sub e5 (dvd_sub hdz hdc),
      dvd_add hdz e6, ⟨_, hx.1, hx.2.trans f17⟩, fun h => by omega, fun _ => by linarith⟩
  · have hk0 : k ∈ st.act := by
      rw [hact'] at hk'; rw [hact]; rw [mem_Ico] at hk' ⊢; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, ⟨x, hx, hxf⟩, a8, a9⟩ := hE k hk0
    have hx1 : x ∈ st₁.Lb := by rw [hL]; exact mem_union_left _ hx
    rw [Ent, hQ', hqo k h1 h2]
    exact ⟨a1, a2, a3, a4, a5, a6, ⟨x, (ho' x hx1).1, by rw [(ho' x hx1).2, (ho x hx).1, hxf]⟩,
      a8, a9⟩

theorem detached_phase (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (S : Sel s par)
    (hR : 1 ≤ S.R) (hRs : S.R ≤ s) (s' : ℕ) (hs' : s ≤ s') (π : ℕ → ℕ)
    (hπ : ∀ j < S.R, π j < S.R) (hπi : ∀ j < S.R, ∀ j' < S.R, π j = π j' → j = j')
    (hπs : ∀ k < S.R, ∃ j < S.R, π j = k)
    (hW : ∀ i ≤ S.R, S.R * ∑ j ∈ range i, (S.Blk (π j)).card ≤ i * s')
    (u F A B : ℤ) (hF : F = S.R * u) (hu : kap * ((s' : ℤ) + 1) ≤ F)
    (hA : 4096 * F ≤ A) (hB : 3 ^ 21 * B ≤ F)
    (LI : Finset ℕ) (h0 : 0 ∈ LI) (hsub : LI ⊆ S.I) (hcl : ∀ v ∈ LI, v ≠ 0 → par v ∈ LI)
    (hrest : ∀ v ∈ S.I, v ∉ LI → par v = 0)
    (st : St) (hg : Good s par 21 st) (hLb : st.Lb = LI)
    (hbig : ∀ v ∈ LI, v ≠ 0 → F ≤ st.f v)
    (hcov : ∀ v ∈ LI, st.lv v = 0 ∧ (2 : ℤ) ^ 21 ∣ st.f v)
    (hle : ∀ v ∈ LI, st.f v ≤ A)
    (hact : st.act = {1})
    (ht1 : 8 * F < (st.Q 1).2) (ht2 : (st.Q 1).2 ≤ 9 * F) (hH1 : (st.Q 1).1 ≤ A)
    (hgap : A - 18 * F ≤ (st.Q 1).1 - (st.Q 1).2)
    (hdH : (2 : ℤ) ^ 21 ∣ (st.Q 1).1) (hdt : (2 : ℤ) ^ 21 ∣ (st.Q 1).2)
    (hlab : ∃ x ∈ st.Lb, st.f x = (st.Q 1).2) (hns : nseeds st ≤ 3) :
    ∃ st' : St, Mid S F A LI st' ∧ (∀ v ∈ LI, st'.f v = st.f v) ∧
      ∀ j < S.R, S.R ≤ 2 * (j + 1) → ∀ v ∈ S.Blk (π j), B ≤ st'.f v := by
  have hF0 : 0 < F := lt_of_lt_of_le (by unfold kap; positivity) hu
  have hR0 : (0 : ℤ) < S.R := by exact_mod_cast hR
  have hu0 : 0 < u := (mul_pos_iff_of_pos_left hR0).1 (hF ▸ hF0)
  have hnum : ∀ i < S.R, (2 : ℤ) ^ 21 * ((ncon 21 6 (3 + 2 * (i + 1) +
        ∑ j ∈ range (i + 1), (S.Blk (π j)).card) : ℤ) + 2) < ((i + 1 : ℕ) : ℤ) * u ∧
      need 21 (3 + 2 * (i + 1) + ∑ j ∈ range (i + 1), (S.Blk (π j)).card) 21 ≤
        ((i + 1 : ℕ) : ℤ) * u := by
    intro i hi
    refine num_step ?_ hR (hRs.trans hs') (by omega) hF hu
    have h1 := hW (i + 1) hi
    have h2 : (i + 1) * S.R ≤ (i + 1) * s' := Nat.mul_le_mul_left _ (hRs.trans hs')
    rw [Nat.mul_add]
    nlinarith
  have hfresh : ∀ i < S.R, ∀ st', DInv S π F A B st.f LI i st' → FreshAt S (π i) st'.Lb :=
    fun i hi st' hI => by rw [hI.lb]; exact freshAt hpar hπ hπi hsub hcl hi
  -- the first `R - 1` paths
  have key : ∀ i < S.R, ∃ st' : St, DInv S π F A B st.f LI i st' ∧ st'.act = Ico (i + 1) (2 * (i + 1)) ∧
      ∀ k ∈ st'.act, Ent F A u st' k := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨st, ⟨hg, by simpa using hLb, fun _ _ => rfl, fun v hv => (hcov v hv).1,
        fun v hv _ => (pow_dvd_pow 2 (by norm_num)).trans (hcov v (hLb ▸ hv)).2,
        fun j hj => absurd hj (Nat.not_lt_zero _), fun v hv => hle v (hLb ▸ hv),
        fun j hj => absurd hj (Nat.not_lt_zero _), by simpa using hns⟩,
        by rw [hact]; rfl, fun k hk => ?_⟩
      rw [hact, mem_singleton] at hk
      subst hk
      refine ⟨by linarith, ?_, ?_, hH1, hdH, hdt, hlab, fun _ => ht1, fun h => by omega⟩ <;>
        push_cast <;> linarith
    | succ i ih =>
      intro hi
      obtain ⟨st₀, hI, ha, hE⟩ := ih (by omega)
      have hi' : i < S.R := by omega
      refine hI.split hpar (hπ i hi') (hfresh i hi' _ hI) (by positivity) ?_ hA (fun h => ?_) (hnum i hi') ha hE
      · rw [hF]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hu0.le
      · refine hB.trans ?_
        rw [hF, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu0.le
  -- the last path
  obtain ⟨n, hn⟩ : ∃ n, S.R = n + 1 := ⟨S.R - 1, by omega⟩
  have hnR : n < S.R := by omega
  obtain ⟨st₀, hI, ha, hE⟩ := key n hnR
  have hnu := hnum n hnR
  rw [← hn, ← hF] at hnu
  have hsum := sum_range_succ (fun j => (S.Blk (π j)).card) n
  have hcnt := hI.cnt
  obtain ⟨st₁, hg₁, hL₁, ho₁, hnew, h15, ha₁, hQ₁, hn₁⟩ := path_triple S (hπ n hnR) hI.good
    (hfresh n hnR _ hI) hA (by rw [hn]; omega) hnu.1
  obtain ⟨st', hI', ha', hQ', ho'⟩ := hI.fill hpar (hπ n hnR) (hfresh n hnR _ hI) le_rfl
    (by norm_num) hg₁ hL₁ ho₁ hnew (by rw [← hn]; exact hnu.2)
    (fun _ => by linarith) h15 (by omega)
  rw [← hn] at hI' ha
  have hact' : st'.act = Ico S.R (2 * S.R) := by rw [ha', ha₁, ha]
  refine ⟨st', ⟨hI'.good, ?_, h0, hsub, hcl, hrest, fun v hv hv0 => by
    rw [hI'.old v hv]; exact hbig v hv hv0, hI'.lv0, hI'.dvd, ?_, hI'.le, hact', ?_, ?_⟩,
    hI'.old, hI'.low⟩
  · rw [hI'.lb]
    congr 1
    ext x
    simp only [mem_biUnion, mem_range]
    constructor
    · rintro ⟨j, hj, hx⟩; exact ⟨π j, hπ j hj, hx⟩
    · rintro ⟨k, hk, hx⟩
      obtain ⟨j, hj, rfl⟩ := hπs k hk
      exact ⟨j, hj, hx⟩
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := hπs k hk
    exact hI'.ends j hj
  · intro k hk
    rw [ha', ha₁] at hk
    obtain ⟨a1, a2, a3, a4, a5, a6, ⟨x, hx, hxf⟩, a8, a9⟩ := hE k hk
    rw [ha, mem_Ico] at hk
    have hx1 : x ∈ st₁.Lb := by rw [hL₁]; exact mem_union_left _ hx
    have hku : (k : ℤ) * u ≤ 2 * F := by
      rw [hF, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.2.le) hu0.le
    have ht8 : 8 * F < (st₀.Q k).2 := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exact a8 (by omega)
      · refine lt_of_le_of_lt ?_ (a9 h)
        have h1 : (S.R : ℤ) ≤ 15 * ((k / 2 : ℕ) : ℤ) := by
          have : S.R ≤ 15 * (k / 2) := by omega
          exact_mod_cast this
        have h2 := mul_le_mul_of_nonneg_right h1 hu0.le
        rw [hF]; linarith
    rw [EntOK, hQ', hQ₁]
    have hp : (2 : ℤ) ^ 20 ∣ 2 ^ 21 := pow_dvd_pow 2 (by norm_num)
    exact ⟨ht8, by linarith, a4, by linarith, hp.trans a5, hp.trans a6, x, (ho' x hx1).1,
      by rw [(ho' x hx1).2, (ho₁ x hx).1, hxf]⟩
  · have h1 : (st'.Lb.filter fun v => v ≠ 0 ∧ st'.lv v = 0).card ≤ s :=
      (card_le_card fun v hv => mem_range.2 (hI'.good.mem v (mem_filter.1 hv).1)).trans
        (card_range s).le
    rw [nseeds, hact', Nat.card_Ico]
    omega

end LargeTrees.ManyLeaves.Anchor
