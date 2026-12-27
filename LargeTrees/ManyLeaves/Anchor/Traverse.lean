import LargeTrees.ManyLeaves.Anchor.Forest
import LargeTrees.ManyLeaves.Anchor.Gadgets
import LargeTrees.ManyLeaves.Anchor.Setup

/-!
# Anchor: the traversal

From a `Mid` state: label the remaining root children in `(3F, 4F)`; for `k = 0, …, R-1` label
positions 0–14 of path `k`, consuming pending entry `R + k` (triple, close, connection, or close,
triple, connection); then fill everything that is left as one terminal forest.

* `Lbk S k a`, `TInv`: labelled set and invariant after paths `< k` and `a` positions of path `k`.
* `TInv.triple`, `TInv.close`, `TInv.conn`: the gadgets on this invariant; `trav_step`: one path.
* `Mid.trav`: phase 1; `Good.fill_le`, `Good.fillW_le`: forest fill with label bounds.

Helper lemmas are private so that names cannot clash with `ManyLeaves/Anchor/Detached.lean`.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ}

/-! ### Numerics -/

private theorem num_grid {F : ℤ} (hF : kap * ((s : ℤ) + 1) ≤ F) {m X : ℕ} (hm : m ≤ 7) (hX : X ≤ 4 * s + 3)
    {g : ℤ} (hg : g ≤ 2 ^ 21) : 4 * (g * ((ncon 21 m X : ℤ) + 2)) < F := by
  have h1 : ncon 21 m X ≤ 1232 * s + 2002 := by
    refine (ncon_le_m hm).trans ((ncon_mono 21 7 hX).trans ?_)
    unfold ncon; omega
  have h2 : (ncon 21 m X : ℤ) + 2 ≤ 2004 * ((s : ℤ) + 1) := by
    have : (ncon 21 m X : ℤ) ≤ 1232 * s + 2002 := by exact_mod_cast h1
    linarith
  have h3 : g * ((ncon 21 m X : ℤ) + 2) ≤ 2 ^ 21 * (2004 * ((s : ℤ) + 1)) :=
    mul_le_mul hg h2 (by positivity) (by norm_num)
  unfold kap at hF
  linarith

private theorem F_big {F : ℤ} (hF : kap * ((s : ℤ) + 1) ≤ F) : 1000 ≤ F := by
  unfold kap at hF
  linarith

private theorem num_need {F : ℤ} (hF : kap * ((s : ℤ) + 1) ≤ F) : need 21 (5 * s + 3) 20 ≤ F := by
  have h1 : ((ncon 21 2 (5 * s + 3) : ℕ) : ℤ) = 440 * s + 352 := by
    unfold ncon; push_cast; ring
  unfold need
  unfold kap at hF
  rw [h1]
  linarith

/-! ### The labelled set of the traversal -/

/-- Labelled set of the traversal: paths before `k` done, and `a` positions of path `k`. -/
noncomputable def Lbk (S : Sel s par) (k a : ℕ) : Finset ℕ :=
  S.I ∪ (range S.R).biUnion S.Blk ∪ (range k).biUnion (fun k' => S.pos k' 0 15) ∪ S.pos k 0 a

variable {S : Sel s par}

private theorem mem_Lbk {k a x : ℕ} : x ∈ Lbk S k a ↔ x ∈ S.I ∨ (∃ k' < S.R, x ∈ S.Blk k') ∨
    (∃ k' < k, ∃ i < 15, S.σ k' i = x) ∨ ∃ i < a, S.σ k i = x := by
  simp [Lbk, Sel.mem_pos, or_assoc]

private theorem Lbk_succ (k : ℕ) : Lbk S (k + 1) 0 = Lbk S k 15 := by
  ext x
  simp only [mem_Lbk, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro (h | h | ⟨k', h | rfl, h'⟩ | ⟨i, hi, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨k', h, h'⟩))
    · exact Or.inr (Or.inr (Or.inr h'))
    · omega
  · rintro (h | h | ⟨k', h, h'⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨k', Or.inl h, h'⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨k, Or.inr rfl, h⟩))

private theorem Lbk_add (k a m : ℕ) :
    Lbk S k a ∪ (range m).image (fun i => S.σ k (a + i)) = Lbk S k (a + m) := by
  ext x
  simp only [mem_union, mem_Lbk, mem_image, mem_range]
  constructor
  · rintro ((h | h | h | ⟨i, hi, h⟩) | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a + i, by omega, h⟩))
  · rintro (h | h | h | ⟨i, hi, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · by_cases hia : i < a
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨i, hia, h⟩)))
      · exact Or.inr ⟨i - a, by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact h⟩

private theorem Blk_σ {k i : ℕ} (h1 : 15 ≤ i) (h2 : i < 20) : S.σ k i ∈ S.Blk k :=
  mem_union_left _ (Sel.mem_pos.2 ⟨i, h1, h2, rfl⟩)

/-- Positions not yet reached are unlabelled. -/
private theorem new_not {k a i : ℕ} (hk : k < S.R) (hai : a ≤ i) (hi : i < 15) : S.σ k i ∉ Lbk S k a := by
  rw [mem_Lbk]
  rintro (h | ⟨k', hk', h⟩ | ⟨k', hk', i', hi', h⟩ | ⟨i', hi', h⟩)
  · exact (S.hσ k hk i (by omega)).2 h
  · obtain ⟨j, hj, hj', h⟩ := Sel.mem_pos.1 (Sel.Blk_cov h (Sel.σ_cov hk (by omega)))
    have := S.hinj k' hk' j hj' k hk i (by omega) h
    omega
  · have := S.hinj k' (by omega) i' (by omega) k hk i (by omega) h
    omega
  · have := S.hinj k hk i' (by omega) k hk i (by omega) h
    omega

/-- Parent of a block vertex: in the block, or position 14 below position 15. -/
private theorem Blk_par (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {k x : ℕ} (hk : k < S.R)
    (hx : x ∈ S.Blk k) : par x ∈ S.Blk k ∨ x = S.σ k 15 ∧ par x = S.σ k 14 := by
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨j, hj, hj', rfl⟩ := Sel.mem_pos.1 hx
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [S.hch k hk j hj']
    rcases Nat.lt_or_ge j 15 with h | h
    · obtain rfl : j = 14 := by omega
      exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl (Blk_σ h (by omega))
  · exact Or.inl (mem_union.2 (Sel.Wd_par hpar hx).symm)

/-- No labelled vertex hangs from an unreached position, except position 15 from position 14. -/
private theorem par_old (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {k a i x : ℕ} (hk : k < S.R)
    (hai : a ≤ i) (hi : i < 15) (hx : x ∈ Lbk S k a) (hx0 : x ≠ 0) (hpx : par x = S.σ k i) :
    x = S.σ k 15 ∧ i = 14 := by
  have hnI := (S.hσ k hk i (by omega)).2
  rcases mem_Lbk.1 hx with h | ⟨k', hk', h⟩ | ⟨k', hk', i', hi', rfl⟩ | ⟨i', hi', rfl⟩
  · exact absurd (hpx ▸ S.hcl x h hx0) hnI
  · rcases Blk_par hpar hk' h with h | ⟨rfl, h⟩
    · exact absurd (mem_Lbk.2 (Or.inr (Or.inl ⟨k', hk', hpx ▸ h⟩))) (new_not (a := i) hk le_rfl hi)
    · obtain ⟨rfl, rfl⟩ := S.hinj k' hk' 14 (by omega) k hk i (by omega) (h.symm.trans hpx)
      exact ⟨rfl, rfl⟩
  · exfalso
    rcases i' with _ | i'
    · rcases S.htop k' (by omega) with h | ⟨k'', hk'', j, hj, h⟩
      · exact hnI (hpx ▸ h)
      · have := S.hinj k'' (by omega) j hj k hk i (by omega) (h.symm.trans hpx)
        omega
    · have := S.hinj k' (by omega) i' (by omega) k hk i (by omega)
        ((S.hch k' (by omega) i' (by omega)).symm.trans hpx)
      omega
  · exfalso
    rcases i' with _ | i'
    · rcases S.htop k hk with h | ⟨k'', hk'', j, hj, h⟩
      · exact hnI (hpx ▸ h)
      · have := S.hinj k'' (by omega) j hj k hk i (by omega) (h.symm.trans hpx)
        omega
    · have := S.hinj k hk i' (by omega) k hk i (by omega)
        ((S.hch k hk i' (by omega)).symm.trans hpx)
      omega

private theorem top_mem {k : ℕ} (hk : k < S.R) :
    par (S.σ k 0) ∈ Lbk S k 0 ∧ par (S.σ k 0) ∈ S.Cov ∧ par (S.σ k 0) ≠ 0 := by
  refine ⟨?_, Sel.par_cov (Sel.σ_cov hk (by omega)) (Sel.σ_ne hk (by omega)), fun h =>
    (S.hσ k hk 0 (by omega)).2 (S.hroot _ (S.hσ k hk 0 (by omega)).1 h)⟩
  rcases S.htop k hk with h | ⟨k', hk', i, hi, h⟩
  · exact mem_Lbk.2 (Or.inl h)
  · rw [h, mem_Lbk]
    by_cases hi' : i < 15
    · exact Or.inr (Or.inr (Or.inl ⟨k', hk', i, hi', rfl⟩))
    · exact Or.inr (Or.inl ⟨k', by omega, Blk_σ (by omega) hi⟩)

/-! ### Traversal invariant -/

/-- State during the traversal: paths before `k` done, `a` positions of path `k` labelled, pending
entries `R + j, …, 2R - 1` left. -/
structure TInv (S : Sel s par) (F A : ℤ) (k a j : ℕ) (st : St) : Prop where
  good : Good s par 21 st
  lb : st.Lb = Lbk S k a
  act : st.act = Ico (S.R + j) (2 * S.R)
  ent : ∀ e ∈ st.act, EntOK F A st e
  le : ∀ v ∈ st.Lb, st.f v ≤ A
  dvd : ∀ v ∈ st.Lb, v ∈ S.Cov → (2 : ℤ) ^ 20 ∣ st.f v
  pre : ∀ v ∈ st.Lb, (v ∈ S.I ∨ ∃ k' < S.R, ∃ i < 15, S.σ k' i = v) →
    st.lv v = 0 ∧ (v ≠ 0 → F ≤ st.f v)
  ends : ∀ k' < S.R, st.lv (S.σ k' 15) = 0 ∧ st.f (S.σ k' 15) ≤ 61 * F
  cnt : S.R ≤ 3 * s + 3
  hole : ∀ k' < k, HoleOK S F A st.f k'

variable {F A : ℤ} {st : St} {k a j : ℕ}

private theorem HoleOK.congr {f f' : ℕ → ℤ} (h : HoleOK S F A f k)
    (hf : ∀ i, 9 ≤ i → i ≤ 15 → f' (S.σ k i) = f (S.σ k i)) : HoleOK S F A f' k := by
  unfold HoleOK at *
  rw [hf 9 (by omega) (by omega), hf 10 (by omega) (by omega), hf 11 (by omega) (by omega),
    hf 12 (by omega) (by omega), hf 13 (by omega) (by omega), hf 14 (by omega) (by omega),
    hf 15 (by omega) (by omega)]
  exact h

private theorem nseeds_le (hg : Good s par 21 st) : nseeds st ≤ s + st.act.card :=
  Nat.add_le_add_right ((card_filter_le _ _).trans
    ((card_le_card fun v hv => mem_range.2 (hg.mem v hv)).trans (card_range s).le)) _

private theorem TInv.nseeds (hT : TInv S F A k a j st) : nseeds st ≤ 4 * s + 3 := by
  have h1 := nseeds_le hT.good
  have h2 := hT.cnt
  rw [hT.act, Nat.card_Ico] at h1
  omega

private theorem TInv.end_mem (hT : TInv S F A k a j st) {k' : ℕ} (hk' : k' < S.R) : S.σ k' 15 ∈ st.Lb := by
  rw [hT.lb]; exact mem_Lbk.2 (Or.inr (Or.inl ⟨k', hk', Blk_σ (by omega) (by omega)⟩))

private theorem EntOK.mono {st st' : St} {e : ℕ} (h : EntOK F A st e) (hL : st.Lb ⊆ st'.Lb)
    (hold : ∀ x ∈ st.Lb, st'.f x = st.f x) (hQ : st'.Q = st.Q) : EntOK F A st' e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, x, hx, hf⟩ := h
  rw [EntOK, hQ]
  exact ⟨h1, h2, h3, h4, h5, h6, x, hL hx, by rw [hold x hx, hf]⟩

/-- Labelling `m` more positions of path `k` keeps the invariant. -/
private theorem TInv.ext {st' : St} {m j' : ℕ} (hT : TInv S F A k a j st)
    (hk : k < S.R) (hj : j ≤ j') (hg : Good s par 21 st')
    (hlb : st'.Lb = st.Lb ∪ (range m).image fun i => S.σ k (a + i))
    (hold : ∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x)
    (hlv : ∀ i < m, st'.lv (S.σ k (a + i)) = 0)
    (hf : ∀ i < m, F ≤ st'.f (S.σ k (a + i)) ∧ st'.f (S.σ k (a + i)) ≤ A ∧
      (2 : ℤ) ^ 20 ∣ st'.f (S.σ k (a + i)))
    (hact : st'.act = Ico (S.R + j') (2 * S.R)) (hQ : st'.Q = st.Q) :
    TInv S F A k (a + m) j' st' := by
  have hsub : st.Lb ⊆ st'.Lb := by rw [hlb]; exact subset_union_left
  have hcase : ∀ v ∈ st'.Lb, v ∈ st.Lb ∨ ∃ i < m, S.σ k (a + i) = v := by
    intro v hv
    rw [hlb] at hv
    simpa using hv
  refine ⟨hg, by rw [hlb, hT.lb, Lbk_add], hact, fun e he => ?_, fun v hv => ?_, fun v hv hc => ?_,
    fun v hv hc => ?_, fun k' hk' => ?_, hT.cnt, fun k' hk' => (hT.hole k' hk').congr fun i _ hi =>
      (hold _ ?_).1⟩
  · refine (hT.ent e ?_).mono hsub (fun x hx => (hold x hx).1) hQ
    rw [hact, mem_Ico] at he
    rw [hT.act, mem_Ico]; omega
  · rcases hcase v hv with hv | ⟨i, hi, rfl⟩
    · rw [(hold v hv).1]; exact hT.le v hv
    · exact (hf i hi).2.1
  · rcases hcase v hv with hv | ⟨i, hi, rfl⟩
    · rw [(hold v hv).1]; exact hT.dvd v hv hc
    · exact (hf i hi).2.2
  · rcases hcase v hv with hv | ⟨i, hi, rfl⟩
    · rw [(hold v hv).1, (hold v hv).2]; exact hT.pre v hv hc
    · exact ⟨hlv i hi, fun _ => (hf i hi).1⟩
  · have := hold _ (hT.end_mem hk')
    rw [this.1, this.2]; exact hT.ends k' hk'
  · rcases Nat.lt_or_ge i 15 with h | h
    · rw [hT.lb]; exact mem_Lbk.2 (Or.inr (Or.inr (Or.inl ⟨k', hk', i, h, rfl⟩)))
    · obtain rfl : i = 15 := by omega
      exact hT.end_mem (hk'.trans hk)

/-- Side conditions of the path gadgets on positions `a, …, a + m - 1`. -/
private theorem TInv.side (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hT : TInv S F A k a j st) (hk : k < S.R)
    {m : ℕ} (ham : a + m ≤ 15) :
    (∀ i < m, ∀ i' < m, S.σ k (a + i) = S.σ k (a + i') → i = i') ∧
    (∀ i < m, S.σ k (a + i) ≠ 0 ∧ S.σ k (a + i) < s ∧ S.σ k (a + i) ∉ st.Lb) ∧
    (∀ i, i + 1 < m → par (S.σ k (a + (i + 1))) = S.σ k (a + i)) ∧
    (∀ x ∈ st.Lb, x ≠ 0 → par x ∈ (range m).image (fun i => S.σ k (a + i)) →
      x = S.σ k 15 ∧ a + m = 15) := by
  refine ⟨fun i hi i' hi' h => ?_, fun i hi => ⟨Sel.σ_ne hk (by omega),
    (S.hσ k hk _ (by omega)).1, ?_⟩, fun i hi => S.hch k hk (a + i) (by omega),
    fun x hx hx0 hpx => ?_⟩
  · have := S.hinj k hk _ (by omega) k hk _ (by omega) h
    omega
  · rw [hT.lb]; exact new_not hk (by omega) (by omega)
  · obtain ⟨i, hi, h⟩ := mem_image.1 hpx
    rw [mem_range] at hi
    rw [hT.lb] at hx
    have := par_old hpar hk (by omega) (by omega) hx hx0 h.symm
    exact ⟨this.1, by omega⟩

private theorem TInv.triple (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hF : kap * ((s : ℤ) + 1) ≤ F)
    (hT : TInv S F A k a j st) (hk : k < S.R) (ha : a + 3 ≤ 14) {w : ℕ} (hw : w ∈ st.Lb)
    (hwC : w ∈ S.Cov) (hp : par (S.σ k a) = w) (lo hi : ℤ) (h1 : F ≤ lo + 1)
    (h2 : 2 * hi + F ≤ st.f w) (h3 : F < 4 * (hi - lo)) :
    ∃ b : ℤ, ∃ st' : St, lo < b ∧ b < hi ∧ (2 : ℤ) ^ 20 ∣ b ∧ TInv S F A k (a + 3) j st' ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x) ∧ st'.f (S.σ k (a + 2)) = st.f w - 2 * b ∧ st'.Q = st.Q := by
  have hF0 := F_big hF
  have hnum := num_grid hF (show 3 ≤ 7 by norm_num) hT.nseeds (show (2 : ℤ) ^ 20 ≤ 2 ^ 21 by norm_num)
  obtain ⟨s1, s2, s3, s4⟩ := hT.side hpar hk (m := 3) (by omega)
  have hle := hT.le w hw
  have hdv := hT.dvd w hw hwC
  obtain ⟨b, hb1, hb2, hb3, st', hg', hLb, hold, hlv, f0, f1, f2, hact, hQ, -⟩ :=
    hT.good.triple (fun i => S.σ k (a + i)) w s1 s2 hw hp s3
      (fun x hx hx0 hpx => by have := (s4 x hx hx0 hpx).2; omega) lo hi (2 ^ 20) 0 (by norm_num)
      (by omega) (by omega) (by linarith only [hnum, h3])
  rw [sub_zero] at hb3
  refine ⟨b, st', hb1, hb2, hb3, hT.ext hk le_rfl hg' hLb hold hlv ?_
    (hact.trans hT.act) hQ, fun x hx => (hold x hx).1, f2, hQ⟩
  have d1 := dvd_sub hdv hb3
  have d2 := dvd_sub hdv (hb3.mul_left 2)
  intro i hi
  interval_cases i
  · rw [f0]; exact ⟨by omega, by omega, hb3⟩
  · rw [f1]; exact ⟨by omega, by omega, d1⟩
  · rw [f2]; exact ⟨by omega, by omega, d2⟩

private theorem close_dvd {p t H c v : ℤ} (hp : (2 : ℤ) ^ 20 ∣ p) (ht : (2 : ℤ) ^ 20 ∣ t)
    (hH : (2 : ℤ) ^ 20 ∣ H) (hc : (2 : ℤ) ^ 20 ∣ c) (hv : (2 : ℤ) ^ 21 ∣ v - (H - p - 2 * t - c)) :
    (2 : ℤ) ^ 20 ∣ v ∧ (2 : ℤ) ^ 21 ∣ H - (p + 2 * t + 3 * v) - c := by
  norm_num at *
  omega

set_option maxHeartbeats 1000000 in
private theorem TInv.close (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hF : kap * ((s : ℤ) + 1) ≤ F)
    (hAF : 4096 * F ≤ A) (hT : TInv S F A k a k st) (hk : k < S.R) (ha : a + 7 ≤ 14) {w : ℕ} (hw : w ∈ st.Lb)
    (hwC : w ∈ S.Cov) (hp : par (S.σ k a) = w) (hp0 : 0 < st.f w) (hp1 : st.f w ≤ 100 * F)
    (hpt : st.f w ≠ (st.Q (S.R + k)).2) (c : ℤ) (hc : (2 : ℤ) ^ 20 ∣ c) :
    ∃ st' : St, TInv S F A k (a + 7) (k + 1) st' ∧ (∀ x ∈ st.Lb, st'.f x = st.f x) ∧
      A - 886 * F ≤ st'.f (S.σ k (a + 6)) ∧ (2 : ℤ) ^ 21 ∣ st'.f (S.σ k (a + 6)) - c := by
  have hF0 := F_big hF
  have hnum := num_grid hF (show 7 ≤ 7 by norm_num) hT.nseeds le_rfl
  obtain ⟨s1, s2, s3, s4⟩ := hT.side hpar hk (m := 7) (by omega)
  have hdv := hT.dvd w hw hwC
  have hact0 : S.R + k ∈ st.act := by rw [hT.act, mem_Ico]; omega
  obtain ⟨t1, t2, t3, t4, dH, dt, -⟩ := hT.ent _ hact0
  obtain ⟨v, hv1, hv2, hv3, st', hg', hLb, hold, hlv, f0, f1, f2, f3, f4, f5, f6, hact, hQ, -⟩ :=
    hT.good.close (fun i => S.σ k (a + i)) w (S.R + k) s1 s2 hw hp s3
      (fun x hx hx0 hpx => by have := (s4 x hx hx0 hpx).2; omega) hact0 (10 * F) (11 * F) (2 ^ 21)
      ((st.Q (S.R + k)).1 - st.f w - 2 * (st.Q (S.R + k)).2 - c) (by norm_num) (by omega) hp0
      (by omega) hpt (by omega) (by linarith only [hnum, hF0])
  obtain ⟨dv, d6⟩ := close_dvd hdv dt dH hc hv3
  generalize st.f w = p at *
  generalize (st.Q (S.R + k)).1 = H at *
  generalize (st.Q (S.R + k)).2 = t at *
  have e0 := dvd_add (dvd_add hdv dt) dv
  have e1 := dvd_add (dvd_add hdv dt) (dv.mul_left 2)
  have e3 := dvd_add dt dv
  have e4 := dvd_add (dvd_add hdv (dt.mul_left 2)) (dv.mul_left 3)
  have e6 := dvd_sub dH e4
  refine ⟨st', hT.ext hk (by omega) hg' hLb hold hlv ?_ ?_ hQ,
    fun x hx => (hold x hx).1, by rw [f6]; omega, by rw [f6]; exact d6⟩
  · intro i hi
    interval_cases i
    · rw [f0]; exact ⟨by omega, by omega, e0⟩
    · rw [f1]; exact ⟨by omega, by omega, e1⟩
    · rw [f2]; exact ⟨by omega, by omega, dv⟩
    · rw [f3]; exact ⟨by omega, by omega, e3⟩
    · rw [f4]; exact ⟨by omega, by omega, e4⟩
    · rw [f5]; exact ⟨by omega, by omega, dH⟩
    · rw [f6]; exact ⟨by omega, by omega, e6⟩
  · rw [hact, hT.act]
    ext x
    simp only [mem_sdiff, mem_Ico, mem_singleton]
    omega

private theorem TInv.conn (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hF : kap * ((s : ℤ) + 1) ≤ F)
    (hAF : 4096 * F ≤ A) (hT : TInv S F A k 10 j st) (hk : k < S.R) (hU : A - 890 * F ≤ st.f (S.σ k 9))
    (hd : (2 : ℤ) ^ 21 ∣ st.f (S.σ k 9) - st.f (S.σ k 15)) :
    ∃ st' : St, TInv S F A k 15 j st' ∧ (∀ x ∈ st.Lb, st'.f x = st.f x) ∧ HoleOK S F A st'.f k := by
  have hF0 := F_big hF
  have hnum := num_grid hF (show 5 ≤ 7 by norm_num) hT.nseeds (show (2 : ℤ) ^ 20 ≤ 2 ^ 21 by norm_num)
  obtain ⟨s1, s2, s3, s4⟩ := hT.side hpar hk (m := 5) (by omega)
  have hw : S.σ k 9 ∈ st.Lb := by
    rw [hT.lb]; exact mem_Lbk.2 (Or.inr (Or.inr (Or.inr ⟨9, by omega, rfl⟩)))
  have he := hT.end_mem hk
  have he0 : S.σ k 15 ≠ 0 := Sel.σ_ne hk (by omega)
  have hle := hT.le _ hw
  have hc0 := hT.good.pos _ he he0
  have hc1 := (hT.ends k hk).2
  have dc := hT.dvd _ he (Sel.σ_cov hk (by omega))
  have dU := hT.dvd _ hw (Sel.σ_cov hk (by omega))
  obtain ⟨q, hq⟩ := hd
  have hS : st.f (S.σ k 9) = st.f (S.σ k 15) + 2 * (2 ^ 20 * q) := by
    rw [← sub_eq_iff_eq_add', hq]; ring
  have dT : (2 : ℤ) ^ 20 ∣ 2 ^ 20 * q := dvd_mul_right _ _
  generalize (2 : ℤ) ^ 20 * q = T at *
  obtain ⟨Y, hY1, hY2, hY3, st', hg', hLb, hold, hlv, f0, f1, f2, f3, f4, hact, hQ, -⟩ :=
    hT.good.connect (fun i => S.σ k (10 + i)) (S.σ k 9) (S.σ k 15) T s1 s2 hw
      (S.hch k hk 9 (by omega)) s3 he he0 (S.hch k hk 14 (by omega))
      (fun x hx hx0 hpx => (s4 x hx hx0 hpx).1) (T / 3 + 1) (2 * T / 3) (2 ^ 20) 0 (by norm_num)
      hc0 hS (by omega) (by omega) (by omega)
  rw [sub_zero] at hY3
  have hH : HoleOK S F A st'.f k := by
    unfold HoleOK
    rw [(hold _ hw).1, (hold _ he).1]
    exact ⟨hc0, hc1, by omega, T, Y, hS, by omega, by omega, f0, f1, f2, f3, f4⟩
  generalize st.f (S.σ k 9) = U at *
  generalize st.f (S.σ k 15) = c at *
  have e1 := dvd_sub dU hY3
  have e2 := dvd_sub dU (hY3.mul_left 2)
  have e3 := dvd_sub dT hY3
  have e4 := dvd_sub (dvd_add dc dT) hY3
  refine ⟨st', hT.ext (m := 5) hk le_rfl hg' hLb hold hlv ?_ (hact.trans hT.act) hQ,
    fun x hx => (hold x hx).1, hH⟩
  intro i hi
  interval_cases i
  · rw [f0]; exact ⟨by omega, by omega, hY3⟩
  · rw [f1]; exact ⟨by omega, by omega, e1⟩
  · rw [f2]; exact ⟨by omega, by omega, e2⟩
  · rw [f3]; exact ⟨by omega, by omega, e3⟩
  · rw [f4]; exact ⟨by omega, by omega, e4⟩

private theorem trav_step (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hF : kap * ((s : ℤ) + 1) ≤ F)
    (hAF : 4096 * F ≤ A) (hT : TInv S F A k 0 k st) (hk : k < S.R) :
    ∃ st' : St, TInv S F A (k + 1) 0 (k + 1) st' ∧ ∀ x ∈ st.Lb, st'.f x = st.f x := by
  suffices h : ∃ st' : St, TInv S F A k 15 (k + 1) st' ∧ (∀ x ∈ st.Lb, st'.f x = st.f x) ∧
      HoleOK S F A st'.f k by
    obtain ⟨st', h, hold, hH⟩ := h
    refine ⟨st', { h with lb := by rw [h.lb, Lbk_succ], hole := fun k' hk' => ?_ }, hold⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h' | rfl
    · exact h.hole k' h'
    · exact hH
  have hF0 := F_big hF
  obtain ⟨hw, hwC, hw0⟩ := top_mem (S := S) hk
  rw [← hT.lb] at hw
  have hp0 := hT.good.pos _ hw hw0
  have hent := hT.ent (S.R + k) (by rw [hT.act, mem_Ico]; omega)
  have he := hT.end_mem hk
  have dc := hT.dvd _ he (Sel.σ_cov hk (by omega))
  by_cases hA : 100 * F < st.f (par (S.σ k 0)) ∨ st.f (par (S.σ k 0)) = (st.Q (S.R + k)).2
  · -- triple, close, connection
    have h1 : ∃ b : ℤ, ∃ st1 : St, (2 : ℤ) ^ 20 ∣ b ∧ TInv S F A k 3 k st1 ∧
        (∀ x ∈ st.Lb, st1.f x = st.f x) ∧ st1.f (S.σ k 2) = st.f (par (S.σ k 0)) - 2 * b ∧
        0 < st1.f (S.σ k 2) ∧ st1.f (S.σ k 2) ≤ 100 * F ∧ st1.Q = st.Q := by
      by_cases hB : 100 * F < st.f (par (S.σ k 0))
      · obtain ⟨b, st1, hb1, hb2, hb3, hT1, hold, hf, hQ⟩ := hT.triple hpar hF hk (by omega) hw hwC rfl
          ((st.f (par (S.σ k 0)) - 50 * F) / 2) ((st.f (par (S.σ k 0)) - 40 * F) / 2)
          (by omega) (by omega) (by omega)
        exact ⟨b, st1, hb3, hT1, hold, hf, by rw [hf]; omega, by rw [hf]; omega, hQ⟩
      · have hp8 : 8 * F < st.f (par (S.σ k 0)) := by
          rw [hA.resolve_left hB]; exact hent.1
        obtain ⟨b, st1, hb1, hb2, hb3, hT1, hold, hf, hQ⟩ := hT.triple hpar hF hk (by omega) hw hwC rfl
          (st.f (par (S.σ k 0)) / 4) (st.f (par (S.σ k 0)) / 3)
          (by omega) (by omega) (by omega)
        exact ⟨b, st1, hb3, hT1, hold, hf, by rw [hf]; omega, by rw [hf]; omega, hQ⟩
    obtain ⟨b, st1, -, hT1, hold1, -, hp1, hp2, hQ1⟩ := h1
    have hm2 : S.σ k 2 ∈ st1.Lb := by
      rw [hT1.lb]; exact mem_Lbk.2 (Or.inr (Or.inr (Or.inr ⟨2, by omega, rfl⟩)))
    have hsub : st.Lb ⊆ st1.Lb := by
      rw [hT.lb, hT1.lb, ← Lbk_add k 0 3]; exact subset_union_left
    have hpt : st1.f (S.σ k 2) ≠ (st1.Q (S.R + k)).2 := by
      rw [hQ1]
      intro h
      obtain ⟨-, -, -, -, -, -, x, hx, hfx⟩ := hent
      have := hT1.good.inj hm2 (hsub hx) (by rw [h, hold1 x hx, hfx])
      rw [← this, hT.lb] at hx
      exact new_not hk (by omega) (by omega) hx
    obtain ⟨st2, hT2, hold2, hU, hd⟩ := hT1.close hpar hF hAF hk (by omega) hm2
      (Sel.σ_cov hk (by omega)) (S.hch k hk 2 (by omega)) hp1 hp2 hpt _ dc
    have hsub2 : st1.Lb ⊆ st2.Lb := by
      rw [hT1.lb, hT2.lb, ← Lbk_add k 3 7]; exact subset_union_left
    obtain ⟨st3, hT3, hold3, hH⟩ := hT2.conn hpar hF hAF hk
      (by simp only [Nat.reduceAdd] at hU; linarith) (by rw [hold2 _ (hsub he), hold1 _ he]; exact hd)
    exact ⟨st3, hT3, fun x hx => by
      rw [hold3 x (hsub2 (hsub hx)), hold2 x (hsub hx), hold1 x hx], hH⟩
  · -- close, triple, connection
    push_neg at hA
    obtain ⟨st1, hT1, hold1, hU, hd⟩ := hT.close hpar hF hAF hk (by omega) hw hwC rfl hp0 hA.1 hA.2 _ dc
    have hsub : st.Lb ⊆ st1.Lb := by
      rw [hT.lb, hT1.lb, ← Lbk_add k 0 7]; exact subset_union_left
    have hm6 : S.σ k 6 ∈ st1.Lb := by
      rw [hT1.lb]; exact mem_Lbk.2 (Or.inr (Or.inr (Or.inr ⟨6, by omega, rfl⟩)))
    simp only [Nat.reduceAdd] at hU hd
    obtain ⟨b, st2, hb1, hb2, hb3, hT2, hold2, hf, -⟩ := hT1.triple hpar hF hk (by omega) hm6
      (Sel.σ_cov hk (by omega)) (S.hch k hk 6 (by omega)) F (2 * F) (by omega) (by omega) (by omega)
    simp only [Nat.reduceAdd] at hf
    have hsub2 : st1.Lb ⊆ st2.Lb := by
      rw [hT1.lb, hT2.lb, ← Lbk_add k 7 3]; exact subset_union_left
    obtain ⟨st3, hT3, hold3, hH⟩ := hT2.conn hpar hF hAF hk (by rw [hf]; linarith)
      (by rw [hold2 _ (hsub he), hold1 _ he, hf]; norm_num at *; omega)
    exact ⟨st3, hT3, fun x hx => by
      rw [hold3 x (hsub2 (hsub hx)), hold2 x (hsub hx), hold1 x hx], hH⟩

/-! ### Phase 1: the remaining root children -/

private theorem Mid.lb_sub {LI : Finset ℕ} (hm : Mid S F A LI st) : st.Lb ⊆ Lbk S 0 0 := by
  intro x hx
  rw [hm.lb] at hx
  rcases mem_union.1 hx with h | h
  · exact mem_Lbk.2 (Or.inl (hm.sub h))
  · exact mem_Lbk.2 (Or.inr (Or.inl (by simpa using h)))

private theorem Mid.roots (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hF : kap * ((s : ℤ) + 1) ≤ F)
    (hAF : 4096 * F ≤ A) {LI : Finset ℕ} (hm : Mid S F A LI st) (T : Finset ℕ) (hT : T ⊆ S.I \ LI) :
    ∃ st' : St, Good s par 21 st' ∧ st'.Lb = st.Lb ∪ T ∧
      (∀ x ∈ st.Lb, st'.f x = st.f x ∧ st'.lv x = st.lv x) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      ∀ v ∈ T, st'.lv v = 0 ∧ F ≤ st'.f v ∧ st'.f v ≤ A ∧ (2 : ℤ) ^ 20 ∣ st'.f v := by
  have hF0 := F_big hF
  have hdisj : ∀ u ∈ S.I \ LI, u ∉ st.Lb := by
    intro u hu h
    obtain ⟨huI, huL⟩ := mem_sdiff.1 hu
    rw [hm.lb] at h
    rcases mem_union.1 h with h | h
    · exact huL h
    · obtain ⟨k, hk, h⟩ := mem_biUnion.1 h
      exact Sel.Blk_not_I (mem_range.1 hk) h huI
  have hrest : ∀ u ∈ S.I \ LI, par u = 0 := fun u hu =>
    hm.rest u (mem_sdiff.1 hu).1 (mem_sdiff.1 hu).2
  have hne : ∀ u ∈ S.I \ LI, u ≠ 0 := fun u hu h => (mem_sdiff.1 hu).2 (h ▸ hm.zero)
  induction T using Finset.induction_on with
  | empty => exact ⟨st, hm.good, by simp, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, by simp⟩
  | @insert u T huT ih =>
    obtain ⟨st1, hg, hLb, hold, hact, hQ, hnew⟩ := ih fun x hx => hT (mem_insert_of_mem hx)
    have hu := hT (mem_insert_self u T)
    have hns : nseeds st1 ≤ 4 * s + 3 := by
      have h1 := nseeds_le hg
      have h2 : st.act.card ≤ nseeds st := Nat.le_add_left _ _
      have h3 := hm.cnt
      rw [hact] at h1
      omega
    have hnum := num_grid hF (show 1 ≤ 7 by norm_num) hns
      (show (2 : ℤ) ^ 20 ≤ 2 ^ 21 by norm_num)
    obtain ⟨y, hy1, hy2, hy3, st2, hg2, hLb2, hold2, hl2, hf2, hact2, hQ2, -⟩ :=
      hg.rootChild u ⟨hne u hu, mem_range.1 (S.hIs (mem_sdiff.1 hu).1), by
          rw [hLb, mem_union]; exact not_or.2 ⟨hdisj u hu, huT⟩⟩ (hrest u hu)
        (by
          intro x hx hx0 hpx
          rw [hLb, mem_union, hm.lb, mem_union] at hx
          rcases hx with (hx | hx) | hx
          · exact (mem_sdiff.1 hu).2 (hpx ▸ hm.closed x hx hx0)
          · obtain ⟨k, hk, hx⟩ := mem_biUnion.1 hx
            rw [mem_range] at hk
            rcases Blk_par hpar hk hx with h | ⟨-, h⟩
            · exact Sel.Blk_not_I hk h (hpx ▸ (mem_sdiff.1 hu).1)
            · exact (S.hσ k hk 14 (by omega)).2 (h ▸ hpx ▸ (mem_sdiff.1 hu).1)
          · exact hne u hu (hpx ▸ hrest x (hT (mem_insert_of_mem hx))))
        (3 * F) (4 * F) (2 ^ 20) 0 (by norm_num) (by omega) (by linarith only [hnum, hF0])
    rw [sub_zero] at hy3
    refine ⟨st2, hg2, by rw [hLb2, hLb, union_insert], fun x hx => ?_, hact2.trans hact,
      hQ2.trans hQ, fun v hv => ?_⟩
    · have := hold2 x (by rw [hLb]; exact mem_union_left _ hx)
      rw [this.1, this.2]; exact hold x hx
    · rcases mem_insert.1 hv with rfl | hv
      · rw [hl2, hf2]; exact ⟨rfl, by omega, by omega, hy3⟩
      · have := hold2 v (by rw [hLb]; exact mem_union_right _ hv)
        rw [this.1, this.2]; exact hnew v hv

private theorem Mid.trav (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hF : kap * ((s : ℤ) + 1) ≤ F)
    (hAF : 4096 * F ≤ A) {LI : Finset ℕ} (hm : Mid S F A LI st) :
    ∃ st' : St, TInv S F A 0 0 0 st' ∧ ∀ x ∈ st.Lb, st'.f x = st.f x := by
  obtain ⟨st', hg, hLb, hold, hact, hQ, hnew⟩ := hm.roots hpar hF hAF _ Subset.rfl
  have hR : ∀ {k}, k < S.R → S.σ k 15 ∈ st.Lb := fun {k} hk => by
    rw [hm.lb]
    exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_range.2 hk, Blk_σ (by omega) (by omega)⟩)
  have hcase : ∀ v ∈ st'.Lb, v ∈ st.Lb ∨ v ∈ S.I \ LI := fun v hv => by
    rw [hLb] at hv; exact mem_union.1 hv
  refine ⟨st', ⟨hg, ?_, by rw [hact, hm.act, Nat.add_zero], fun e he => ?_, fun v hv => ?_,
    fun v hv hc => ?_, fun v hv hc => ?_, fun k hk => ?_, ?_, fun k hk => by omega⟩,
    fun x hx => (hold x hx).1⟩
  · ext x
    rw [hLb, hm.lb]
    simp only [mem_union, mem_sdiff, mem_biUnion, mem_range, mem_Lbk, Nat.not_lt_zero, false_and,
      exists_false, or_false]
    have := @hm.sub x
    generalize (∃ k < S.R, x ∈ S.Blk k) = P
    tauto
  · exact (hm.ent e (hact ▸ he)).mono (by rw [hLb]; exact subset_union_left)
      (fun x hx => (hold x hx).1) hQ
  · rcases hcase v hv with h | h
    · rw [(hold v h).1]; exact hm.le v h
    · exact (hnew v h).2.2.1
  · rcases hcase v hv with h | h
    · rw [(hold v h).1]; exact hm.dvd v h hc
    · exact (hnew v h).2.2.2
  · rcases hcase v hv with h | h
    · have hLI : v ∈ LI := by
        have h' := h
        rw [hm.lb] at h
        rcases mem_union.1 h with h | h
        · exact h
        · exfalso
          rcases hc with hc | ⟨k, hk, i, hi, rfl⟩
          · obtain ⟨k, hk, h⟩ := mem_biUnion.1 h
            exact Sel.Blk_not_I (mem_range.1 hk) h hc
          · have h1 : S.σ k i ∈ Lbk S k 0 := by
              rcases mem_Lbk.1 (hm.lb_sub h') with h | h | ⟨_, h, -⟩ | ⟨_, h, -⟩
              · exact mem_Lbk.2 (Or.inl h)
              · exact mem_Lbk.2 (Or.inr (Or.inl h))
              · omega
              · omega
            exact new_not hk (Nat.zero_le i) hi h1
      rw [(hold v h).1, (hold v h).2]
      exact ⟨hm.lv0 v hLI, hm.big v hLI⟩
    · exact ⟨(hnew v h).1, fun _ => (hnew v h).2.1⟩
  · rw [(hold _ (hR hk)).1, (hold _ (hR hk)).2]
    refine ⟨?_, hm.ends k hk⟩
    refine (Nat.eq_zero_or_pos _).resolve_right fun hl => ?_
    have h := (hm.good.half _ (hR hk) hl).1
    rw [S.hch k hk 14 (by omega)] at h
    rcases mem_Lbk.1 (hm.lb_sub h) with h | h | ⟨_, h, -⟩ | ⟨_, h, -⟩
    · exact (S.hσ k hk 14 (by omega)).2 h
    · exact new_not hk (Nat.zero_le 14) (by omega) (mem_Lbk.2 (Or.inr (Or.inl h)))
    · omega
    · omega
  · have h1 : st.act.card ≤ nseeds st := Nat.le_add_left _ _
    have h2 := hm.cnt
    rw [hm.act, Nat.card_Ico] at h1
    omega

/-! ### Forest fill with label bounds -/

section
variable {h : ℕ}

set_option maxHeartbeats 1000000 in
/-- Labels a set `W` below labelled vertices, with an upper bound `M` on all labels and a lower bound `B` on the
new ones (labels drop by a factor less than 3 per step). -/
private theorem Good.fill_le {st : St} (hg : Good s par h st) (W : Finset ℕ) (D : ℕ) (hDh : D ≤ h)
    (dep : ℕ → ℕ) (X : ℕ) (hX : nseeds st + W.card ≤ X)
    (hW : ∀ v ∈ W, v ≠ 0 ∧ v < s ∧ v ∉ st.Lb ∧ par v < v)
    (hdep : ∀ v ∈ W, (par v ∈ W ∧ dep v = dep (par v) + 1) ∨
        (par v ∈ st.Lb ∧ par v ≠ 0 ∧ dep v = 1 ∧ st.lv (par v) = 0 ∧
          (2 : ℤ) ^ D ∣ st.f (par v) ∧ need h X D ≤ st.f (par v)))
    (hD : ∀ v ∈ W, dep v ≤ D)
    (hch : ∀ v ∈ st.Lb, v ≠ 0 → par v ∉ W)
    (hnh : ∀ v ∈ st.Lb, 0 < st.lv v → ∀ u ∈ W, par u ≠ par v)
    (M : ℤ) (hM : ∀ v ∈ st.Lb, st.f v ≤ M) (B : ℤ)
    (hB : ∀ v ∈ W, par v ∉ W → 3 ^ D * B ≤ st.f (par v)) :
    ∃ st' : St, Good s par h st' ∧ st'.Lb = st.Lb ∪ W ∧ st'.act = st.act ∧
      (∀ v ∈ st'.Lb, st'.f v ≤ M) ∧ (∀ v ∈ st.Lb, st'.f v = st.f v) ∧ ∀ v ∈ W, B ≤ st'.f v := by
  -- label the children of `0, 1, …, m - 1` in turn
  have key : ∀ m : ℕ, ∃ st' : St, Good s par h st' ∧
      st'.Lb = st.Lb ∪ W.filter (fun v => par v < m) ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧ st'.act = st.act ∧ st'.Q = st.Q ∧
      nseeds st' ≤ nseeds st + (W.filter (fun v => par v < m)).card ∧
      (∀ v ∈ st'.Lb, st'.f v ≤ M) ∧
      ∀ v ∈ W, par v < m → st'.lv v ≤ dep v ∧ (2 : ℤ) ^ (D - dep v) ∣ st'.f v ∧
        need h X (D - dep v) ≤ st'.f v ∧ 3 ^ (D - dep v) * B ≤ st'.f v := by
    intro m
    induction m with
    | zero =>
      exact ⟨st, hg, by simp, fun v _ => ⟨rfl, rfl⟩, rfl, rfl, by simp, hM,
        fun v _ hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨sm, hgm, hLm, hfom, ham, hQm, hnsm, hMm, hpm⟩ := ih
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
      · refine ⟨sm, hgm, by rw [hLm, hsplit, hCe, union_empty], hfom, ham, hQm, ?_, hMm, ?_⟩
        · rw [hcard, hCe, card_empty]; omega
        · intro v hv hpv
          rcases Nat.lt_succ_iff_lt_or_eq.1 hpv with hlt | heq
          · exact hpm v hv hlt
          · exfalso
            have : v ∈ Ch := mem_filter.2 ⟨hv, heq⟩
            rw [hCe] at this
            exact not_mem_empty _ this
      obtain ⟨u0, hu0⟩ := nonempty_iff_ne_empty.2 hCe
      -- the parent `m` is labelled, with depth `d` (tops: `d = 0`)
      have hw : ∃ d, m ∈ sm.Lb ∧ m ≠ 0 ∧ sm.lv m ≤ d ∧ (2 : ℤ) ^ (D - d) ∣ sm.f m ∧
          need h X (D - d) ≤ sm.f m ∧ 3 ^ (D - d) * B ≤ sm.f m ∧ ∀ u ∈ Ch, dep u = d + 1 := by
        by_cases hmW : m ∈ W
        · obtain ⟨hm0, -, hmL, hpm'⟩ := hW m hmW
          obtain ⟨a1, a2, a3, a4⟩ := hpm m hmW hpm'
          refine ⟨dep m, by rw [hLm]; exact mem_union_right _ (mem_filter.2 ⟨hmW, hpm'⟩), hm0,
            a1, a2, a3, a4, ?_⟩
          intro u hu
          obtain ⟨huW, hpu⟩ := mem_filter.1 hu
          rcases hdep u huW with ⟨-, hd⟩ | ⟨hL, -⟩
          · rw [hd, hpu]
          · rw [hpu] at hL; exact absurd hL hmL
        · obtain ⟨hu0W, hpu0⟩ := mem_filter.1 hu0
          rcases hdep u0 hu0W with ⟨hW', -⟩ | ⟨hL, h0, -, hl0, hdv, hnd⟩
          · rw [hpu0] at hW'; exact absurd hW' hmW
          · rw [hpu0] at hL h0 hl0 hdv hnd
            refine ⟨0, by rw [hLm]; exact mem_union_left _ hL, h0,
              by rw [(hfom m hL).2, hl0], by rw [Nat.sub_zero, (hfom m hL).1]; exact hdv,
              by rw [Nat.sub_zero, (hfom m hL).1]; exact hnd,
              by rw [Nat.sub_zero, (hfom m hL).1, ← hpu0]; exact hB u0 hu0W (hpu0 ▸ hmW), ?_⟩
            intro u hu
            obtain ⟨huW, hpu⟩ := mem_filter.1 hu
            rcases hdep u huW with ⟨hW', -⟩ | ⟨-, -, hd, -⟩
            · rw [hpu] at hW'; exact absurd hW' hmW
            · rw [hd]
      obtain ⟨d, hmL, hm0, hlvm, hdvm, hndm, hBm, hdCh⟩ := hw
      have hdD : d + 1 ≤ D := by
        have := hD u0 (mem_filter.1 hu0).1
        rw [hdCh u0 hu0] at this
        exact this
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
          exact hnh v hv hl u0 (mem_filter.1 hu0).1 (by rw [(mem_filter.1 hu0).2, hpv])
        · have := (mem_filter.1 hv).2
          omega
      obtain ⟨st2, hg2, hL2, hfo2, ha2, hQ2, hns2, hprop⟩ :=
        Good.children (w := m) e Ch.card sm Ch rfl hgm hmL hm0 hCh' hch' hnh' hdvm
          (by omega) ((big_le_need h e _ X hX').trans hndm)
      refine ⟨st2, hg2, by rw [hL2, hLm, hsplit, union_assoc], ?_, by rw [ha2, ham],
        by rw [hQ2, hQm], by rw [hcard]; omega, ?_, ?_⟩
      · intro v hv
        have hv' : v ∈ sm.Lb := by rw [hLm]; exact mem_union_left _ hv
        rw [(hfo2 v hv').1, (hfo2 v hv').2]
        exact hfom v hv
      · intro v hv
        rw [hL2, mem_union] at hv
        rcases hv with hv | hv
        · rw [(hfo2 v hv).1]; exact hMm v hv
        · have h1 := (hprop v hv).2.1
          have h2 := hMm m hmL
          have h3 := hgm.pos m hmL hm0
          linarith
      · intro v hv hpv
        rcases Nat.lt_succ_iff_lt_or_eq.1 hpv with hlt | heq
        · have hv' : v ∈ sm.Lb := by rw [hLm]; exact mem_union_right _ (mem_filter.2 ⟨hv, hlt⟩)
          rw [(hfo2 v hv').1, (hfo2 v hv').2]
          exact hpm v hv hlt
        · have hvC : v ∈ Ch := mem_filter.2 ⟨hv, heq⟩
          obtain ⟨a1, -, a3, a4⟩ := hprop v hvC
          have hdv := hdCh v hvC
          have hDv : D - dep v = e := by omega
          rw [hDv]
          have h1 := need_succ h X e
          have h2 := need_nonneg h X e
          have h3 : (3 : ℤ) ^ (e + 1) * B = 3 * (3 ^ e * B) := by ring
          exact ⟨by omega, a3, by linarith, by linarith⟩
  obtain ⟨st', hg', hL, hfo, ha, -, -, hMs, hp⟩ := key s
  have hWs : W.filter (fun v => par v < s) = W :=
    filter_true_of_mem fun v hv => by obtain ⟨-, h1, -, h2⟩ := hW v hv; omega
  rw [hWs] at hL
  refine ⟨st', hg', hL, ha, hMs, fun v hv => (hfo v hv).1, fun v hv => ?_⟩
  obtain ⟨hv0, hvs, -, hpv⟩ := hW v hv
  have h1 := (hp v hv (hpv.trans hvs)).2.2.2
  have h2 := hg'.pos v (by rw [hL]; exact mem_union_right _ hv) hv0
  rcases le_total B 0 with hB0 | hB0
  · exact hB0.trans h2.le
  · exact (le_mul_of_one_le_left hB0 (one_le_pow₀ (by norm_num))).trans h1

/-- `Good.fill_le` with the depth function derived from an exit bound. -/
private theorem Good.fillW_le {st : St} (hg : Good s par h st) (W : Finset ℕ) (D : ℕ) (hDh : D ≤ h)
    (X : ℕ) (hX : nseeds st + W.card ≤ X)
    (hW : ∀ v ∈ W, v ≠ 0 ∧ v < s ∧ v ∉ st.Lb ∧ par v < v)
    (hexit : ∀ v ∈ W, ∃ e ≤ D, par^[e] v ∉ W)
    (htop : ∀ v ∈ W, par v ∉ W → par v ∈ st.Lb ∧ par v ≠ 0 ∧ st.lv (par v) = 0 ∧
      (2 : ℤ) ^ D ∣ st.f (par v) ∧ need h X D ≤ st.f (par v))
    (hch : ∀ v ∈ st.Lb, v ≠ 0 → par v ∉ W)
    (hnh : ∀ v ∈ st.Lb, 0 < st.lv v → ∀ u ∈ W, par u ≠ par v)
    (M : ℤ) (hM : ∀ v ∈ st.Lb, st.f v ≤ M) (B : ℤ)
    (hB : ∀ v ∈ W, par v ∉ W → 3 ^ D * B ≤ st.f (par v)) :
    ∃ st' : St, Good s par h st' ∧ st'.Lb = st.Lb ∪ W ∧ st'.act = st.act ∧
      (∀ v ∈ st'.Lb, st'.f v ≤ M) ∧ (∀ v ∈ st.Lb, st'.f v = st.f v) ∧ ∀ v ∈ W, B ≤ st'.f v := by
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
  refine hg.fill_le W D hDh dep X hX hW (fun v hv => ?_) (fun v hv => ?_) hch hnh M hM B hB
  · by_cases hp : par v ∈ W
    · exact Or.inl ⟨hp, hsucc v hv⟩
    · obtain ⟨a, b, c, d, e⟩ := htop v hv hp
      exact Or.inr ⟨a, b, by rw [hsucc v hv, hzero _ hp], c, d, e⟩
  · obtain ⟨e, he, hev⟩ := hexit v hv
    have h1 : ∃ m, par^[m] v ∉ W := ⟨e, hev⟩
    simp only [dep, dif_pos h1]
    exact (Nat.find_min' h1 hev).trans he

end

/-! ### Phase 3: the terminal forest -/

theorem traversal (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (S : Sel s par)
    (F A B : ℤ) (hF : kap * ((s : ℤ) + 1) ≤ F) (hA : 4096 * F ≤ A) (hB : 3 ^ 21 * B ≤ F)
    (LI : Finset ℕ) (st : St) (hm : Mid S F A LI st) :
    ∃ st' : St, Good s par 21 st' ∧ (∀ v < s, v ∈ st'.Lb) ∧ st'.act = ∅ ∧
      (∀ v ∈ st'.Lb, st'.f v ≤ A) ∧ (∀ v ∈ st.Lb, st'.f v = st.f v) ∧
      (∀ v < s, v ∉ st.Lb → B ≤ st'.f v) ∧ ∀ k < S.R, HoleOK S F A st'.f k := by
  have hF0 := F_big hF
  have hsub : ∀ k, st.Lb ⊆ Lbk S k 0 := fun k x hx => by
    rcases mem_Lbk.1 (hm.lb_sub hx) with h | h | ⟨_, h, -⟩ | ⟨_, h, -⟩
    · exact mem_Lbk.2 (Or.inl h)
    · exact mem_Lbk.2 (Or.inr (Or.inl h))
    · omega
    · omega
  have key : ∀ k ≤ S.R, ∃ st' : St, TInv S F A k 0 k st' ∧ ∀ x ∈ st.Lb, st'.f x = st.f x := by
    intro k
    induction k with
    | zero => exact fun _ => hm.trav hpar hF hA
    | succ k ih =>
      intro hk
      obtain ⟨st1, h1, hold1⟩ := ih (by omega)
      obtain ⟨st2, h2, hold2⟩ := trav_step hpar hF hA h1 hk
      exact ⟨st2, h2, fun x hx => by rw [hold2 x (by rw [h1.lb]; exact hsub k hx), hold1 x hx]⟩
  obtain ⟨st1, hT, hold1⟩ := key S.R le_rfl
  have hcov : ∀ x ∈ S.Cov, x ∈ st1.Lb := by
    intro x hx
    rw [hT.lb, mem_Lbk]
    rcases Sel.mem_Cov.1 hx with h | ⟨k, hk, i, hi, rfl⟩
    · exact Or.inl h
    · by_cases hi' : i < 15
      · exact Or.inr (Or.inr (Or.inl ⟨k, hk, i, hi', rfl⟩))
      · exact Or.inr (Or.inl ⟨k, hk, Blk_σ (by omega) hi⟩)
  have hncov : ∀ x ∉ st1.Lb, x ∉ S.Cov := fun x hx h => hx (hcov x h)
  -- a vertex hanging from a block is labelled
  have hblk : ∀ x < s, ∀ k < S.R, par x ∈ S.Blk k → x ∈ st1.Lb := by
    intro x hx k hk hp
    by_contra h
    exact h (by
      rw [hT.lb]
      exact mem_Lbk.2 (Or.inr (Or.inl ⟨k, hk, mem_union_right _
        (Sel.Wd_of_par hpar hk hx (hncov x h) hp)⟩)))
  have hmem : ∀ x ∈ st1.Lb, (x ∈ S.I ∨ ∃ k < S.R, ∃ i < 15, S.σ k i = x) ∨
      ∃ k < S.R, x ∈ S.Blk k := by
    intro x hx
    rw [hT.lb, mem_Lbk] at hx
    rcases hx with h | h | h | ⟨i, hi, -⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · omega
  set W := (range s).filter (· ∉ st1.Lb) with hWdef
  have hW : ∀ v, v ∈ W ↔ v < s ∧ v ∉ st1.Lb := by simp [hWdef]
  have hv0 : ∀ v ∈ W, v ≠ 0 := fun v hv h => ((hW v).1 hv).2 (h ▸ hT.good.root)
  have hact : st1.act = ∅ := by rw [hT.act, ← two_mul, Ico_self]
  have htop : ∀ v ∈ W, par v ∉ W → par v ∈ st1.Lb ∧ par v ≠ 0 ∧
      (par v ∈ S.I ∨ ∃ k < S.R, ∃ i < 15, S.σ k i = par v) := by
    intro v hv hpv
    obtain ⟨h1, h2⟩ := (hW v).1 hv
    have hlt := hpar v (Nat.pos_of_ne_zero (hv0 v hv)) h1
    have hp : par v ∈ st1.Lb := by
      by_contra h
      exact hpv ((hW _).2 ⟨by omega, h⟩)
    exact ⟨hp, fun h => h2 (hcov v (Sel.I_cov (S.hroot v h1 h))),
      (hmem _ hp).resolve_right fun ⟨k, hk, h⟩ => h2 (hblk v h1 k hk h)⟩
  obtain ⟨st2, hg2, hLb, hact2, hle, hold2, hlow⟩ := hT.good.fillW_le W 20 (by norm_num) (5 * s + 3)
    (by
      have h1 := hT.nseeds
      have h2 : W.card ≤ s := (card_filter_le _ _).trans (card_range s).le
      omega)
    (fun v hv => ⟨hv0 v hv, ((hW v).1 hv).1, ((hW v).1 hv).2,
      hpar v (Nat.pos_of_ne_zero (hv0 v hv)) ((hW v).1 hv).1⟩)
    (by
      intro v hv
      obtain ⟨h1, h2⟩ := (hW v).1 hv
      obtain ⟨e, he, h⟩ := S.hexit v h1 (hncov v h2)
      exact ⟨e, he, fun h' => ((hW _).1 h').2 (hcov _ h)⟩)
    (by
      intro v hv hpv
      obtain ⟨hp, hp0, hc⟩ := htop v hv hpv
      have hpre := hT.pre _ hp hc
      refine ⟨hp, hp0, hpre.1, hT.dvd _ hp ?_, (num_need hF).trans (hpre.2 hp0)⟩
      rcases hc with h | ⟨k, hk, i, hi, h⟩
      · exact Sel.I_cov h
      · rw [← h]; exact Sel.σ_cov hk (by omega))
    (by
      intro v hv hv0 hpv
      refine ((hW _).1 hpv).2 ?_
      rcases hmem v hv with h | ⟨k, hk, h⟩
      · refine hcov _ (Sel.par_cov ?_ hv0)
        rcases h with h | ⟨k, hk, i, hi, h⟩
        · exact Sel.I_cov h
        · rw [← h]; exact Sel.σ_cov hk (by omega)
      · rcases Blk_par hpar hk h with h | ⟨-, h⟩
        · rw [hT.lb]; exact mem_Lbk.2 (Or.inr (Or.inl ⟨k, hk, h⟩))
        · rw [h]; exact hcov _ (Sel.σ_cov hk (by omega)))
    (by
      intro v hv hl u hu hpu
      obtain ⟨h1, h2⟩ := (hW u).1 hu
      rcases hmem v hv with h | ⟨k, hk, h⟩
      · rw [(hT.pre v hv h).1] at hl; exact lt_irrefl _ hl
      · rcases Blk_par hpar hk h with h | ⟨h, -⟩
        · exact h2 (hblk u h1 k hk (hpu ▸ h))
        · rw [h, (hT.ends k hk).1] at hl; exact lt_irrefl _ hl)
    A hT.le B
    (by
      intro v hv hpv
      obtain ⟨hp, hp0, hc⟩ := htop v hv hpv
      have := (hT.pre _ hp hc).2 hp0
      linarith)
  have hall : ∀ v < s, v ∉ st1.Lb → v ∈ W := fun v hv h => (hW v).2 ⟨hv, h⟩
  refine ⟨st2, hg2, fun v hv => ?_, hact2.trans hact, hle, fun v hv => ?_, fun v hv hvL => ?_,
    fun k hk => (hT.hole k hk).congr fun i _ hi => hold2 _ (hcov _ (Sel.σ_cov hk (by omega)))⟩
  · rw [hLb, mem_union]
    by_cases h : v ∈ st1.Lb
    · exact Or.inl h
    · exact Or.inr (hall v hv h)
  · rw [hold2 v (by rw [hT.lb]; exact hsub _ hv), hold1 v hv]
  · by_cases h : v ∈ st1.Lb
    · have hc := (hmem v h).resolve_right fun ⟨k, hk, h⟩ => hvL (by
        rw [hm.lb]; exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_range.2 hk, h⟩))
      have := (hT.pre v h hc).2 fun h0 => hvL (h0 ▸ hm.good.root)
      rw [hold2 v h]
      linarith
    · exact hlow v (hall v hv h)

end LargeTrees.ManyLeaves.Anchor
