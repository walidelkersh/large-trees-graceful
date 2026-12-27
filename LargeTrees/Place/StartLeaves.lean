import LargeTrees.Place.Epochs

/-!
# Leaves of the start

`start_cover`: once the core is labelled, every depth `t < 2^16 * 2^E` that no core edge has is given to a leaf of a start site. The new labels are distinct
and lie in fixed regions near the two ends (`Sl`, `Sr`), which the core avoids.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

/-- Labels of the start near `0`. -/
def Sl (z : ℕ) : Prop := ∃ i, (i ≤ 5 ∧ 1408 * 2^i ≤ z ∧ z < 2048 * 2^i) ∨ (96512 * 2^i ≤ z ∧ z < 129408 * 2^i)
/-- Depths of the labels of the start near `m`. -/
def Sr (z : ℕ) : Prop := z < 1024 ∨ ∃ i, (i ≤ 5 ∧ 1024 * 2^i ≤ z ∧ z < 1536 * 2^i) ∨ (64256 * 2^i ≤ z ∧ z < 97152 * 2^i)

/-- Dyadic multiples of two intervals do not meet. -/
theorem dy_apart {a b c d k i j z : ℕ} (h1 : b * 2^k ≤ c) (h2 : d ≤ a * 2^(k+1)) (h3 : a * 2^i ≤ z) (h4 : z < b * 2^i) (h5 : c * 2^j ≤ z) (h6 : z < d * 2^j) : False := by
  rcases Nat.lt_or_ge (j+k) i with h | h
  · have h7 : d * 2^j ≤ a * 2^i := calc
      d * 2^j ≤ a * 2^(k+1) * 2^j := Nat.mul_le_mul_right _ h2
      _ = a * 2^(j+k+1) := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ a * 2^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)
    omega
  · have h7 : b * 2^i ≤ c * 2^j := calc
      b * 2^i ≤ b * 2^(j+k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)
      _ = b * 2^k * 2^j := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ c * 2^j := Nat.mul_le_mul_right _ h1
    omega

/-- The site windows avoid the start labels: low sites. -/
theorem low_avoid {h z : ℕ} (h1 : 9 * ro h ≤ z) (h2 : z < 10 * ro h) : ¬ Sl z := by
  rintro ⟨i, ⟨_, h3, h4⟩ | ⟨h3, h4⟩⟩
  · exact dy_apart (a:=1152) (b:=1280) (c:=1408) (d:=2048) (k:=0) (i:=h/2) (by norm_num) (by norm_num) (by rw [ro] at h1; omega) (by rw [ro] at h2; omega) h3 h4
  · exact dy_apart (a:=1152) (b:=1280) (c:=96512) (d:=129408) (k:=6) (i:=h/2) (by norm_num) (by norm_num) (by rw [ro] at h1; omega) (by rw [ro] at h2; omega) h3 h4
/-- The site windows avoid the start labels: high sites. -/
theorem high_avoid {h z : ℕ} (h1 : 13 * ro h ≤ z) (h2 : z < 14 * ro h) : ¬ Sr z := by
  rintro (h3 | ⟨i, ⟨_, h3, h4⟩ | ⟨h3, h4⟩⟩)
  · have := ro_pos h; omega
  · exact dy_apart (a:=1024) (b:=1536) (c:=1664) (d:=1792) (k:=0) (j:=h/2) (by norm_num) (by norm_num) h3 h4 (by rw [ro] at h1; omega) (by rw [ro] at h2; omega)
  · exact dy_apart (a:=1664) (b:=1792) (c:=64256) (d:=97152) (k:=5) (i:=h/2) (by norm_num) (by norm_num) (by rw [ro] at h1; omega) (by rw [ro] at h2; omega) h3 h4

theorem tb_next (h : ℕ) : tb h + 256 * ro h = tb (h+1) := by
  by_cases hh : h % 2 = 0
  · rw [tb, if_pos hh, tb, if_neg (by omega), ro, ro, show (h+1)/2 = h/2 by omega]; omega
  · rw [tb, if_neg hh, tb, if_pos (by omega), ro, ro, show (h+1)/2 = h/2 + 1 by omega, pow_succ]; omega
theorem tb_mono {h h' : ℕ} (hh : h ≤ h') : tb h ≤ tb h' := monotone_nat_of_le_succ (fun h => by rw [← tb_next h]; exact Nat.le_add_right _ _) hh

/-- Depths covered by the vertex with label zero, below `2^16`. -/
def Ut (t : ℕ) : Prop := t < 1024 ∨ ∃ i ≤ 5, 1024 * 2^i ≤ t ∧ t < 1536 * 2^i

theorem not_Ut {t : ℕ} (h : ¬ Ut t) (ht : t < 65536) : ∃ i ≤ 5, 1536 * 2^i ≤ t ∧ t < 2048 * 2^i := by
  unfold Ut at h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  have a0 := h2 0 (by norm_num); have a1 := h2 1 (by norm_num); have a2 := h2 2 (by norm_num)
  have a3 := h2 3 (by norm_num); have a4 := h2 4 (by norm_num); have a5 := h2 5 (by norm_num)
  norm_num at a0 a1 a2 a3 a4 a5
  by_cases b0 : t < 2048
  · exact ⟨0, by norm_num, by norm_num; omega, by norm_num; omega⟩
  by_cases b1 : t < 4096
  · exact ⟨1, by norm_num, by norm_num; omega, by norm_num; omega⟩
  by_cases b2 : t < 8192
  · exact ⟨2, by norm_num, by norm_num; omega, by norm_num; omega⟩
  by_cases b3 : t < 16384
  · exact ⟨3, by norm_num, by norm_num; omega, by norm_num; omega⟩
  by_cases b4 : t < 32768
  · exact ⟨4, by norm_num, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨5, by norm_num, by norm_num; omega, by norm_num; omega⟩
theorem Ut_lt {t : ℕ} (h : Ut t) : t < 49152 := by
  rcases h with h | ⟨i, hi, _, h⟩
  · omega
  · have : 2^i ≤ 2^5 := Nat.pow_le_pow_right two_pos hi
    norm_num at this; omega

/-- Leaves for the members of every fibre. -/
theorem fiber_inj {V : Type} [Nonempty V] (T : Finset ℕ) (st : ℕ → V) (Lv : V → Finset V) (h : ∀ y, (T.filter fun t => st t = y).card ≤ (Lv y).card) :
    ∃ lf : ℕ → V, (∀ t ∈ T, lf t ∈ Lv (st t)) ∧ ∀ t ∈ T, ∀ t' ∈ T, st t = st t' → lf t = lf t' → t = t' := by
  have h1 (y : V) : Nonempty ((T.filter fun t => st t = y : Finset ℕ) ↪ (Lv y : Finset V)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact h y)
  let φ (y : V) := Classical.choice (h1 y)
  have mt {t : ℕ} (ht : t ∈ T) : t ∈ T.filter fun t' => st t' = st t := mem_filter.2 ⟨ht, rfl⟩
  have key {y y' : V} (h : y = y') {t' : ℕ} (h1 : t' ∈ T.filter fun t => st t = y') (h2 : t' ∈ T.filter fun t => st t = y) : (φ y' ⟨t', h1⟩).val = (φ y ⟨t', h2⟩).val := by subst h; rfl
  refine ⟨fun t => if ht : t ∈ T then (φ (st t) ⟨t, mt ht⟩).val else Classical.arbitrary V, fun t ht => ?_, fun t ht t' ht' h2 h3 => ?_⟩
  · dsimp only; rw [dif_pos ht]; exact (φ (st t) ⟨t, mt ht⟩).2
  · dsimp only at h3
    rw [dif_pos ht, dif_pos ht'] at h3
    have h4 := key h2 (mt ht') (mem_filter.2 ⟨ht', h2.symm⟩)
    rw [h4] at h3
    exact congrArg Subtype.val ((φ (st t)).injective (Subtype.ext h3))

variable {m : ℕ}

/-- **Leaves of the start.** `U`: depths that are already lengths. -/
theorem start_cover {E e : ℕ} (hm : 2 * (65536 * 2^E) ≤ m) (he : 1 ≤ e) (he2 : e ≤ 2) {fc : Fin (m+1) → Fin (m+1)} {u v : Fin (m+1)} {B : ℕ → Finset (Fin (m+1))} {Lv : Fin (m+1) → Finset (Fin (m+1))}
    (fu : (fc u).val = 0) (fv : (fc v).val = m - e) (huv : u ≠ v) (Lu : 65536 ≤ (Lv u).card) (Lv' : 65536 ≤ (Lv v).card)
    (hB : ∀ h < 2*E, 256 * ro h ≤ ∑ s ∈ B h, (Lv s).card ∧ (∀ s ∈ B h, fc s ∈ Ow m h) ∧ u ∉ B h ∧ v ∉ B h) (hBd : ∀ h < 2*E, ∀ h' < 2*E, h ≠ h' → Disjoint (B h) (B h')) (U : Finset ℕ) :
    ∃ (st lf lb : ℕ → Fin (m+1)), (∀ t < 65536 * 2^E, t ∉ U → (st t = u ∨ st t = v ∨ ∃ h < 2*E, st t ∈ B h) ∧ lf t ∈ Lv (st t) ∧ distLabel (lb t) (fc (st t)) = m - t ∧
        ((∃ z < 49152 * 2^E, Sr z ∧ (lb t).val = m - z ∧ (z < 1024 → z = t)) ∨ ∃ z < 65536 * 2^E, Sl z ∧ (lb t).val = z)) ∧
      ∀ t < 65536 * 2^E, t ∉ U → ∀ t' < 65536 * 2^E, t' ∉ U → (lb t = lb t' → t = t') ∧ (st t = st t' → lf t = lf t' → t = t') := by
  let T : Finset ℕ := (range (65536 * 2^E)).filter fun t => t ∉ U
  have hE : 1 ≤ 2^E := Nat.one_le_two_pow
  let a (h : ℕ) (s : Fin (m+1)) : ℕ := if h % 2 = 0 then (fc s).val else m - (fc s).val
  -- shares in the half epochs
  have hsh (h : ℕ) : ∃ s : ℕ → Fin (m+1), h < 2*E → (∀ t ∈ T, tb h ≤ t → t < tb h + 256 * ro h → s t ∈ B h) ∧
      (∀ t ∈ T, ∀ t' ∈ T, tb h ≤ t → t < t' → t' < tb h + 256 * ro h → a h (s t') ≤ a h (s t)) ∧ ∀ y ∈ B h, ((T.filter fun t => tb h ≤ t ∧ t < tb h + 256 * ro h).filter fun t => s t = y).card ≤ (Lv y).card := by
    by_cases hh : h < 2*E
    swap
    · exact ⟨fun _ => 0, fun h1 => absurd h1 hh⟩
    have h1 : (T.filter fun t => tb h ≤ t ∧ t < tb h + 256 * ro h).card ≤ ∑ s ∈ B h, (Lv s).card := by
      refine (card_le_card (t:=Ico (tb h) (tb h + 256 * ro h)) fun t ht => mem_Ico.2 (mem_filter.1 ht).2).trans ?_
      rw [Nat.card_Ico, Nat.add_sub_cancel_left]; exact (hB h hh).1
    obtain ⟨s, s1, s2, s3⟩ := share (B h) (a h) (fun y => (Lv y).card) _ h1
    exact ⟨s, fun _ => ⟨fun t ht h2 h3 => s1 t (mem_filter.2 ⟨ht, h2, h3⟩), fun t ht t' ht' h2 h3 h4 => s2 t (mem_filter.2 ⟨ht, h2, by omega⟩) t' (mem_filter.2 ⟨ht', by omega, h4⟩) h3, fun y hy => by convert s3 y hy⟩⟩
  choose s hs using hsh
  -- the half epoch of a depth
  have hep (t : ℕ) : ∃ h, 65536 ≤ t → t < 65536 * 2^E → h < 2*E ∧ tb h ≤ t ∧ t < tb h + 256 * ro h := by
    by_cases h1 : 65536 ≤ t ∧ t < 65536 * 2^E
    · obtain ⟨h, h2, h3⟩ := depth_epoch h1.1 h1.2; exact ⟨h, fun _ _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose ep hep using hep
  let st (t : ℕ) : Fin (m+1) := if t < 65536 then (if Ut t then u else v) else s (ep t) t
  -- side and distance of the leaf label
  let sd (t : ℕ) : Prop := if t < 65536 then Ut t else ep t % 2 = 0
  let z (t : ℕ) : ℕ := if t < 65536 then (if Ut t then t else t - e) else t - a (ep t) (st t)
  have zle (t) : z t ≤ t := by dsimp only [z]; split; split; exact le_rfl; exact Nat.sub_le _ _; exact Nat.sub_le _ _
  let lb (t : ℕ) : Fin (m+1) := ⟨(if sd t then m - z t else z t) % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have hlb {t} (ht : t < 65536 * 2^E) : (lb t).val = if sd t then m - z t else z t := Nat.mod_eq_of_lt (by have := zle t; split <;> omega)
  -- facts in a half epoch
  have big {t} (ht : t ∈ T) (h1 : ¬ t < 65536) : ep t < 2*E ∧ tb (ep t) ≤ t ∧ t < tb (ep t) + 256 * ro (ep t) ∧ st t ∈ B (ep t) ∧ st t = s (ep t) t ∧ z t = t - a (ep t) (st t) ∧
      (if ep t % 2 = 0 then 9 * ro (ep t) ≤ a (ep t) (st t) ∧ a (ep t) (st t) < 10 * ro (ep t) else 13 * ro (ep t) ≤ a (ep t) (st t) ∧ a (ep t) (st t) < 14 * ro (ep t)) := by
    obtain ⟨h2, h3, h4⟩ := hep t (by omega) (mem_range.1 (mem_filter.1 ht).1)
    have h5 : st t = s (ep t) t := if_neg h1
    have h6 : st t ∈ B (ep t) := by rw [h5]; exact (hs (ep t) h2).1 t ht h3 h4
    refine ⟨h2, h3, h4, h6, h5, if_neg h1, ?_⟩
    have h7 := (mem_filter.1 ((hB _ h2).2.1 _ h6)).2
    by_cases h8 : ep t % 2 = 0
    · simp only [a, if_pos h8] at h7 ⊢; exact h7
    · simp only [a, if_neg h8] at h7 ⊢; exact h7
  have zr {t} (ht : t ∈ T) (h1 : ¬ t < 65536) : if ep t % 2 = 0 then 502 * ro (ep t) ≤ z t ∧ z t < 759 * ro (ep t) else 754 * ro (ep t) ≤ z t ∧ z t < 1011 * ro (ep t) := by
    obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := big ht h1
    have h9 := ro_pos (ep t)
    rw [tb] at h3 h4
    by_cases h10 : ep t % 2 = 0
    · rw [if_pos h10] at h3 h4 h8 ⊢; omega
    · rw [if_neg h10] at h3 h4 h8 ⊢; omega
  -- on each side the distance increases
  have mono {t t'} (ht : t ∈ T) (ht' : t' ∈ T) (htt : t < t') (hsd : sd t ↔ sd t') : z t < z t' := by
    by_cases h1 : t' < 65536
    · have h0 : t < 65536 := by omega
      simp only [sd, z, if_pos h1, if_pos h0] at hsd ⊢
      by_cases h2 : Ut t
      · rw [if_pos h2, if_pos (hsd.1 h2)]; exact htt
      · rw [if_neg h2, if_neg fun h => h2 (hsd.2 h)]
        have : 1024 ≤ t := Nat.le_of_not_lt fun h => h2 (.inl h)
        omega
    have r' := zr ht' h1
    by_cases h0 : t < 65536
    · have h3 := ro_pos (ep t')
      simp only [sd, if_pos h0, if_neg h1] at hsd
      by_cases h2 : Ut t
      · rw [if_pos (hsd.1 h2)] at r'
        have h4 : z t = t := (if_pos h0).trans (if_pos h2)
        have h5 := Ut_lt h2
        omega
      · rw [if_neg fun h => h2 (hsd.2 h)] at r'
        have := zle t
        omega
    · have r := zr ht h0
      obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := big ht h0
      obtain ⟨q2, q3, q4, q5, q6, q7, q8⟩ := big ht' h1
      simp only [sd, if_neg h0, if_neg h1] at hsd
      have h2 : ep t ≤ ep t' := Nat.le_of_not_lt fun h => by
        have h3 := tb_mono (show ep t' + 1 ≤ ep t from h)
        rw [← tb_next] at h3; omega
      rcases h2.eq_or_lt with h2 | h2
      · have h3 := (hs (ep t) p2).2.1 t ht t' ht' p3 htt (by rw [h2]; exact q4)
        rw [← p6, h2, ← q6] at h3
        have h9 := ro_pos (ep t')
        rw [p7, q7, h2]
        rw [h2] at p8 p3
        rw [tb] at p3
        by_cases h10 : ep t' % 2 = 0
        · rw [if_pos h10] at p3 p8; omega
        · rw [if_neg h10] at p3 p8; omega
      · have h3 : 2 * ro (ep t) ≤ ro (ep t') := by
          rw [← ro_succ2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
        have h9 := ro_pos (ep t)
        by_cases h10 : ep t % 2 = 0
        · rw [if_pos h10] at r; rw [if_pos (hsd.1 h10)] at r'; omega
        · rw [if_neg h10] at r; rw [if_neg fun h => h10 (hsd.2 h)] at r'; omega
  -- fibres
  have fib (y : Fin (m+1)) : (T.filter fun t => st t = y).card ≤ (Lv y).card := by
    by_cases hy : y = u ∨ y = v
    · have h1 : (T.filter fun t => st t = y).card ≤ 65536 := by
        refine (card_le_card (t:=range 65536) fun t ht => mem_range.2 (Classical.byContradiction fun h1 => ?_)).trans (card_range _).le
        obtain ⟨h2, h3⟩ := mem_filter.1 ht
        obtain ⟨p2, _, _, p5, _⟩ := big h2 h1
        rw [h3] at p5
        rcases hy with rfl | rfl
        · exact (hB _ p2).2.2.1 p5
        · exact (hB _ p2).2.2.2 p5
      rcases hy with rfl | rfl
      · exact h1.trans Lu
      · exact h1.trans Lv'
    · rw [not_or] at hy
      have h0 {t} (ht : t ∈ T.filter fun t => st t = y) : ¬ t < 65536 := fun h1 => by
        have h2 := (mem_filter.1 ht).2
        simp only [st, if_pos h1] at h2
        split at h2
        · exact hy.1 h2.symm
        · exact hy.2 h2.symm
      rcases (T.filter fun t => st t = y).eq_empty_or_nonempty with h1 | ⟨t₀, h1⟩
      · rw [h1, card_empty]; exact Nat.zero_le _
      obtain ⟨p2, p3, p4, p5, p6, _⟩ := big (mem_filter.1 h1).1 (h0 h1)
      rw [(mem_filter.1 h1).2] at p5
      refine (card_le_card fun t ht => ?_).trans ((hs (ep t₀) p2).2.2 y p5)
      obtain ⟨h2, h3⟩ := mem_filter.1 ht
      obtain ⟨q2, q3, q4, q5, q6, _⟩ := big h2 (h0 ht)
      rw [h3] at q5
      have h4 : ep t = ep t₀ := Classical.byContradiction fun h4 => disjoint_left.1 (hBd _ q2 _ p2 h4) q5 p5
      rw [h4] at q3 q4 q6
      exact mem_filter.2 ⟨mem_filter.2 ⟨h2, q3, q4⟩, by rw [← q6]; exact h3⟩
  obtain ⟨lf, lf1, lf2⟩ := fiber_inj T st Lv fun y => by convert fib y
  have mT {t} (h1 : t < 65536 * 2^E) (h2 : t ∉ U) : t ∈ T := mem_filter.2 ⟨mem_range.2 h1, h2⟩
  have hap : 1024 * 2^0 = 1024 := rfl
  refine ⟨st, lf, lb, fun t ht htU => ⟨?_, lf1 t (mT ht htU), ?_, ?_⟩, fun t ht htU t' ht' htU' => ⟨fun h => ?_, lf2 t (mT ht htU) t' (mT ht' htU')⟩⟩
  · by_cases h1 : t < 65536
    · simp only [st, if_pos h1]; split
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · obtain ⟨p2, _, _, p5, _⟩ := big (mT ht htU) h1
      exact .inr (.inr ⟨_, p2, p5⟩)
  · have h0 := hlb ht
    have hle := zle t
    unfold distLabel
    rw [h0]
    by_cases h1 : t < 65536
    · by_cases h2 : Ut t
      · have e1 : st t = u := (if_pos h1).trans (if_pos h2)
        have e2 : z t = t := (if_pos h1).trans (if_pos h2)
        have e3 : sd t := by simp only [sd, if_pos h1]; exact h2
        rw [e1, fu, if_pos e3, e2]; omega
      · have e1 : st t = v := (if_pos h1).trans (if_neg h2)
        have e2 : z t = t - e := (if_pos h1).trans (if_neg h2)
        have e3 : ¬ sd t := by simp only [sd, if_pos h1]; exact h2
        have e4 : 1024 ≤ t := Nat.le_of_not_lt fun h => h2 (.inl h)
        rw [e1, fv, if_neg e3, e2]; omega
    · obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := big (mT ht htU) h1
      have h9 := ro_pos (ep t)
      have hf := Nat.lt_succ_iff.1 (fc (st t)).isLt
      rw [tb] at p3
      by_cases h2 : ep t % 2 = 0
      · have e3 : sd t := by simp only [sd, if_neg h1]; exact h2
        simp only [a, if_pos h2] at p7 p8
        rw [if_pos h2] at p3
        rw [if_pos e3, p7]; omega
      · have e3 : ¬ sd t := by simp only [sd, if_neg h1]; exact h2
        simp only [a, if_neg h2] at p7 p8
        rw [if_neg h2] at p3
        rw [if_neg e3, p7]; omega
  · have h0 := hlb ht
    have hle := zle t
    by_cases h1 : t < 65536
    · by_cases h2 : Ut t
      · have e2 : z t = t := (if_pos h1).trans (if_pos h2)
        have e3 : sd t := by simp only [sd, if_pos h1]; exact h2
        rw [if_pos e3, e2] at h0
        refine .inl ⟨t, by have := Ut_lt h2; omega, ?_, h0, fun _ => rfl⟩
        rcases h2 with h2 | ⟨i, hi, h2⟩
        · exact .inl h2
        · exact .inr ⟨i, .inl ⟨hi, h2⟩⟩
      · have e2 : z t = t - e := (if_pos h1).trans (if_neg h2)
        have e3 : ¬ sd t := by simp only [sd, if_pos h1]; exact h2
        rw [if_neg e3, e2] at h0
        obtain ⟨i, hi, h3, h4⟩ := not_Ut h2 h1
        have h5 : 1 ≤ 2^i := Nat.one_le_two_pow
        exact .inr ⟨t - e, by omega, ⟨i, .inl ⟨hi, by omega, by omega⟩⟩, h0⟩
    · have r := zr (mT ht htU) h1
      have h9 := ro_pos (ep t)
      by_cases h2 : ep t % 2 = 0
      · have e3 : sd t := by simp only [sd, if_neg h1]; exact h2
        rw [if_pos h2] at r
        rw [if_pos e3] at h0
        have h10 : 2^(ep t/2) * 2 ≤ 2^E := by rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by have := (big (mT ht htU) h1).1; omega)
        have h11 : ro (ep t) = 128 * 2^(ep t/2) := rfl
        exact .inl ⟨z t, by omega, .inr ⟨ep t / 2, .inr (by rw [ro] at r; omega)⟩, h0, fun h => by omega⟩
      · have e3 : ¬ sd t := by simp only [sd, if_neg h1]; exact h2
        rw [if_neg h2] at r
        rw [if_neg e3] at h0
        exact .inr ⟨z t, by omega, ⟨ep t / 2, .inr (by rw [ro] at r; omega)⟩, h0⟩
  · have h1 := congrArg Fin.val h
    rw [hlb ht, hlb ht'] at h1
    have h2 := zle t
    have h3 := zle t'
    have h4 : (sd t ↔ sd t') ∧ z t = z t' := by
      by_cases a1 : sd t <;> by_cases a2 : sd t' <;> simp only [a1, a2, if_true, if_false] at h1 ⊢
      · exact ⟨trivial, by omega⟩
      · exfalso; omega
      · exfalso; omega
      · exact ⟨trivial, h1⟩
    refine Classical.byContradiction fun h5 => ?_
    rcases Nat.lt_or_gt_of_ne h5 with h5 | h5
    · exact absurd h4.2 (mono (mT ht htU) (mT ht' htU') h5 h4.1).ne
    · exact absurd h4.2 (mono (mT ht' htU') (mT ht htU) h5 h4.1.symm).ne'

end LargeTrees.Place
