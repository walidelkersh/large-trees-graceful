import LargeTrees.BoundedSkeleton.FinalTree

/-!
# Preparing one edge (Younso, `fixed.tex`, "Preparing one edge per layer")

In a graceful labelling with `M` edges, translate all labels by `2H` and replace the edge `x < y`
(position `h` of chain `i₀`) by the ordinary local operation of half-width `H`; the new maximum is
`N' = M + 4H`. The joining edge into block zero becomes a chain edge with labels `C + x` and
`N' - (2A - 1 - (C + x))`. Every other edge keeps its place (shifted by `shiftPos`) and its labels
(plus `2H`).
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

theorem lab_U' (N H x : ℕ) : lab N (false, 2 * (H : ℤ) + x) = 2 * H + x := by
  show (2 * (H : ℤ) + x).toNat = 2 * H + x
  omega

/-- **F.4, one preparation.** -/
theorem prep {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R M : ℕ} (hC : IsChains m π L c R M)
    {i₀ h : ℕ} (hi : i₀ < m) (hh : h < L i₀) {x y : ℕ}
    (hxy : (c i₀ h = x ∧ c i₀ (h + 1) = y) ∨ (c i₀ h = y ∧ c i₀ (h + 1) = x))
    (hyM : y ≤ M) {H : ℕ} {t A : ℤ} (hL : LocOK x y H t A) :
    ∃ (c' : ℕ → ℕ → ℕ) (C : ℤ) (hp : ℕ),
      IsChains m π (Function.update L i₀ (L i₀ + 4 * H)) c' (R + 2 * H) (2 * (2 * H) + M) ∧
      2 * C = A + 2 * H + y + t ∧ hp < L i₀ + 4 * H ∧
      ((c' i₀ hp = lab (2 * (2 * H) + M) (false, C + x) ∧
          c' i₀ (hp + 1) = lab (2 * (2 * H) + M) (true, 2 * A - 1 - (C + x))) ∨
        (c' i₀ hp = lab (2 * (2 * H) + M) (true, 2 * A - 1 - (C + x)) ∧
          c' i₀ (hp + 1) = lab (2 * (2 * H) + M) (false, C + x))) ∧
      (∀ i h', h' < L i → (i ≠ i₀ ∨ h' ≠ h) →
        shiftPos i₀ h (4 * H) i h' < Function.update L i₀ (L i₀ + 4 * H) i ∧
        c' i (shiftPos i₀ h (4 * H) i h') = c i h' + 2 * H ∧
        c' i (shiftPos i₀ h (4 * H) i h' + 1) = c i (h' + 1) + 2 * H) ∧
      (∀ h', h' ≠ h → shiftPos i₀ h (4 * H) i₀ h' ≠ hp) := by
  obtain ⟨p₁, p₂, C, hC2, hP, ⟨q, hq⟩, ⟨q', hq'⟩⟩ :=
    localOp0 hL.hx hL.hxy hL.hH hL.ht1 hL.ht2 hL.hA1 hL.hA2 hL.hpar
  set N := 2 * (2 * H) + M with hN
  have hxy' : x < y := by have := hL.hxy; omega
  -- the orientation of the edge in its chain
  have hor : ∃ (p : List BV) (a b : BV) (k₀ : ℕ),
      PD p a b ({(false, 2 * (H : ℤ) + x)} + {(false, 2 * (H : ℤ) + y)} + bands 0 (2 * H))
        (Finset.Ico 0 (4 * (H : ℤ))).val {(y : ℤ) - x} ∧
      c i₀ h + 2 * H = lab N a ∧ c i₀ (h + 1) + 2 * H = lab N b ∧
      ({lab N a} + {lab N b} : Multiset ℕ) = {2 * H + x} + {2 * H + y} ∧
      len s(lab N a, lab N b) = y - x ∧ k₀ + 1 < p.length ∧
      (((p.map (lab N)).getD k₀ 0 = lab N (false, C + x) ∧
          (p.map (lab N)).getD (k₀ + 1) 0 = lab N (true, 2 * A - 1 - (C + x))) ∨
        ((p.map (lab N)).getD k₀ 0 = lab N (true, 2 * A - 1 - (C + x)) ∧
          (p.map (lab N)).getD (k₀ + 1) 0 = lab N (false, C + x))) := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨p₁ ++ p₂, _, _, q.length, hP, by rw [lab_U', h1]; ring, by rw [lab_U', h2]; ring,
        by rw [lab_U', lab_U'], by rw [lab_U', lab_U', len_mk]; omega, ?_, Or.inl ⟨?_, ?_⟩⟩
      · rw [hq, hq']; simp
      · rw [hq, hq', List.map_append, List.map_append, List.getD_append _ _ _ _ (by simp),
          List.getD_append_right _ _ _ _ (by simp)]
        simp
      · rw [hq, hq', List.map_append, List.map_append, List.getD_append_right _ _ _ _ (by simp)]
        simp
    · refine ⟨(p₁ ++ p₂).reverse, _, _, q'.length, hP.reverse, by rw [lab_U', h1]; ring,
        by rw [lab_U', h2]; ring, by rw [lab_U', lab_U']; exact add_comm _ _,
        by rw [lab_U', lab_U', len_mk]; omega, ?_, Or.inr ⟨?_, ?_⟩⟩
      · rw [hq, hq']; simp
      · rw [hq, hq', List.reverse_append, List.reverse_cons, List.reverse_append,
          List.map_append, List.map_append, List.getD_append _ _ _ _ (by simp),
          List.getD_append_right _ _ _ _ (by simp)]
        simp
      · rw [hq, hq', List.reverse_append, List.reverse_cons, List.reverse_append,
          List.map_append, List.map_append, List.getD_append_right _ _ _ _ (by simp)]
        simp
  obtain ⟨p, a, b, k₀, hPD, ha, hb, hab, hlen, hk₀, hjoin⟩ := hor
  have hM : ∀ w ∈ ({(false, 2 * (H : ℤ) + x)} + {(false, 2 * (H : ℤ) + y)} + bands 0 (2 * H) :
      Multiset BV), 0 ≤ w.2 ∧ w.2 ≤ (N : ℤ) := by
    intro w hw
    rcases mem_add.1 hw with hw | hw
    · rcases mem_add.1 hw with hw | hw <;> rw [mem_singleton] at hw <;> subst hw <;> dsimp only <;>
        constructor <;> omega
    · have := mem_bands hw
      constructor <;> omega
  have hX : ∀ s ∈ (Finset.Ico 0 (4 * (H : ℤ))).val, s ≤ (N : ℤ) := by
    intro s hs
    rw [Finset.mem_val, Finset.mem_Ico] at hs
    omega
  have hne : lab N a ≠ lab N b := by
    intro hab'
    rw [hab', len_mk] at hlen
    omega
  obtain ⟨Q, Len', hC', hQ, hLen, hmap⟩ := (hC.on.shift (2 * H)).insertPD hi hh N hPD ha hb hne hM hX
  have hQc : Q.length = 4 * H := by
    have hc := congrArg card hQ
    simp only [card_add, card_singleton, Multiset.coe_card, card_map] at hc
    rw [show (2 * (H : ℤ)) = ((2 * H : ℕ) : ℤ) by push_cast; ring, card_bands] at hc
    omega
  have hQs : (Q : Multiset ℕ) = (bands 0 ((2 * H : ℕ) : ℤ)).map (lab N) := by
    rw [Multiset.map_add, Multiset.map_add, map_singleton, map_singleton, lab_U', lab_U', add_assoc,
      hab, show (2 * (H : ℤ)) = ((2 * H : ℕ) : ℤ) by push_cast; ring] at hQ
    exact add_right_cancel (hQ.trans (add_comm _ _))
  have hLs : Len' = lens (N + 1) := by
    rw [map_singleton, show ((y : ℤ) - x).toNat = y - x by omega, ← hlen, ← add_assoc] at hLen
    rw [add_right_cancel hLen, hN, ← lengths_final (2 * H) M]
    congr 2
    push_cast; ring_nf
  have hC'' := (hC'.cast (by rw [hQs, labels_final]) hLs).chains
  rw [hQc] at hC''
  have hpl : p.length = Q.length + 2 := by have := congrArg List.length hmap; simpa using this
  refine ⟨_, C, h + k₀, hC'', hC2, by omega, ?_, fun i h' hh' hne' => ?_, fun h' hh' => ?_⟩
  · have e1 := ins_seg (fun j => c i₀ j + 2 * H) h Q (k := k₀) (by
      have := congrArg List.length hmap; simp at this; omega)
    have e2 := ins_seg (fun j => c i₀ j + 2 * H) h Q (k := k₀ + 1) (by
      have := congrArg List.length hmap; simp at this; omega)
    simp only [Function.update_self, ← Nat.add_assoc] at e1 e2 ⊢
    rw [e1, e2]
    simp only [seg, ha, hb, ← hmap]
    exact hjoin
  · by_cases hii : i = i₀
    · subst hii
      have hne'' : h' ≠ h := by tauto
      have hsh := ins_shift (fun j => c i j + 2 * H) h Q hne''
      rw [hQc] at hsh
      simp only [shiftPos, true_and, Function.update_self]
      refine ⟨?_, hsh.1, hsh.2⟩
      split_ifs <;> omega
    · simp only [shiftPos, hii, false_and, if_false, Function.update_of_ne hii, and_true]
      exact hh'
  · have := congrArg List.length hmap
    simp at this
    simp only [shiftPos, true_and]
    split_ifs <;> omega

/-! ### Choosing the residues -/

theorem odd_dvd_of_dvd_two_mul {l z : ℤ} (hl : l % 2 = 1) (h : l ∣ 2 * z) : l ∣ z := by
  obtain ⟨e, he⟩ := h
  have hk : 2 * ((l + 1) / 2) = l + 1 := by omega
  exact ⟨(l + 1) / 2 * e - z, by linear_combination (l + 1) / 2 * he - z * hk⟩

/-- **Residues (F.4).** For odd `l` and `H ≥ 200 l`, choose `t ∈ [1, l]` and `A ∈ [.79H, .81H]` with
`A + y + t` even, `2A ≡ N + 1` and `A + 2H + y + t ≡ 2(ρ - x)` modulo `l`. -/
theorem choose_tA {l : ℕ} (hl : l % 2 = 1) {H : ℕ} (hH : 200 * l ≤ H) (x y : ℤ) (N ρ : ℤ) :
    ∃ t A : ℤ, 1 ≤ t ∧ t ≤ l ∧ 79 * (H : ℤ) ≤ 100 * A ∧ 100 * A ≤ 81 * (H : ℤ) ∧
      (A + y + t) % 2 = 0 ∧ (l : ℤ) ∣ 2 * A - (N + 1) ∧
      (l : ℤ) ∣ A + 2 * H + y + t - 2 * (ρ - x) := by
  have hl1 : (1 : ℤ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hlo : (l : ℤ) % 2 = 1 := by exact_mod_cast hl
  have hH' : (200 : ℤ) * l ≤ H := by exact_mod_cast hH
  obtain ⟨k, hk2⟩ : ∃ k : ℤ, 2 * k = l + 1 := ⟨(l + 1) / 2, by omega⟩
  obtain ⟨α, qα, hα0, hαl, hαd⟩ : ∃ α qα : ℤ, 0 ≤ α ∧ α < l ∧ (N + 1) * k = l * qα + α :=
    ⟨_, _, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.ediv_add_emod _ _).symm⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = 2 * (ρ - x) - α - 2 * H - y := ⟨_, rfl⟩
  obtain ⟨r, qz, hr0, hrl, hzd⟩ : ∃ r qz : ℤ, 0 ≤ r ∧ r < l ∧ z = l * qz + r :=
    ⟨z % l, z / l, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.ediv_add_emod _ _).symm⟩
  obtain ⟨t, e, ht1, ht2, he⟩ : ∃ t e : ℤ, 1 ≤ t ∧ t ≤ l ∧ t - z = l * e := by
    by_cases h0 : r = 0
    · exact ⟨l, 1 - qz, hl1, le_rfl, by rw [hzd, h0]; ring⟩
    · exact ⟨r, -qz, by omega, by omega, by rw [hzd]; ring⟩
  obtain ⟨q, r', hqd, hr'⟩ : ∃ q r' : ℕ, 79 * H = 100 * l * q + r' ∧ r' < 100 * l :=
    ⟨_, _, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
  have hqd' : (79 : ℤ) * H = 100 * l * q + r' := by exact_mod_cast hqd
  have hr'' : (r' : ℤ) < 100 * l := by exact_mod_cast hr'
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = l * ((q : ℤ) + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs, hspar⟩ : ∃ s : ℤ, (s = q + 1 ∨ s = q + 2) ∧ (α + l * s + y + t) % 2 = 0 := by
    by_cases h : (α + P + y + t) % 2 = 0
    · exact ⟨q + 1, Or.inl rfl, by rw [← hP]; exact h⟩
    · refine ⟨q + 2, Or.inr rfl, ?_⟩
      rw [show (l : ℤ) * (q + 2) = P + l by rw [hP]; ring]
      omega
  refine ⟨t, α + l * s, ht1, ht2, ?_, ?_, hspar, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> nlinarith
  · rcases hs with rfl | rfl <;> nlinarith
  · exact ⟨(N + 1) - 2 * qα + 2 * s, by linear_combination (-2 : ℤ) * hαd + (N + 1) * hk2⟩
  · exact ⟨s + e, by linear_combination he + hz⟩

theorem IsChains.label_le {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ}
    (hC : IsChains m π L c R N) {i j : ℕ} (hi : i < m) (h1 : 1 ≤ j) (hj : j ≤ L i) :
    c i j ≤ N := by
  have hmem : c i j ∈ ({R} + ∑ i ∈ Finset.range m, (range (L i)).map (fun j => c i (j + 1)) :
      Multiset ℕ) := by
    refine mem_add.2 (Or.inr ((Finset.mem_sum _ _).2 ⟨i, Finset.mem_range.2 hi, ?_⟩))
    exact mem_map.2 ⟨j - 1, mem_range.2 (by omega), by rw [Nat.sub_add_cancel h1]⟩
  rw [hC.labels, mem_range] at hmem
  omega

/-- Future shift of a prepared edge after stage `n`. -/
def futShift (H' : ℕ → ℕ) (a n : ℕ) : ℤ := 2 * ∑ k ∈ Finset.Ico n (a + 1), (H' k : ℤ)

theorem futShift_succ (H' : ℕ → ℕ) {a n : ℕ} (hn : n ≤ a) :
    futShift H' a n = futShift H' a (n + 1) + 2 * H' n := by
  rw [futShift, futShift, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  ring

/-- **F.4, all preparations.** Edge `e j` (position `≥ 1`, difference `≥ D`) of chain `ch j` is
prepared with half-width `H' j`, in the order `j = 0, …, a`; its joining edge ends with labels
`u j < v j`, both `≡ ρ j` modulo the odd `l j ≤ D`. -/
theorem prepAll {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R M : ℕ} (hC : IsChains m π L c R M)
    (a D : ℕ) (ch e H' l : ℕ → ℕ) (ρ : ℕ → ℤ) (hch : ∀ j ≤ a, ch j < m)
    (he : ∀ j ≤ a, 1 ≤ e j ∧ e j < L (ch j))
    (hdiff : ∀ j ≤ a, c (ch j) (e j) + D ≤ c (ch j) (e j + 1) ∨
      c (ch j) (e j + 1) + D ≤ c (ch j) (e j))
    (hinj : ∀ j ≤ a, ∀ j' ≤ a, ch j = ch j' → e j = e j' → j = j')
    (hl : ∀ j ≤ a, l j % 2 = 1 ∧ l j ≤ D)
    (hH : ∀ j ≤ a, 100 * (M + 4 * ∑ k ∈ Finset.range j, H' k + 10) + 200 * D ≤ H' j) :
    ∀ n ≤ a + 1, ∃ (Ln : ℕ → ℕ) (cn : ℕ → ℕ → ℕ) (Rn : ℕ) (pos u v : ℕ → ℕ),
      IsChains m π Ln cn Rn (M + 4 * ∑ k ∈ Finset.range n, H' k) ∧
      (∀ i, Ln i = L i + ∑ j ∈ Finset.range n, if ch j = i then 4 * H' j else 0) ∧
      (∀ j < n, pos j < Ln (ch j) ∧
        ((cn (ch j) (pos j) = u j ∧ cn (ch j) (pos j + 1) = v j) ∨
          (cn (ch j) (pos j) = v j ∧ cn (ch j) (pos j + 1) = u j)) ∧ u j < v j ∧
        (l j : ℤ) ∣ u j + futShift H' a n - ρ j ∧ (l j : ℤ) ∣ v j + futShift H' a n - ρ j) ∧
      (∀ j, n ≤ j → j ≤ a → 1 ≤ pos j ∧ pos j < Ln (ch j) ∧
        (cn (ch j) (pos j) + D ≤ cn (ch j) (pos j + 1) ∨
          cn (ch j) (pos j + 1) + D ≤ cn (ch j) (pos j))) ∧
      (∀ j ≤ a, ∀ j' ≤ a, ch j = ch j' → pos j = pos j' → j = j')
  | 0, _ => ⟨L, c, R, e, fun _ => 0, fun _ => 0, by simpa using hC, fun i => by simp,
      fun j hj => absurd hj (by omega), fun j _ hj => ⟨(he j hj).1, (he j hj).2, hdiff j hj⟩,
      hinj⟩
  | n + 1, hn => by
    obtain ⟨Ln, cn, Rn, pos, u, v, hCn, hLn, hprep, hpend, hinjn⟩ := prepAll hC a D ch e H' l ρ
      hch he hdiff hinj hl hH n (by omega)
    have hna : n ≤ a := by omega
    obtain ⟨hp1, hpL, hpd⟩ := hpend n le_rfl hna
    set Mn := M + 4 * ∑ k ∈ Finset.range n, H' k with hMn
    have hxM : cn (ch n) (pos n) ≤ Mn := hCn.label_le (hch n hna) hp1 hpL.le
    have hyM : cn (ch n) (pos n + 1) ≤ Mn := hCn.label_le (hch n hna) (by omega) hpL
    -- the edge as x < y
    obtain ⟨x, y, hxy, hxyD, hyMn⟩ : ∃ x y : ℕ, ((cn (ch n) (pos n) = x ∧ cn (ch n) (pos n + 1) = y) ∨
        (cn (ch n) (pos n) = y ∧ cn (ch n) (pos n + 1) = x)) ∧ x + D ≤ y ∧ y ≤ Mn := by
      rcases hpd with h | h
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h, hyM⟩
      · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h, hxM⟩
    obtain ⟨hlo, hlD⟩ := hl n hna
    have hHn := hH n hna
    obtain ⟨t, A, ht1, ht2, hA1, hA2, hpar, hdA, hdC⟩ := choose_tA hlo (H := H' n) (by omega)
      (x : ℤ) (y : ℤ) ((2 * (2 * H' n) + Mn : ℕ) : ℤ) (ρ n - futShift H' a (n + 1))
    have hl1 : 1 ≤ l n := by omega
    have hLoc : LocOK x y (H' n) t A := ⟨by positivity, by omega, by omega,
      ht1, by omega, hA1, hA2, hpar⟩
    obtain ⟨c', C, hp, hC', hC2, hpL', hjoin, htrack, hnohit⟩ :=
      prep hCn (hch n hna) hpL hxy hyMn hLoc
    -- the new prepared labels
    set N' := 2 * (2 * H' n) + Mn with hN'
    have hCx : 0 ≤ C + x ∧ 0 ≤ 2 * A - 1 - (C + x) ∧ 2 * A < (N' : ℤ) := by
      refine ⟨by omega, by omega, by omega⟩
    have hu' : lab N' (false, C + x) = (C + x).toNat := rfl
    have hv' : lab N' (true, 2 * A - 1 - (C + x)) = ((N' : ℤ) - (2 * A - 1 - (C + x))).toNat := rfl
    let pos' : ℕ → ℕ := fun j => if j = n then hp else shiftPos (ch n) (pos n) (4 * H' n) (ch j) (pos j)
    let u' : ℕ → ℕ := fun j => if j = n then (C + x).toNat else u j + 2 * H' n
    let v' : ℕ → ℕ := fun j => if j = n then ((N' : ℤ) - (2 * A - 1 - (C + x))).toNat
      else v j + 2 * H' n
    have hdn : ∀ j ≤ a, j ≠ n → ch j = ch n → pos j ≠ pos n := fun j hj hjn hcc hpp =>
      hjn (hinjn j hj n hna hcc hpp)
    refine ⟨Function.update Ln (ch n) (Ln (ch n) + 4 * H' n), c', Rn + 2 * H' n, pos', u', v', ?_,
      fun i => ?_, fun j hj => ?_,
      fun j hj1 hj2 => ?_, fun j hj j' hj' hcc hpp => ?_⟩
    · rw [show M + 4 * ∑ k ∈ Finset.range (n + 1), H' k = 2 * (2 * H' n) + Mn by
        rw [Finset.sum_range_succ, hMn]; ring]
      exact hC'
    · rw [Finset.sum_range_succ, Function.update_apply]
      simp only [hLn]
      split_ifs with h1 h2 h2
      · subst h1; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · -- an earlier prepared edge
        have hjn : j ≠ n := by omega
        obtain ⟨hpj, hor, huv, hdu, hdv⟩ := hprep j hj
        have hne : ch j ≠ ch n ∨ pos j ≠ pos n := by
          by_cases hcc : ch j = ch n
          · exact Or.inr (hdn j (by omega) hjn hcc)
          · exact Or.inl hcc
        obtain ⟨hb, hc1, hc2⟩ := htrack (ch j) (pos j) hpj hne
        simp only [pos', u', v', if_neg hjn]
        refine ⟨hb, ?_, by omega, ?_, ?_⟩
        · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [hc1, h1], by rw [hc2, h2]⟩
          · exact Or.inr ⟨by rw [hc1, h1], by rw [hc2, h2]⟩
        · rw [futShift_succ H' hna] at hdu
          convert hdu using 1; push_cast; ring
        · rw [futShift_succ H' hna] at hdv
          convert hdv using 1; push_cast; ring
      · -- the new prepared edge
        have hj' : n = j := hj.symm
        subst hj'
        simp only [pos', u', v', if_true]
        refine ⟨by rw [Function.update_self]; omega, ?_, ?_, ?_, ?_⟩
        · rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · omega
        · rw [Int.toNat_of_nonneg hCx.1]
          refine odd_dvd_of_dvd_two_mul (by exact_mod_cast hlo) ?_
          convert hdC using 1
          linear_combination hC2
        · rw [Int.toNat_of_nonneg (by omega)]
          obtain ⟨d1, hd1⟩ := hdA
          obtain ⟨d2, hd2⟩ := odd_dvd_of_dvd_two_mul (by exact_mod_cast hlo)
            (show (l n : ℤ) ∣ 2 * (C + x - (ρ n - futShift H' a (n + 1))) from by
              convert hdC using 1; linear_combination hC2)
          exact ⟨d2 - d1, by linear_combination hd2 - hd1⟩
    · -- a pending edge
      have hjn : j ≠ n := by omega
      obtain ⟨hp1j, hpj, hdj⟩ := hpend j (by omega) hj2
      have hne : ch j ≠ ch n ∨ pos j ≠ pos n := by
        by_cases hcc : ch j = ch n
        · exact Or.inr (hdn j hj2 hjn hcc)
        · exact Or.inl hcc
      obtain ⟨hb, hc1, hc2⟩ := htrack (ch j) (pos j) hpj hne
      simp only [pos', if_neg hjn]
      refine ⟨?_, hb, ?_⟩
      · simp only [shiftPos]; split_ifs <;> omega
      · rw [hc1, hc2]; omega
    · -- injectivity
      by_cases hjn : j = n <;> by_cases hjn' : j' = n
      · rw [hjn, hjn']
      · simp only [pos', if_pos hjn, if_neg hjn'] at hpp
        rw [hjn] at hcc
        rw [← hcc] at hpp
        exact absurd hpp.symm (hnohit _ (hdn j' hj' hjn' hcc.symm))
      · simp only [pos', if_neg hjn, if_pos hjn'] at hpp
        rw [hjn'] at hcc
        rw [hcc] at hpp
        exact absurd hpp (hnohit _ (hdn j hj hjn hcc))
      · simp only [pos', if_neg hjn, if_neg hjn', shiftPos] at hpp
        have key : pos j = pos j' := by
          by_cases h0 : ch j = ch n
          · have h0' : ch j' = ch n := hcc ▸ h0
            have n1 := hdn j hj hjn h0
            have n2 := hdn j' hj' hjn' h0'
            simp only [h0, h0', true_and] at hpp
            split_ifs at hpp <;> omega
          · have h0' : ¬ ch j' = ch n := hcc ▸ h0
            simpa only [h0, h0', false_and, if_false] using hpp
        exact hinjn j hj j' hj' hcc key

end LargeTrees.BoundedSkeleton
