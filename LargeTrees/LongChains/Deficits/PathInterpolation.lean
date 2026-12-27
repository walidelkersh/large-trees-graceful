import LargeTrees.LongChains.Deficits.Prescribed

/-!
# Classes 3/4: interpolation on a path (Younso, `prescribed_deficits.tex` §§3–4)

`isEO_of_alpha`: an alpha labelling of an even path gives an endpoint order. `ray_pieces`: an interval of the infinite
path is cut into pieces with one mark each. Used in `LongChains/Deficits/PrescribedResidues.lean`.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset
open scoped Classical

/-! ### From alpha paths to endpoint orders -/

theorem PermOn.sum {f : ℕ → ℕ} {n : ℕ} (h : PermOn f n) : ∑ k ∈ range n, f k = ∑ k ∈ range n, k := by
  have h1 : (range n).image f = range n := eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx; exact mem_range.2 (h.1 (mem_range.1 hk))) (by
    rw [card_image_of_injOn fun a ha b hb hab => h.2 (mem_range.1 ha) (mem_range.1 hb) hab])
  calc ∑ k ∈ range n, f k = ∑ x ∈ (range n).image f, x := (sum_image (f := fun x : ℕ => x) (g := f) fun a ha b hb hab => h.2 (mem_range.1 ha) (mem_range.1 hb) hab).symm
    _ = _ := by rw [h1]

theorem sum_even_odd (v : ℕ → ℕ) : ∀ B, ∑ k ∈ range (2*B), v k = ∑ k ∈ range B, v (2*k) + ∑ k ∈ range B, v (2*k+1)
  | 0 => rfl
  | B + 1 => by rw [show 2*(B+1) = 2*B+1+1 by ring, sum_range_succ, sum_range_succ, sum_even_odd v B, sum_range_succ, sum_range_succ]; ring

/-- Index of a label within its band, counted from the outside. -/
def ixo (N a z : ℕ) : ℕ := if z < a then z else N - 1 - z

theorem isEO_of_alpha {B a : ℕ} {r : ℕ → ℕ} (hB : 1 ≤ B) (h : IsAlpha (pathV (2*B) r) (pathE (2*B) r) (2*B) a) : a = B ∧ IsEO B 0 (ixo (2*B) a (r 0)) (fun k => ixo (2*B) a (r k)) := by
  have hr : ∀ k < 2*B, r k < 2*B := fun k hk => by
    have : r k ∈ pathV (2*B) r := Multiset.mem_map_of_mem r (Multiset.mem_range.2 hk)
    rw [h.labels] at this; exact Multiset.mem_range.1 this
  have hinj : ∀ k < 2*B, ∀ j < 2*B, r k = r j → k = j := fun k hk j hj he =>
    (Multiset.nodup_map_iff_inj_on (Multiset.nodup_range _)).1 (show (pathV (2*B) r).Nodup by rw [h.labels]; exact Multiset.nodup_range _) k (Multiset.mem_range.2 hk) j (Multiset.mem_range.2 hj) he
  have hcr : ∀ k < 2*B - 1, (r k < a ∧ a ≤ r (k+1)) ∨ (r (k+1) < a ∧ a ≤ r k) := fun k hk => by
    obtain ⟨x, y, hxy, hx, hy, -⟩ := h.cross _ (Multiset.mem_map.2 ⟨k, Multiset.mem_range.2 hk, rfl⟩)
    rcases Sym2.eq_iff.1 hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have hside : ∀ k < B, (r (2*k) < a ↔ r 0 < a) ∧ (r (2*k+1) < a ↔ ¬ r 0 < a) := fun k => by
    induction k with
    | zero =>
      intro _
      have h1 : (r 0 < a ∧ a ≤ r 1) ∨ (r 1 < a ∧ a ≤ r 0) := hcr 0 (by omega)
      refine ⟨Iff.rfl, ?_⟩
      show r 1 < a ↔ _
      constructor <;> intro <;> omega
    | succ k ih => intro hk; have h1 := ih (by omega); have h2 := hcr (2*k+1) (by omega); have h3 := hcr (2*k+1+1) (by omega); rw [show 2*(k+1) = 2*k+1+1 by ring]; omega
  -- the cut is `B`
  have hlow : ∀ (g : ℕ → ℕ) (c : ℕ), (∀ k < B, g k < 2*B ∧ r (g k) < 2*B) → (∀ k < B, ∀ j < B, g k = g j → k = j) → (∀ k < B, r (g k) < c) → B ≤ c := fun g c g1 g2 g3 => by
    have : ((range B).image fun k => r (g k)) ⊆ range c := fun x hx => by obtain ⟨k, hk, rfl⟩ := mem_image.1 hx; exact mem_range.2 (g3 k (mem_range.1 hk))
    have h1 := card_le_card this
    rwa [card_image_of_injOn fun x hx y hy hxy => g2 x (mem_range.1 hx) y (mem_range.1 hy) (hinj _ (g1 x (mem_range.1 hx)).1 _ (g1 y (mem_range.1 hy)).1 hxy), card_range, card_range] at h1
  have hhigh : ∀ (g : ℕ → ℕ), (∀ k < B, g k < 2*B) → (∀ k < B, ∀ j < B, g k = g j → k = j) → (∀ k < B, a ≤ r (g k)) → B + a ≤ 2*B := fun g g1 g2 g3 => by
    have : ((range B).image fun k => r (g k)) ⊆ Ico a (2*B) := fun x hx => by obtain ⟨k, hk, rfl⟩ := mem_image.1 hx; exact mem_Ico.2 ⟨g3 k (mem_range.1 hk), hr _ (g1 k (mem_range.1 hk))⟩
    have h1 := card_le_card this
    have h2 := h.cut_le
    rw [card_image_of_injOn fun x hx y hy hxy => g2 x (mem_range.1 hx) y (mem_range.1 hy) (hinj _ (g1 x (mem_range.1 hx)) _ (g1 y (mem_range.1 hy)) hxy), card_range, Nat.card_Ico] at h1
    omega
  have he : ∀ k < B, 2*k < 2*B := fun k hk => by omega
  have ho : ∀ k < B, 2*k+1 < 2*B := fun k hk => by omega
  have haB : a = B := by
    by_cases h0 : r 0 < a
    · have h1 := hlow (fun k => 2*k) a (fun k hk => ⟨he k hk, hr _ (he k hk)⟩) (fun k _ j _ h => by simp only at h; omega) fun k hk => (hside k hk).1.2 h0
      have h2 := hhigh (fun k => 2*k+1) ho (fun k _ j _ h => by simp only at h; omega) fun k hk => by have := (hside k hk).2; show a ≤ r (2*k+1); omega
      omega
    · have h1 := hlow (fun k => 2*k+1) a (fun k hk => ⟨ho k hk, hr _ (ho k hk)⟩) (fun k _ j _ h => by simp only at h; omega) fun k hk => (hside k hk).2.2 h0
      have h2 := hhigh (fun k => 2*k) he (fun k _ j _ h => by simp only at h; omega) fun k hk => by have := (hside k hk).1; show a ≤ r (2*k); omega
      omega
  subst haB
  have hsame : ∀ x < 2*a, ∀ y < 2*a, (x < a ↔ y < a) → ixo (2*a) a x = ixo (2*a) a y → x = y := fun x hx y hy hxy h => by unfold ixo at h; split_ifs at h <;> omega
  have hlt : ∀ x < 2*a, ixo (2*a) a x < a := fun x hx => by unfold ixo; split_ifs <;> omega
  have evens : PermOn (fun k => ixo (2*a) a (r (2*k))) (a+0) := ⟨fun k hk => hlt _ (hr _ (he k hk)), fun k hk j hj hkj => by
    have := hinj _ (he k hk) _ (he j hj) (hsame _ (hr _ (he k hk)) _ (hr _ (he j hj)) ((hside k hk).1.trans (hside j hj).1.symm) hkj); omega⟩
  have odds : PermOn (fun k => ixo (2*a) a (r (2*k+1))) a := ⟨fun k hk => hlt _ (hr _ (ho k hk)), fun k hk j hj hkj => by
    have := hinj _ (ho k hk) _ (ho j hj) (hsame _ (hr _ (ho k hk)) _ (hr _ (ho j hj)) ((hside k hk).2.trans (hside j hj).2.symm) hkj); omega⟩
  have hlen : ∀ k < 2*a-1, ixo (2*a) a (r k) + ixo (2*a) a (r (k+1)) + len s(r k, r (k+1)) = 2*a - 1 := fun k hk => by
    have h1 := hcr k hk; have h2 := hr k (by omega); have h3 := hr (k+1) (by omega)
    rw [len_mk]; unfold ixo; split_ifs <;> omega
  have sums : PermOn (fun k => ixo (2*a) a (r k) + ixo (2*a) a (r (k+1))) (2*a+0-1) := by
    have hmem : ∀ k < 2*a-1, 1 ≤ len s(r k, r (k+1)) := fun k hk => by
      have : len s(r k, r (k+1)) ∈ (pathE (2*a) r).map len := Multiset.mem_map_of_mem len (Multiset.mem_map.2 ⟨k, Multiset.mem_range.2 hk, rfl⟩)
      rw [h.lengths, mem_lens] at this; exact this.1
    refine ⟨fun k hk => ?_, fun k hk j hj hkj => ?_⟩
    · have hk : k < 2*a-1 := hk
      have h1 := hlen k hk; have h2 := hmem k hk
      show ixo (2*a) a (r k) + ixo (2*a) a (r (k+1)) < 2*a-1; omega
    · have hk : k < 2*a-1 := hk
      have hj : j < 2*a-1 := hj
      have h1 := hlen k hk; have h2 := hlen j hj
      have hkj : ixo (2*a) a (r k) + ixo (2*a) a (r (k+1)) = ixo (2*a) a (r j) + ixo (2*a) a (r (j+1)) := hkj
      have h3 : ((Multiset.range (2*a-1)).map fun k => len s(r k, r (k+1))).Nodup := by
        have := h.lengths; rw [pathE, Multiset.map_map] at this
        exact (this ▸ nodup_lens _ : ((Multiset.range (2*a-1)).map (len ∘ fun k => s(r k, r (k+1)))).Nodup)
      exact (Multiset.nodup_map_iff_inj_on (Multiset.nodup_range _)).1 h3 k (Multiset.mem_range.2 hk) j (Multiset.mem_range.2 hj) (by omega)
  refine ⟨rfl, rfl, ?_, evens, odds, sums⟩
  -- the last index
  have g1 := PermOn.sum evens; have g2 := PermOn.sum odds; have g3 := PermOn.sum sums
  have g4 := sum_even_odd (fun k => ixo (2*a) a (r k)) a
  have hl0 := hlt _ (hr 0 (by omega))
  obtain ⟨M, hM⟩ : ∃ M, 2*a = M + 1 := ⟨2*a-1, by omega⟩
  have g5 := sum_range_succ (fun k => ixo (2*a) a (r k)) M
  have g6 := sum_range_succ' (fun k => ixo (2*a) a (r k)) M
  have g7 := sum_range_id_mul_two a
  have g8 := sum_range_id_mul_two M
  rw [show 2*a+0-1 = M by omega, sum_add_distrib] at g3
  rw [← hM] at g5 g6
  rw [add_zero] at g1
  show ixo (2*a) a (r (2*a+0-1)) = a + 0 - 1 - ixo (2*a) a (r 0)
  rw [show 2*a+0-1 = M by omega]
  have g9 : M*(M-1) + 2*(a-1) = 4*(a*(a-1))  := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
    obtain rfl : M = 2*b+1 := by omega
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
  omega

/-! ### The path on `ℕ` -/

/-- The path `0 – 1 – 2 – …`. -/
def ray : SimpleGraph ℕ where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm _ _ h := h.symm
  loopless _ h := by omega

theorem inner_ray {lo hi : ℕ} : (inner ray (Ico lo hi)).val = (Multiset.range (hi - lo - 1)).map fun k => s(lo + k, lo + (k+1)) := by
  have h1 : inner ray (Ico lo hi) = (range (hi-lo-1)).image fun k => s(lo+k, lo+(k+1)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_inner, mem_Ico, mem_Ico, mem_image]
      constructor
      · rintro ⟨h1, h2, h3 | h3⟩
        · exact ⟨x - lo, mem_range.2 (by omega), Sym2.eq_iff.2 (.inl ⟨by omega, by omega⟩)⟩
        · exact ⟨y - lo, mem_range.2 (by omega), Sym2.eq_iff.2 (.inr ⟨by omega, by omega⟩)⟩
      · rintro ⟨k, hk, he⟩
        have hk := mem_range.1 hk
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by omega, by omega, .inl (by omega)⟩
        · exact ⟨by omega, by omega, .inr (by omega)⟩
  rw [h1, image_val_of_injOn fun k _ j _ h => by rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega]; rfl

/-- An interval of the ray is cut into pieces with one mark each. -/
theorem ray_pieces (M : Finset ℕ) {lo : ℕ} : ∀ (c hi : ℕ), lo < hi → (M.filter (· ∈ Ico lo hi)).card ≤ c + 1 → ∃ c' ≤ c, Pieces ray (↑M) c' (Ico lo hi) (hi-1) := by
  intro c
  induction c with
  | zero =>
    intro hi hlt hc
    refine ⟨0, le_rfl, .one (m := hi-lo) (v := fun k => lo + k) (by omega) (fun a _ b _ h => by simp only at h; omega) ?_ inner_ray (mem_Ico.2 ⟨by omega, by omega⟩) fun x hx y hy hxm hym => ?_⟩
    · ext x; simp only [mem_Ico, mem_image, mem_range]; exact ⟨fun h => ⟨x-lo, by omega, by omega⟩, fun ⟨k, hk, h⟩ => by omega⟩
    · exact card_le_one.1 hc x (mem_filter.2 ⟨mem_coe.1 hxm, hx⟩) y (mem_filter.2 ⟨mem_coe.1 hym, hy⟩)
  | succ c ih =>
    intro hi hlt hc
    by_cases h1 : (M.filter (· ∈ Ico lo hi)).card ≤ c + 1
    · obtain ⟨c', h2, h3⟩ := ih hi hlt h1; exact ⟨c', by omega, h3⟩
    -- split at the largest mark
    have hne : (M.filter (· ∈ Ico lo hi)).Nonempty := card_pos.1 (by omega)
    obtain ⟨x, hx⟩ : ∃ x, x = (M.filter (· ∈ Ico lo hi)).max' hne := ⟨_, rfl⟩
    have hxm := max'_mem _ hne
    rw [← hx] at hxm
    obtain ⟨hxM, hxI⟩ := mem_filter.1 hxm
    have hxI := mem_Ico.1 hxI
    have hmax : ∀ y ∈ M, y ∈ Ico lo hi → y ≤ x := fun y hy hyI => by rw [hx]; exact le_max' _ _ (mem_filter.2 ⟨hy, hyI⟩)
    have hlox : lo < x := by
      by_contra h2
      have : (M.filter (· ∈ Ico lo hi)).card ≤ 1 := card_le_one.2 fun y hy z hz => by
        have h3 := hmax y (mem_filter.1 hy).1 (mem_filter.1 hy).2; have h4 := hmax z (mem_filter.1 hz).1 (mem_filter.1 hz).2
        have h5 := mem_Ico.1 (mem_filter.1 hy).2; have h6 := mem_Ico.1 (mem_filter.1 hz).2; omega
      omega
    have hcard : (M.filter (· ∈ Ico lo x)).card ≤ c + 1 := by
      have h2 : M.filter (· ∈ Ico lo x) ⊆ (M.filter (· ∈ Ico lo hi)).erase x := fun y hy => by
        obtain ⟨h3, h4⟩ := mem_filter.1 hy
        have h4 := mem_Ico.1 h4
        exact mem_erase.2 ⟨by omega, mem_filter.2 ⟨h3, mem_Ico.2 ⟨h4.1, by omega⟩⟩⟩
      have := card_le_card h2
      rw [card_erase_of_mem hxm] at this; omega
    obtain ⟨c', h2, B⟩ := ih x hlox hcard
    have F : Pieces ray (↑M) 0 (Ico x hi) (hi-1) := .one (m := hi-x) (v := fun k => x + k) (by omega) (fun a _ b _ h => by simp only at h; omega)
      (by ext y; simp only [mem_Ico, mem_image, mem_range]; exact ⟨fun h => ⟨y-x, by omega, by omega⟩, fun ⟨k, hk, h⟩ => by omega⟩) inner_ray (mem_Ico.2 ⟨by omega, by omega⟩)
      fun y hy z hz hym hzm => by
        have hy' := mem_Ico.1 hy; have hz' := mem_Ico.1 hz
        have h3 := hmax y (mem_coe.1 hym) (mem_Ico.2 ⟨by omega, by omega⟩); have h4 := hmax z (mem_coe.1 hzm) (mem_Ico.2 ⟨by omega, by omega⟩); omega
    have hd : Disjoint (Ico x hi) (Ico lo x) := disjoint_left.2 fun y hy hy' => by rw [mem_Ico] at hy hy'; omega
    have hU : (Ico x hi).disjUnion (Ico lo x) hd = Ico lo hi := by ext y; rw [mem_disjUnion, mem_Ico, mem_Ico, mem_Ico]; omega
    have hcut : (inner ray ((Ico x hi).disjUnion (Ico lo x) hd)).val = s(x, x-1) ::ₘ ((inner ray (Ico x hi)).val + (inner ray (Ico lo x)).val) := by
      have hnot : s(x, x-1) ∉ inner ray (Ico x hi) ∪ inner ray (Ico lo x) := fun h => by
        rcases mem_union.1 h with h | h
        · have := (mem_inner.1 h).2.1; rw [mem_Ico] at this; omega
        · have := (mem_inner.1 h).1; rw [mem_Ico] at this; omega
      have hdis : Disjoint (inner ray (Ico x hi)) (inner ray (Ico lo x)) := disjoint_left.2 fun e h1 h2 => by
        induction e using Sym2.inductionOn with
        | _ y z => have h3 := (mem_inner.1 h1).1; have h4 := (mem_inner.1 h2).1; rw [mem_Ico] at h3 h4; omega
      have h3 : inner ray ((Ico x hi).disjUnion (Ico lo x) hd) = cons s(x, x-1) (disjUnion _ _ hdis) (by rwa [disjUnion_eq_union]) := by
        rw [hU]
        ext e
        induction e using Sym2.inductionOn with
        | _ y z =>
          rw [mem_cons, mem_disjUnion, mem_inner, mem_inner, mem_inner, Sym2.eq_iff]
          simp only [mem_Ico]
          constructor
          · rintro ⟨h1, h2, h3 | h3⟩
            · by_cases h4 : z = x
              · exact .inl (.inr ⟨by omega, h4⟩)
              · by_cases h5 : y < x
                · exact .inr (.inr ⟨by omega, by omega, .inl h3⟩)
                · exact .inr (.inl ⟨by omega, by omega, .inl h3⟩)
            · by_cases h4 : y = x
              · exact .inl (.inl ⟨h4, by omega⟩)
              · by_cases h5 : y < x
                · exact .inr (.inr ⟨by omega, by omega, .inr h3⟩)
                · exact .inr (.inl ⟨by omega, by omega, .inr h3⟩)
          · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩))
            · exact ⟨by omega, by omega, .inr (by omega)⟩
            · exact ⟨by omega, by omega, .inl (by omega)⟩
            · exact ⟨by omega, by omega, h3⟩
            · exact ⟨by omega, by omega, h3⟩
      rw [h3]; rfl
    have := Pieces.join F B (u := x) (mem_Ico.2 ⟨le_rfl, hxI.2⟩) hd hcut
    rw [hU] at this
    exact ⟨_, by omega, this⟩

end LargeTrees.LongChains
