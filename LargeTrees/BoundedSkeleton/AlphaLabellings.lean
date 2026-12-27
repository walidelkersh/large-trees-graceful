import LargeTrees.BoundedSkeleton.EndpointOrders

/-!
# Alpha labellings at the level of labels (Younso, `alpha_tail_merge.tex`, "Operations")

A labelled graph is a multiset `L` of vertex labels and a multiset `E` of labelled edges. It is
*alpha* of order `n` with cut `a` when the labels are exactly `0, …, n-1`, the edge lengths are
exactly `1, …, n-1` (each once) and every edge joins a label `< a` to a label `≥ a`.
Graph shape is tracked separately (by the labelling functions of later files); here we prove that
the three operations of the paper preserve the alpha property:
complement (`z ↦ n-1-z`, cut `n-a`), inversion (reverse each side, lengths `d ↦ n-d`) and the block
join (inner tree translated by `c`, outer high ranks raised by `n₁`, ports linked by length `n₁`).
Finally an endpoint order (`BoundedSkeleton/EndpointOrders.lean`) gives an alpha path.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

/-- Length of a labelled edge. -/
def len : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => x - y + (y - x), fun _ _ => Nat.add_comm _ _⟩

@[simp] theorem len_mk (x y : ℕ) : len s(x, y) = x - y + (y - x) := rfl

/-- The lengths `1, …, n-1`, each once. -/
def lens (n : ℕ) : Multiset ℕ := (range (n - 1)).map (· + 1)

theorem mem_lens {n z : ℕ} : z ∈ lens n ↔ 1 ≤ z ∧ z < n := by
  simp only [lens, mem_map, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨z - 1, by omega, by omega⟩

theorem nodup_lens (n : ℕ) : (lens n).Nodup :=
  (nodup_range _).map fun x y h => by simpa using h

theorem eq_of_nodup {s t : Multiset ℕ} (hs : s.Nodup) (ht : t.Nodup)
    (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := (Nodup.ext hs ht).2 h

/-- An injective self-map of a duplicate-free multiset permutes it. -/
theorem map_self {s : Multiset ℕ} (hs : s.Nodup) {g : ℕ → ℕ} (hg : ∀ x ∈ s, g x ∈ s)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) : s.map g = s :=
  eq_of_le_of_card_le ((le_iff_subset (hs.map_on hinj)).2 fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hz; exact hg x hx) (card_map g s).ge

theorem map_range_self {n : ℕ} {g : ℕ → ℕ} (hg : ∀ x < n, g x < n)
    (hinj : ∀ x < n, ∀ y < n, g x = g y → x = y) : (range n).map g = range n :=
  map_self (nodup_range n) (fun x hx => mem_range.2 (hg x (mem_range.1 hx)))
    fun x hx y hy h => hinj x (mem_range.1 hx) y (mem_range.1 hy) h

/-- Alpha labelled graph of order `n` and cut `a`. -/
structure IsAlpha (L : Multiset ℕ) (E : Multiset (Sym2 ℕ)) (n a : ℕ) : Prop where
  labels : L = range n
  lengths : E.map len = lens n
  cross : ∀ e ∈ E, ∃ x y, e = s(x, y) ∧ x < a ∧ a ≤ y ∧ y < n
  cut_le : a ≤ n

/-! ### Complement -/

/-- Complement of ranks in order `n`. -/
def compl (n z : ℕ) : ℕ := n - 1 - z

theorem IsAlpha.complement {L : Multiset ℕ} {E : Multiset (Sym2 ℕ)} {n a : ℕ}
    (h : IsAlpha L E n a) :
    IsAlpha (L.map (compl n)) (E.map (Sym2.map (compl n))) n (n - a) where
  labels := by
    rw [h.labels]
    exact map_range_self (fun x hx => by simp only [compl]; omega)
      fun x hx y hy hxy => by simp only [compl] at hxy; omega
  lengths := by
    rw [map_map, ← h.lengths]
    refine map_congr rfl fun e he => ?_
    obtain ⟨x, y, rfl, h1, h2, h3⟩ := h.cross e he
    simp only [Function.comp, Sym2.map_pair_eq, len_mk, compl]; omega
  cross := by
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    obtain ⟨x, y, rfl, h1, h2, h3⟩ := h.cross e' he'
    refine ⟨compl n y, compl n x, by rw [Sym2.map_pair_eq, Sym2.eq_swap], ?_, ?_, ?_⟩ <;>
      simp only [compl] <;> omega
  cut_le := by omega

/-! ### Inversion -/

/-- Inversion: reverse the ranks within both sides. -/
def inv (n a z : ℕ) : ℕ := if z < a then a - 1 - z else n + a - 1 - z

theorem IsAlpha.invert {L : Multiset ℕ} {E : Multiset (Sym2 ℕ)} {n a : ℕ}
    (h : IsAlpha L E n a) :
    IsAlpha (L.map (inv n a)) (E.map (Sym2.map (inv n a))) n a where
  labels := by
    have := h.cut_le
    rw [h.labels]
    exact map_range_self (fun x hx => by simp only [inv]; split_ifs <;> omega)
      fun x hx y hy hxy => by simp only [inv] at hxy; split_ifs at hxy <;> omega
  lengths := by
    have hl : E.map (len ∘ Sym2.map (inv n a)) = (E.map len).map (n - ·) := by
      rw [map_map]
      refine map_congr rfl fun e he => ?_
      obtain ⟨x, y, rfl, h1, h2, h3⟩ := h.cross e he
      simp only [Function.comp, Sym2.map_pair_eq, len_mk, inv]
      split_ifs <;> omega
    rw [map_map, hl, h.lengths]
    exact map_self (nodup_lens n) (fun x hx => by rw [mem_lens] at hx ⊢; omega)
      fun x hx y hy hxy => by rw [mem_lens] at hx hy; omega
  cross := by
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    obtain ⟨x, y, rfl, h1, h2, h3⟩ := h.cross e' he'
    refine ⟨inv n a x, inv n a y, Sym2.map_pair_eq _ _ _, ?_, ?_, ?_⟩ <;>
      simp only [inv] <;> split_ifs <;> omega
  cut_le := h.cut_le

/-! ### Block join -/

/-- Outer ranks in a block join: low ranks fixed, high ranks raised by the inner order `n₁`. -/
def raise (c n₁ z : ℕ) : ℕ := if z < c then z else z + n₁

/-- **Block join.** Inner alpha tree (order `n₁`, cut `a₁`, low port of rank `x`) translated by `c`;
outer alpha tree (order `n₂`, cut `c`, high port of rank `c + x`) with high ranks raised by `n₁`;
the ports linked by an edge of length `n₁`. -/
theorem IsAlpha.blockJoin {L₁ L₂ : Multiset ℕ} {E₁ E₂ : Multiset (Sym2 ℕ)} {n₁ a₁ n₂ c x : ℕ}
    (h₁ : IsAlpha L₁ E₁ n₁ a₁) (h₂ : IsAlpha L₂ E₂ n₂ c) (hx : x < a₁) (hx₂ : c + x < n₂) :
    IsAlpha (L₁.map (· + c) + L₂.map (raise c n₁))
      (s(x + c, c + x + n₁) ::ₘ (E₁.map (Sym2.map (· + c)) + E₂.map (Sym2.map (raise c n₁))))
      (n₁ + n₂) (c + a₁) where
  labels := by
    rw [h₁.labels, h₂.labels]
    have hc := h₂.cut_le
    refine eq_of_nodup ?_ (nodup_range _) fun z => ?_
    · refine nodup_add.2 ⟨(nodup_range _).map fun u v h => by simpa using h,
        (nodup_range _).map fun u v h => by simp only [raise] at h; split_ifs at h <;> omega, ?_⟩
      refine disjoint_left.2 fun hu hv => ?_
      obtain ⟨u, hu', rfl⟩ := mem_map.1 hu
      obtain ⟨v, hv', hvu⟩ := mem_map.1 hv
      rw [mem_range] at hu' hv'
      simp only [raise] at hvu; split_ifs at hvu <;> omega
    · simp only [mem_add, mem_map, mem_range, raise]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
        · omega
        · split_ifs <;> omega
      · intro hz
        by_cases h1 : c ≤ z ∧ z < c + n₁
        · exact Or.inl ⟨z - c, by omega, by omega⟩
        · refine Or.inr (if h2 : z < c then ⟨z, by omega, by simp [h2]⟩ else
            ⟨z - n₁, by omega, by rw [if_neg (by omega)]; omega⟩)
  lengths := by
    have hc := h₂.cut_le
    have ha₁ := h₁.cut_le
    have e1 : (E₁.map (Sym2.map (· + c))).map len = lens n₁ := by
      rw [map_map, ← h₁.lengths]
      refine map_congr rfl fun e he => ?_
      obtain ⟨u, v, rfl, -, -, -⟩ := h₁.cross e he
      simp only [Function.comp, Sym2.map_pair_eq, len_mk]; omega
    have e2 : (E₂.map (Sym2.map (raise c n₁))).map len = (lens n₂).map (· + n₁) := by
      rw [map_map, ← h₂.lengths, map_map]
      refine map_congr rfl fun e he => ?_
      obtain ⟨u, v, rfl, h1, h2, -⟩ := h₂.cross e he
      simp only [Function.comp, Sym2.map_pair_eq, len_mk, raise, if_pos h1, if_neg (not_lt.2 h2)]
      omega
    rw [Multiset.map_cons, Multiset.map_add, e1, e2]
    refine eq_of_nodup ?_ (nodup_lens _) fun z => ?_
    · refine nodup_cons.2 ⟨?_, nodup_add.2 ⟨nodup_lens _,
        (nodup_lens _).map fun u v h => by simpa using h, ?_⟩⟩
      · simp only [len_mk, mem_add, mem_map, mem_lens]
        rintro (h | ⟨u, hu, hu'⟩) <;> omega
      · refine disjoint_left.2 fun hu hv => ?_
        obtain ⟨v, hv', rfl⟩ := mem_map.1 hv
        rw [mem_lens] at hu hv'; omega
    · simp only [len_mk, mem_cons, mem_add, mem_map, mem_lens]
      constructor
      · rintro (h | h | ⟨u, hu, rfl⟩) <;> omega
      · intro hz
        rcases lt_trichotomy z n₁ with h | h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨z - n₁, by omega, by omega⟩)
  cross := by
    have hc := h₂.cut_le
    have ha₁ := h₁.cut_le
    intro e he
    rcases mem_cons.1 he with rfl | he
    · exact ⟨x + c, c + x + n₁, rfl, by omega, by omega, by omega⟩
    rcases mem_add.1 he with he | he
    · obtain ⟨e', he', rfl⟩ := mem_map.1 he
      obtain ⟨u, v, rfl, h1, h2, h3⟩ := h₁.cross e' he'
      exact ⟨u + c, v + c, Sym2.map_pair_eq _ _ _, by omega, by omega, by omega⟩
    · obtain ⟨e', he', rfl⟩ := mem_map.1 he
      obtain ⟨u, v, rfl, h1, h2, h3⟩ := h₂.cross e' he'
      refine ⟨u, v + n₁, ?_, by omega, by omega, by omega⟩
      rw [Sym2.map_pair_eq, raise, raise, if_pos h1, if_neg (not_lt.2 h2)]
  cut_le := by have := h₁.cut_le; have := h₂.cut_le; omega

/-! ### Alpha paths from endpoint orders -/

/-- Vertex labels of a path `r 0, …, r (N-1)`. -/
def pathV (N : ℕ) (r : ℕ → ℕ) : Multiset ℕ := (range N).map r

/-- Edges of a path `r 0, …, r (N-1)`. -/
def pathE (N : ℕ) (r : ℕ → ℕ) : Multiset (Sym2 ℕ) := (range (N - 1)).map fun k => s(r k, r (k + 1))

/-- Ranks of an endpoint order: first class high (`b + i`), second class low (`b - 1 - j`). -/
def rank (b : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℕ := if k % 2 = 0 then b + v k else b - 1 - v k

/-- **Alpha path.** An endpoint order of widths `(b + δ, b)` gives an alpha labelling of the path on
`2b + δ` vertices with cut `b`. -/
theorem IsEO.isAlpha {b δ e : ℕ} {v : ℕ → ℕ} (h : IsEO b δ e v) (hδ : δ ≤ 1) :
    IsAlpha (pathV (2 * b + δ) (rank b v)) (pathE (2 * b + δ) (rank b v)) (2 * b + δ) b where
  labels := by
    refine map_range_self (fun k hk => ?_) fun k hk k' hk' hkk => ?_
    · have := h.bound hδ hk
      simp only [rank]; split_ifs at this ⊢ <;> omega
    · have b1 := h.bound hδ hk
      have b2 := h.bound hδ hk'
      simp only [rank] at hkk
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k'
      · have hm : ∀ t, 2 * t % 2 = 0 := fun t => by omega
        simp only [hm, if_true] at hkk
        have := h.evens.2 (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
          (show v (2 * i) = v (2 * j) by omega)
        omega
      · simp only [show 2 * i % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega] at hkk b1 b2
        simp at hkk b1 b2; omega
      · simp only [show 2 * j % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega] at hkk b1 b2
        simp at hkk b1 b2; omega
      · have hm : ∀ t, (2 * t + 1) % 2 = 1 := fun t => by omega
        simp only [hm, one_ne_zero, if_false] at hkk b1 b2
        have := h.odds.2 (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
          (show v (2 * i + 1) = v (2 * j + 1) by omega)
        omega
  lengths := by
    have key : ∀ k, k < 2 * b + δ - 1 →
        len s(rank b v k, rank b v (k + 1)) = (v k + v (k + 1)) + 1 := by
      intro k hk
      have b1 := h.bound hδ (show k < 2 * b + δ by omega)
      have b2 := h.bound hδ (show k + 1 < 2 * b + δ by omega)
      simp only [rank, len_mk]
      split_ifs at b1 b2 ⊢ <;> omega
    rw [pathE, map_map, lens]
    rw [show (range (2 * b + δ - 1)).map (len ∘ fun k => s(rank b v k, rank b v (k + 1))) =
        ((range (2 * b + δ - 1)).map fun k => v k + v (k + 1)).map (· + 1) by
      rw [map_map]
      exact map_congr rfl fun k hk => key k (mem_range.1 hk)]
    rw [map_range_self (fun k hk => h.sums.1 (Set.mem_Iio.2 hk))
      fun k hk k' hk' hkk => h.sums.2 (Set.mem_Iio.2 hk) (Set.mem_Iio.2 hk') hkk]
  cross := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := mem_map.1 he
    rw [mem_range] at hk
    have b1 := h.bound hδ (show k < 2 * b + δ by omega)
    have b2 := h.bound hδ (show k + 1 < 2 * b + δ by omega)
    by_cases hp : k % 2 = 0
    · refine ⟨rank b v (k + 1), rank b v k, Sym2.eq_swap, ?_, ?_, ?_⟩ <;>
        simp only [rank] <;> split_ifs at b1 b2 ⊢ <;> omega
    · refine ⟨rank b v k, rank b v (k + 1), rfl, ?_, ?_, ?_⟩ <;>
        simp only [rank] <;> split_ifs at b1 b2 ⊢ <;> omega
  cut_le := by omega

theorem IsEO.rank_first {b δ e : ℕ} {v : ℕ → ℕ} (h : IsEO b δ e v) : rank b v 0 = b + e := by
  simp [rank, h.start]

/-- Even paths end low at `e`; odd paths end high at `2b - e`. -/
theorem IsEO.rank_last {b δ e : ℕ} {v : ℕ → ℕ} (h : IsEO b δ e v) (hδ : δ ≤ 1) (he : e < b + δ) :
    rank b v (2 * b + δ - 1) = if δ = 0 then e else 2 * b - e := by
  have hs := h.stop
  simp only [rank]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · interval_cases δ <;> simp_all
  split_ifs <;> omega

end LargeTrees.BoundedSkeleton
