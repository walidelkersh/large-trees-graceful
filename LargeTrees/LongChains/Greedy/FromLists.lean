import LargeTrees.LongChains.Pools.GreedyLists

/-!
# Classes 3/4: the greedy step from the lists

An item is one packet or a gadget (centre, sides). `Items`: the combinatorial conditions on a sequence of items. **`items_ok`**: if the lists of `one_lists` and `gad_lists` are long, every item has many good choices, also after
removing finitely many labels `XL` and lengths `XD`. **`greedy_fin`**: all items are placed with labels and lengths from the pools.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 : Type} [Fintype 𝓛] {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V}

/-- Packets of an item. -/
def itS : V ⊕ (V × V × V) → Finset V
  | .inl v => {v}
  | .inr (c, s, s') => {c, s, s'}
/-- The packet that carries the links of an item. -/
def itC : V ⊕ (V × V × V) → V
  | .inl v => v
  | .inr (c, _, _) => c
/-- Labels of an item placed by `x`. -/
def itT (H : ℕ) : V ⊕ (V × V × V) → ℕ → V → ℕ
  | .inl _, x, _ => x
  | .inr (c, s, _), x, v => if v = c then x else if v = s then H - x else H - 1 - x

/-- Conditions on the items `kd 0, …, kd (N₀-1)`: at most `R` new links each, all of them at the packet `itC`; contacts have values outside `[0, H)`, within `N`. -/
structure Items (H : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (kd : ℕ → V ⊕ (V × V × V)) (N₀ R N : ℕ) : Prop where
  dj : ∀ i < N₀, Disjoint (itS (kd i)) S
  dd : ∀ i < N₀, ∀ j < i, Disjoint (itS (kd i)) (itS (kd j))
  gd : ∀ i < N₀, ∀ c s s', kd i = .inr (c, s, s') → c ≠ s ∧ c ≠ s' ∧ s ≠ s'
  inn : ∀ i < N₀, ∀ l, b l ∈ itS (kd i) → ∀ v ∈ itS (kd i), a l ≠ .inr v
  card : ∀ i < N₀, (fresh a b S (fun i => itS (kd i)) i).card ≤ R
  at' : ∀ i < N₀, ∀ l ∈ fresh a b S (fun i => itS (kd i)) i, b l = itC (kd i) ∨ a l = .inr (itC (kd i))
  uq : ∀ l l' v, (a l = .inr v ∧ b l = b l' ∧ a l' = .inr v ∨ a l = a l' ∧ b l = b l' ∨ a l = .inr (b l') ∧ a l' = .inr (b l)) → l = l'
  con : ∀ l c, a l = .inl c → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N

theorem itC_mem (k : V ⊕ (V × V × V)) : itC k ∈ itS k := by rcases k with v | ⟨c, s, s'⟩ <;> simp [itC, itS]

theorem itT_inj {k : V ⊕ (V × V × V)} {v : V} {x x' : ℕ} (hx : x < H) (hx' : x' < H) (h : itT H k x v = itT H k x' v) : x = x' := by
  rcases k with v' | ⟨c, s, s'⟩
  · exact h
  · unfold itT at h; dsimp only at h; split_ifs at h <;> omega

theorem itT_c (k : V ⊕ (V × V × V)) (x : ℕ) : itT H k x (itC k) = x := by rcases k with v | ⟨c, s, s'⟩ <;> simp [itC, itT]

/-- Value at the other end of a link of the packet `v`. -/
def ov (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (q : V → ℕ) (v : V) (l : 𝓛) : ℤ := if b l = v then lv q (a l) else q (b l)

variable {kd : ℕ → V ⊕ (V × V × V)} {N₀ R N : ℕ}

/-- **Good choices of an item.** -/
theorem items_ok (hH : 6 ≤ H) (h : Items H a b S kd N₀ R N) {PL DL XL XD : Finset ℕ} {c₁ : ℝ}
    (L1 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => x ∈ PL ∧ (∀ c ∈ C, (c - x).natAbs ∈ DL) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (L3 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ PL ∧ H - x ∈ PL ∧ H - 1 - x ∈ PL) ∧ (∀ c ∈ C, (c - x).natAbs ∈ DL) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    {i : ℕ} (hi : i < N₀) {q : V → ℕ} (hq : Fine H S (fun i => itS (kd i)) i q) :
    c₁*H ≤ ((range H).filter fun x => Okay a b S (fun i => itS (kd i)) (fun i => itT H (kd i)) (PL \ XL) (DL \ XD) i q x).card + (3*XL.card + 2*R*XD.card : ℕ) := by
  obtain ⟨it, hit⟩ : ∃ it : ℕ → Finset V, it = fun i => itS (kd i) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = itC (kd i) := ⟨_, rfl⟩
  have vm : v ∈ it i := by rw [hv, hit]; exact itC_mem _
  have h1 := h.at' i hi; have h2 := h.card i hi; have h3 := h.inn i hi
  rw [← hit] at h1 h2 hq ⊢
  rw [← hv] at h1
  have h3 : ∀ l, b l ∈ it i → ∀ v ∈ it i, a l ≠ .inr v := by rw [hit]; exact h3
  -- the other end was known before
  have old {l} (hl : l ∈ fresh a b S it i) {w : V} (hw : w ∉ it i) (hw' : a l = .inr w ∨ b l = w) : w ∈ upto S it i := by
    have h4 : w ∈ upto S it (i+1) := by
      have := (mem_filter.1 hl).2.1
      rcases hw' with h5 | h5
      · exact this.1 w h5
      · exact h5 ▸ this.2
    rcases mem_union.1 h4 with h5 | h5
    · exact mem_union_left _ h5
    · obtain ⟨j, hj, h6⟩ := mem_biUnion.1 h5
      have : j ≠ i := fun e => hw (e ▸ h6)
      have := mem_range.1 hj
      exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 (by omega), h6⟩)
  -- lengths of the new links
  have len {l} (hl : l ∈ fresh a b S it i) (x : ℕ) : llen a b (put it (fun i => itT H (kd i)) i x q) l = (ov a b q v l - x).natAbs := by
    have pv : put it (fun i => itT H (kd i)) i x q v = x := by unfold put; rw [if_pos vm, hv]; exact itT_c _ _
    unfold llen ov
    by_cases hb : b l = v
    · rw [if_pos hb, hb, pv]
      congr 2
      rcases ha : a l with c | w
      · rfl
      · show ((put it _ i x q w : ℕ) : ℤ) = q w
        unfold put; rw [if_neg fun hw => h3 l (hb ▸ vm) w hw ha]
    · have ha := (h1 l hl).resolve_left hb
      rw [if_neg hb, ha]
      show ((put it _ i x q v : ℕ) - (put it _ i x q (b l) : ℕ) : ℤ).natAbs = _
      rw [pv]; unfold put; rw [if_neg fun hw => h3 l hw v vm ha, ← Int.natAbs_neg, neg_sub]
  -- different links have different values at the other end
  have uq {l l'} (hl : l ∈ fresh a b S it i) (hl' : l' ∈ fresh a b S it i) (e : ov a b q v l = ov a b q v l') : l = l' := by
    have notin {l} (hl : l ∈ fresh a b S it i) (hb : ¬ b l = v) : b l ∈ upto S it i := old hl (fun hw => h3 l hw v vm ((h1 l hl).resolve_left hb)) (.inr rfl)
    have inA {l w} (hl : l ∈ fresh a b S it i) (hb : b l = v) (ha : a l = .inr w) : w ∈ upto S it i := old hl (fun hw => h3 l (hb ▸ vm) w hw ha) (.inl ha)
    unfold ov at e
    by_cases hb : b l = v <;> by_cases hb' : b l' = v
    · rw [if_pos hb, if_pos hb'] at e
      refine h.uq l l' v (.inr (.inl ⟨?_, hb.trans hb'.symm⟩))
      rcases ha : a l with c | w <;> rcases ha' : a l' with c' | w' <;> rw [ha, ha'] at e
      · exact congrArg _ e
      · have h4 := (h.con l c ha).1; have h5 := hq.1 w'; have : c = q w' := e; omega
      · have h4 := (h.con l' c' ha').1; have h5 := hq.1 w; have : (q w : ℤ) = c' := e; omega
      · exact congrArg _ (hq.2 (inA hl hb ha) (inA hl' hb' ha') (Nat.cast_injective (R := ℤ) e))
    · rw [if_pos hb, if_neg hb'] at e
      have ha' := (h1 l' hl').resolve_left hb'
      rcases ha : a l with c | w <;> rw [ha] at e
      · have h4 := (h.con l c ha).1; have h5 := hq.1 (b l'); have : c = q (b l') := e; omega
      · have h4 := hq.2 (inA hl hb ha) (notin hl' hb') (Nat.cast_injective (R := ℤ) e)
        exact h.uq l l' v (.inr (.inr ⟨by rw [ha, h4], by rw [ha', hb]⟩))
    · rw [if_neg hb, if_pos hb'] at e
      have ha := (h1 l hl).resolve_left hb
      rcases ha' : a l' with c | w <;> rw [ha'] at e
      · have h4 := (h.con l' c ha').1; have h5 := hq.1 (b l); have : (q (b l) : ℤ) = c := e; omega
      · have h4 := hq.2 (notin hl hb) (inA hl' hb' ha') (Nat.cast_injective (R := ℤ) e)
        exact h.uq l l' v (.inr (.inr ⟨by rw [ha, hb'], by rw [ha', h4]⟩))
    · rw [if_neg hb, if_neg hb'] at e
      exact h.uq l l' v (.inl ⟨(h1 l hl).resolve_left hb, hq.2 (notin hl hb) (notin hl' hb') (Nat.cast_injective (R := ℤ) e), (h1 l' hl').resolve_left hb'⟩)
  -- the values
  obtain ⟨C, hC⟩ : ∃ C, C = (fresh a b S it i).image (ov a b q v) := ⟨_, rfl⟩
  have C1 : C.card ≤ R := by rw [hC]; exact card_image_le.trans h2
  have C2 : ∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N := fun c hc => by
    rw [hC] at hc
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
    unfold ov
    split_ifs
    · rcases ha : a l with c | w
      · exact (h.con l c ha).2
      · have := hq.1 w; show -(N:ℤ) ≤ (q w : ℤ) ∧ (q w : ℤ) ≤ H + N; omega
    · have := hq.1 (b l); omega
  have mC {l} (hl : l ∈ fresh a b S it i) : ov a b q v l ∈ C := by rw [hC]; exact mem_image_of_mem _ hl
  -- choices spoilt by the removed labels and lengths
  obtain ⟨X, hX⟩ : ∃ X, X = (XL ∪ XL.image (fun y => H - y) ∪ XL.image fun y => H - 1 - y) ∪ XD.biUnion fun d => (range H).filter fun x : ℕ => ∃ c ∈ C, (c - x).natAbs = d := ⟨_, rfl⟩
  have X1 : X.card ≤ 3*XL.card + 2*R*XD.card := by
    rw [hX]
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (2*R) fun d _ => (dist_card C _ d).trans (Nat.mul_le_mul_left 2 C1)).trans (by rw [smul_eq_mul, mul_comm]))))
    have e1 := card_union_le XL (XL.image fun y => H - y); have e2 := card_image_le (s := XL) (f := fun y => H - y); have e3 := card_image_le (s := XL) (f := fun y => H - 1 - y)
    omega
  have fin {F : Finset ℕ} (hF : c₁*H ≤ F.card) (hs : F ⊆ ((range H).filter fun x => Okay a b S it (fun i => itT H (kd i)) (PL \ XL) (DL \ XD) i q x) ∪ X) :
      c₁*H ≤ ((range H).filter fun x => Okay a b S it (fun i => itT H (kd i)) (PL \ XL) (DL \ XD) i q x).card + (3*XL.card + 2*R*XD.card : ℕ) := by
    refine hF.trans ?_
    have := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left X1 _))
    exact_mod_cast this
  have good {x : ℕ} (hx : x < H) (hX' : x ∉ X) (d1 : ∀ c ∈ C, (c - x).natAbs ∈ DL) (d2 : ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c')
      (p1 : ∀ w ∈ it i, itT H (kd i) x w ∈ PL \ XL) (p2 : ∀ w ∈ it i, ∀ w' ∈ it i, itT H (kd i) x w = itT H (kd i) x w' → w = w') :
      x ∈ (range H).filter fun x => Okay a b S it (fun i => itT H (kd i)) (PL \ XL) (DL \ XD) i q x := by
    refine mem_filter.2 ⟨mem_range.2 hx, p1, p2, fun l hl => ?_, fun l hl l' hl' e => ?_⟩
    · rw [len hl]
      refine mem_sdiff.2 ⟨d1 _ (mC hl), fun hd => hX' ?_⟩
      rw [hX]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, hd, mem_filter.2 ⟨mem_range.2 hx, _, mC hl, rfl⟩⟩)
    · rw [len hl, len hl'] at e
      exact uq hl hl' (d2 _ (mC hl) _ (mC hl') e)
  have nXL {x : ℕ} (hx : x < H) (hX' : x ∉ X) : x ∉ XL ∧ H - x ∉ XL ∧ H - 1 - x ∉ XL := by
    rw [hX] at hX'
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hX'
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, -⟩ := hX'
    exact ⟨g1, fun h => g2 _ h (by omega), fun h => g3 _ h (by omega)⟩
  rcases hk : kd i with w | ⟨c, s, s'⟩
  · refine fin (L1 C C1 C2) fun x hx => ?_
    obtain ⟨hx1, k1, k2, k3⟩ := mem_filter.1 hx
    have hx1 := mem_range.1 hx1
    by_cases hX' : x ∈ X
    · exact mem_union_right _ hX'
    refine mem_union_left _ (good hx1 hX' k2 k3 (fun u _ => ?_) fun u hu u' hu' _ => ?_)
    · rw [hk]; exact mem_sdiff.2 ⟨k1, (nXL hx1 hX').1⟩
    · have e : it i = {w} := by rw [hit]; show itS (kd i) = _; rw [hk]; rfl
      rw [e] at hu hu'; exact (mem_singleton.1 hu).trans (mem_singleton.1 hu').symm
  · refine fin (L3 C C1 C2) fun x hx => ?_
    obtain ⟨hx1, k0, ⟨k1, k1', k1''⟩, k2, k3⟩ := mem_filter.1 hx
    have hx1 := mem_range.1 hx1
    by_cases hX' : x ∈ X
    · exact mem_union_right _ hX'
    obtain ⟨g1, g2, g3⟩ := h.gd i hi c s s' hk
    obtain ⟨n1, n2, n3⟩ := nXL hx1 hX'
    have e : it i = {c, s, s'} := by rw [hit]; show itS (kd i) = _; rw [hk]; rfl
    have tc : itT H (kd i) x c = x := by rw [hk]; show (if c = c then x else _) = x; rw [if_pos rfl]
    have ts : itT H (kd i) x s = H - x := by rw [hk]; show (if s = c then x else if s = s then H - x else _) = _; rw [if_neg g1.symm, if_pos rfl]
    have ts' : itT H (kd i) x s' = H - 1 - x := by rw [hk]; show (if s' = c then x else if s' = s then H - x else _) = _; rw [if_neg g2.symm, if_neg g3.symm]
    refine mem_union_left _ (good hx1 hX' k2 k3 (fun u hu => ?_) fun u hu u' hu' e' => ?_)
    · rw [e] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [tc]; exact mem_sdiff.2 ⟨k1, n1⟩
      · rw [ts]; exact mem_sdiff.2 ⟨k1', n2⟩
      · rw [ts']; exact mem_sdiff.2 ⟨k1'', n3⟩
    · rw [e] at hu hu'
      simp only [mem_insert, mem_singleton] at hu hu'
      rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl <;> first | rfl | (exfalso; simp only [tc, ts, ts'] at e'; omega)

/-- **All items placed** with labels and lengths of the pools. -/
theorem greedy_fin {q₀ : V → ℕ} (hH : 6 ≤ H) (hp : Part H a b S q₀) (h : Items H a b S kd N₀ R N) {PL DL XL XD : Finset ℕ} (hPL : ∀ x ∈ PL, x < H) (hDL : ∀ d ∈ DL, 0 < d ∧ d < H)
    (u1 : ∀ v ∈ S, q₀ v ∈ PL → q₀ v ∈ XL) (u2 : ∀ l, Ins a b S l → llen a b q₀ l ∈ DL → llen a b q₀ l ∈ XD) {c₁ : ℝ}
    (L1 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => x ∈ PL ∧ (∀ c ∈ C, (c - x).natAbs ∈ DL) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (L3 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ PL ∧ H - x ∈ PL ∧ H - 1 - x ∈ PL) ∧ (∀ c ∈ C, (c - x).natAbs ∈ DL) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (big : (((2*R+3)*((2*R+3)*N₀) + (3*XL.card + 2*R*XD.card) : ℕ) : ℝ) < c₁*H) :
    ∃ q, Part H a b (upto S (fun i => itS (kd i)) N₀) q ∧ (∀ v, v ∉ upto S (fun i => itS (kd i)) N₀ \ S → q v = q₀ v) ∧ (∀ v ∈ upto S (fun i => itS (kd i)) N₀ \ S, q v ∈ PL \ XL) ∧
      (∀ l, Ins a b (upto S (fun i => itS (kd i)) N₀) l → ¬ Ins a b S l → llen a b q l ∈ DL \ XD) ∧ ∀ i < N₀, ∀ c s s', kd i = .inr (c, s, s') → q s + q c = H ∧ q s' + q c + 1 = H := by
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := hp.greedy (r := 2*R+3) (N := N₀) (fun i => itS (kd i)) (fun i => itT H (kd i)) (PL \ XL) (DL \ XD)
    (fun x hx => ⟨hPL x (mem_sdiff.1 hx).1, fun v hv e => (mem_sdiff.1 hx).2 (e ▸ u1 v hv (e ▸ (mem_sdiff.1 hx).1))⟩)
    (fun d hd => ⟨(hDL d (mem_sdiff.1 hd).1).1, (hDL d (mem_sdiff.1 hd).1).2, fun l hl e => (mem_sdiff.1 hd).2 (e ▸ u2 l hl (e ▸ (mem_sdiff.1 hd).1))⟩)
    h.dj h.dd (fun i _ v _ x hx x' hx' e => itT_inj hx hx' e) h.inn
    (fun i hi => by
      have c1 := h.card i hi
      have c2 : (itS (kd i)).card ≤ 3 := by
        rcases kd i with v | ⟨c, s, s'⟩
        · show ({v} : Finset V).card ≤ 3; rw [card_singleton]; omega
        · exact card_le_three
      show 2*(fresh a b S (fun i => itS (kd i)) i).card + (itS (kd i)).card ≤ _
      omega)
    fun i hi q hq => by
      have h6 := big.trans_le (items_ok hH h (XL := XL) (XD := XD) L1 L3 hi hq)
      rw [← Nat.cast_add, Nat.cast_lt] at h6
      omega
  refine ⟨q, h1, h2, h3, h4, fun i hi c s s' hk => ?_⟩
  obtain ⟨x, hx, h6⟩ := h5 i hi
  obtain ⟨g1, g2, g3⟩ := h.gd i hi c s s' hk
  rw [hk] at h6
  have e1 : q c = x := (h6 c (by simp [itS])).trans (if_pos rfl)
  have e2 : q s = H - x := (h6 s (by simp [itS])).trans ((if_neg g1.symm).trans (if_pos rfl))
  have e3 : q s' = H - 1 - x := (h6 s' (by simp [itS])).trans ((if_neg g2.symm).trans (if_neg g3.symm))
  omega
end LargeTrees.LongChains
