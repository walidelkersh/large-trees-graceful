import LargeTrees.Completion.Cover
import LargeTrees.LongChains.Finish.CoreEnd
import LargeTrees.LongChains.Finish.FullLabelling
import LargeTrees.LongChains.Greedy.FromLists
import LargeTrees.LongChains.Lengths.FreeParity

/-!
# Classes 3/4: the end of the labelling with a leaf gadget for the parity

**`end_fin`**: greedy items, then a gadget whose centre is a leaf (its label has the parity that is needed), then greedy items of even degree, then all holes by D.3.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion
open scoped Classical

variable {V 𝓛 I : Type} [Fintype V] [Fintype 𝓛] [Fintype I] {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V}

/-- The labels and lengths of the pools that are used in `S` lie in `XL`, `XD`. -/
structure Used (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q : V → ℕ) (PL DL XL XD : Finset ℕ) : Prop where
  lab : ∀ v ∈ S, q v ∈ PL → q v ∈ XL
  len : ∀ l, Ins a b S l → llen a b q l ∈ DL → llen a b q l ∈ XD

variable {kd : ℕ → V ⊕ (V × V × V)} {N₀ R N : ℕ} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛}

omit [Fintype V] in
/-- **Greedy items**, with the used labels and lengths. -/
theorem greedy_used {q₀ : V → ℕ} (hH : 6 ≤ H) (hp : Part H a b S q₀) (h : Items H a b S kd N₀ R N) {PL DL XL XD : Finset ℕ} (hPL : ∀ x ∈ PL, x < H) (hDL : ∀ d ∈ DL, 0 < d ∧ d < H) (us : Used a b S q₀ PL DL XL XD) {c₁ : ℝ}
    (L1 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => x ∈ PL ∧ (∀ c ∈ C, (c - x).natAbs ∈ DL) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (L3 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ PL ∧ H - x ∈ PL ∧ H - 1 - x ∈ PL) ∧ (∀ c ∈ C, (c - x).natAbs ∈ DL) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (big : (((2*R+3)*((2*R+3)*N₀) + (3*XL.card + 2*R*XD.card) : ℕ) : ℝ) < c₁*H) :
    ∃ q XL' XD', Part H a b (upto S (fun i => itS (kd i)) N₀) q ∧ (∀ v ∈ S, q v = q₀ v) ∧ Used a b (upto S (fun i => itS (kd i)) N₀) q PL DL XL' XD' ∧ XL'.card ≤ 3*N₀ + XL.card ∧ XD'.card ≤ R*N₀ + XD.card ∧
      ∀ i < N₀, ∀ c s s', kd i = .inr (c, s, s') → q s + q c = H ∧ q s' + q c + 1 = H := by
  obtain ⟨q₂, p2, k1, k2, k3, k4⟩ := greedy_fin hH hp h hPL hDL us.lab us.len L1 L3 big
  obtain ⟨it, hit⟩ : ∃ it : ℕ → Finset V, it = fun i => itS (kd i) := ⟨_, rfl⟩
  have c3 : ∀ i, (it i).card ≤ 3 := fun i => by
    rw [hit]; show (itS (kd i)).card ≤ 3
    rcases kd i with v | ⟨c, s, s'⟩
    · show ({v} : Finset V).card ≤ 3; rw [card_singleton]; omega
    · exact card_le_three
  have fr : ∀ i < N₀, (fresh a b S it i).card ≤ R := by rw [hit]; exact h.card
  rw [← hit] at p2 k1 k2 k3 ⊢
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = upto S it N₀ := ⟨_, rfl⟩
  have fol : ∀ l, Ins a b S₂ l → ¬ Ins a b S l → l ∈ (range N₀).biUnion (fresh a b S it) := fun l h1 h2 => by
    obtain ⟨i, hi, h3⟩ := fresh_of_Ins a b S it (hS₂ ▸ h1) h2
    exact mem_biUnion.2 ⟨i, mem_range.2 hi, h3⟩
  rw [← hS₂] at p2 k1 k2 k3 ⊢
  have c2 : (S₂ \ S).card ≤ 3*N₀ := by
    refine (card_le_card (t := (range N₀).biUnion it) fun v hv => ?_).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 3 fun i _ => c3 i).trans (by rw [card_range, smul_eq_mul, mul_comm])))
    have := mem_sdiff.1 hv
    rw [hS₂] at this; exact (mem_union.1 this.1).resolve_left this.2
  have cF : ((range N₀).biUnion (fresh a b S it)).card ≤ R*N₀ := card_biUnion_le.trans ((sum_le_card_nsmul _ _ R fun i hi => fr i (mem_range.1 hi)).trans (by rw [card_range, smul_eq_mul, mul_comm]))
  have k1' : ∀ v ∈ S, q₂ v = q₀ v := fun v hv => k1 v fun h => (mem_sdiff.1 h).2 hv
  refine ⟨q₂, XL ∪ (S₂ \ S).image q₂, XD ∪ ((range N₀).biUnion (fresh a b S it)).image (llen a b q₂), p2, k1', ⟨fun v hv hx => ?_, fun l hl hx => ?_⟩, ?_, ?_, k4⟩
  · by_cases h : v ∈ S
    · rw [k1' v h] at hx ⊢; exact mem_union_left _ (us.lab v h hx)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hv, h⟩))
  · by_cases h : Ins a b S l
    · rw [llen_congr k1' h] at hx ⊢; exact mem_union_left _ (us.len l h hx)
    · exact mem_union_right _ (mem_image_of_mem _ (fol l hl h))
  · have := card_union_le XL ((S₂ \ S).image q₂); have := card_image_le (s := S₂ \ S) (f := q₂); omega
  · have := card_union_le XD (((range N₀).biUnion (fresh a b S it)).image (llen a b q₂)); have := card_image_le (s := (range N₀).biUnion (fresh a b S it)) (f := llen a b q₂); omega

omit [Fintype V] [Fintype 𝓛] in
/-- **A leaf gadget** with a centre of prescribed parity. -/
theorem gad_used {q : V → ℕ} (hH : 6 ≤ H) (hp : Part H a b S q) {PL DL XL XD : Finset ℕ} (hDL : ∀ d ∈ DL, 0 < d ∧ d < H) (us : Used a b S q PL DL XL XD) {c s s' p : V} {l₀ : 𝓛}
    (hc : c ∉ S) (hs : s ∉ S) (hs' : s' ∉ S) (h1 : c ≠ s) (h2 : c ≠ s') (h3 : s ≠ s') (hpS : p ∈ S) (hl₀ : (a l₀ = .inr p ∧ b l₀ = c) ∨ (a l₀ = .inr c ∧ b l₀ = p))
    (hwl : ∀ l, Ins a b (S ∪ {c, s, s'}) l → Ins a b S l ∨ l = l₀) {ε : ℕ} {c₁ : ℝ}
    (L : c₁*H ≤ ((range H).filter fun x : ℕ => x % 2 = ε ∧ (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ PL ∧ H - x ∈ PL ∧ H - 1 - x ∈ PL) ∧ ((q p : ℤ) - x).natAbs ∈ DL).card)
    (big : ((3*XL.card + 2*XD.card : ℕ) : ℝ) < c₁*H) :
    ∃ q' XL' XD', Part H a b (S ∪ {c, s, s'}) q' ∧ (∀ v ∈ S, q' v = q v) ∧ Used a b (S ∪ {c, s, s'}) q' PL DL XL' XD' ∧ XL'.card ≤ 3 + XL.card ∧ XD'.card ≤ 1 + XD.card ∧ q' c % 2 = ε ∧ q' s + q' c = H ∧ q' s' + q' c + 1 = H := by
  obtain ⟨x, hx, xe, x1, ⟨x2, x3, x4⟩, x5, y1, y2, y3, y4⟩ : ∃ x < H, x % 2 = ε ∧ (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ PL ∧ H - x ∈ PL ∧ H - 1 - x ∈ PL) ∧ ((q p : ℤ) - x).natAbs ∈ DL ∧ x ∉ XL ∧ H - x ∉ XL ∧ H - 1 - x ∉ XL ∧ ((q p : ℤ) - x).natAbs ∉ XD := by
    have e1 : ((XL ∪ (XL.image fun y => H - y) ∪ XL.image fun y => H - 1 - y) ∪ XD.biUnion fun d => (range H).filter fun x : ℕ => ∃ c ∈ ({(q p : ℤ)} : Finset ℤ), (c - x).natAbs = d).card ≤ 3*XL.card + 2*XD.card := by
      have g1 := card_union_le (XL ∪ (XL.image fun y => H - y) ∪ XL.image fun y => H - 1 - y) (XD.biUnion fun d => (range H).filter fun x : ℕ => ∃ c ∈ ({(q p : ℤ)} : Finset ℤ), (c - x).natAbs = d)
      have g2 := card_union_le (XL ∪ XL.image fun y => H - y) (XL.image fun y => H - 1 - y)
      have g3 := card_union_le XL (XL.image fun y => H - y)
      have g4 := card_image_le (s := XL) (f := fun y => H - y); have g5 := card_image_le (s := XL) (f := fun y => H - 1 - y)
      have g6 : (XD.biUnion fun d => (range H).filter fun x : ℕ => ∃ c ∈ ({(q p : ℤ)} : Finset ℤ), (c - x).natAbs = d).card ≤ XD.card*2 :=
        card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun d _ => (dist_card _ _ d).trans (by rw [card_singleton]))
      omega
    have e2 := big.trans_le L
    rw [Nat.cast_lt] at e2
    obtain ⟨x, hx, hx'⟩ := exists_mem_not_mem_of_card_lt_card (e1.trans_lt e2)
    obtain ⟨g1, g2, g3, g4, g5⟩ := mem_filter.1 hx
    have g6 := mem_range.1 g1
    refine ⟨x, g6, g2, g3, g4, g5, fun h => hx' (mem_union_left _ (mem_union_left _ (mem_union_left _ h))), fun h => hx' (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨_, h, by omega⟩)))),
      fun h => hx' (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨_, h, by omega⟩))), fun h => hx' (mem_union_right _ (mem_biUnion.2 ⟨_, h, mem_filter.2 ⟨g1, _, mem_singleton_self _, rfl⟩⟩))⟩
  obtain ⟨q', hq'⟩ : ∃ q' : V → ℕ, q' = fun v => if v = c then x else if v = s then H - x else if v = s' then H - 1 - x else q v := ⟨_, rfl⟩
  have ec : q' c = x := by rw [hq']; exact if_pos rfl
  have es : q' s = H - x := by rw [hq']; exact (if_neg h1.symm).trans (if_pos rfl)
  have es' : q' s' = H - 1 - x := by rw [hq']; exact (if_neg h2.symm).trans ((if_neg h3.symm).trans (if_pos rfl))
  have eo : ∀ v ∈ S, q' v = q v := fun v hv => by
    rw [hq']; exact (if_neg fun e : v = c => hc (e ▸ hv)).trans ((if_neg fun e : v = s => hs (e ▸ hv)).trans (if_neg fun e : v = s' => hs' (e ▸ hv)))
  have new {v} (hv : v ∈ S ∪ {c, s, s'}) (hv' : v ∉ S) : v = c ∨ v = s ∨ v = s' := by
    have := (mem_union.1 hv).resolve_left hv'; simpa only [mem_insert, mem_singleton] using this
  have lab {v} (hv : v ∈ S ∪ {c, s, s'}) (hv' : v ∉ S) : q' v ∈ PL ∧ q' v ∉ XL := by
    rcases new hv hv' with rfl | rfl | rfl
    · rw [ec]; exact ⟨x2, y1⟩
    · rw [es]; exact ⟨x3, y2⟩
    · rw [es']; exact ⟨x4, y3⟩
  have e3 : llen a b q' l₀ = ((q p : ℤ) - x).natAbs := by
    unfold llen
    rcases hl₀ with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · rw [g1, g2, ec]; show ((q' p : ℤ) - x).natAbs = _; rw [eo p hpS]
    · rw [g1, g2, eo p hpS]; show ((q' c : ℤ) - q p).natAbs = _; rw [ec]; omega
  have lt : ∀ v, q' v < H := fun v => by
    rw [hq']; show (if _ then _ else _) < H
    split_ifs
    · exact hx
    · omega
    · exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (by omega) one_pos)
    · exact hp.lt v
  refine ⟨q', XL ∪ {x, H - x, H - 1 - x}, insert ((q p : ℤ) - x).natAbs XD, hp.ext eo lt (fun v hv hv' w hw e => ?_) (fun v hv hv' w hw hw' e => ?_) (fun l hl hl' => ?_) (fun l hl hl' k hk => ?_) (fun l hl hl' k hk hk' _ => ?_), eo, ⟨fun v hv hx' => ?_, fun l hl hx' => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := lab hv hv'; rw [← e] at this; exact this.2 (us.lab w hw this.1)
  · rcases new hv hv' with rfl | rfl | rfl <;> rcases new hw hw' with rfl | rfl | rfl <;> first | rfl | (rw [ec, es] at e; omega) | (rw [ec, es'] at e; omega) | (rw [es, es'] at e; omega)
  · rw [(hwl l hl).resolve_left hl', e3]; exact hDL _ x5
  · rw [(hwl l hl).resolve_left hl', e3]; exact fun e => y4 (e ▸ us.len k hk (e ▸ x5))
  · exact ((hwl l hl).resolve_left hl').trans ((hwl k hk).resolve_left hk').symm
  · by_cases h : v ∈ S
    · rw [eo v h] at hx' ⊢; exact mem_union_left _ (us.lab v h hx')
    · refine mem_union_right _ ?_
      rcases new hv h with rfl | rfl | rfl
      · rw [ec]; simp
      · rw [es]; simp
      · rw [es']; simp
  · rcases hwl l hl with h | rfl
    · rw [llen_congr eo h] at hx' ⊢; exact mem_insert_of_mem (us.len l h hx')
    · rw [e3]; exact mem_insert_self _ _
  · have := card_union_le XL {x, H - x, H - 1 - x}; have := card_le_three (a := x) (b := H - x) (c := H - 1 - x); omega
  · have := card_insert_le ((q p : ℤ) - x).natAbs XD; omega
  · rw [ec]; exact xe
  · rw [es, ec]; omega
  · rw [es', ec]; omega

/-- **All holes.** -/
theorem holes_fin {q : V → ℕ} (g : Completion.Draw H → Hue) {cut : ℕ} {XL XD : Finset ℕ} {ρ e : ℝ} (hV : Fintype.card V = H) (hL : Fintype.card 𝓛 + 1 = H) (hp : Part H a b S q) (us : Used a b S q (Pl g) (Dl cut g) XL XD)
    (ho : Holes a b S u ed) (hE : ∀ i, ∀ x : Fin H, q (u i 0) = x.val ∨ q (u i 7) = x.val → x ∈ initE g)
    (good : CompletionGood ρ g) (long : ∀ d, cut < d → d < H → ∃ l, Ins a b S l ∧ llen a b q l = d) (hcut : 5*cut ≤ 4*H)
    (n1 : ((initE g).card : ℝ) ≤ 2*Fintype.card I + e) (n2 : (6*Fintype.card I : ℝ) ≤ (initP g).card + e) (n3 : (7*Fintype.card I : ℝ) ≤ (initD g).card + e)
    (n4 : (XL.card : ℝ) ≤ e) (n5 : ((XD.card + (4*H/5 - cut) : ℕ) : ℝ) ≤ e) (he : 3*e ≤ ρ*H) (par : (∑ d ∈ freeD H a b S q, d.val) % 2 = (∑ x ∈ endL H u q, x.val) % 2) :
    ∃ q', (∀ v ∈ S, q' v = q v) ∧ Full H a b q' := by
  have ends : (endL H u q).card = 2*Fintype.card I := by
    have hlt (z : I × Bool) : q (cond z.2 (u z.1 0) (u z.1 7)) < H := hp.lt _
    have h1 : endL H u q = univ.image fun z : I × Bool => (⟨q (cond z.2 (u z.1 0) (u z.1 7)), hlt z⟩ : Fin H) := by
      ext y
      unfold endL
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨-, i, h | h⟩
        · exact ⟨(i, true), mem_univ _, Fin.ext h⟩
        · exact ⟨(i, false), mem_univ _, Fin.ext h⟩
      · rintro ⟨⟨i, σ⟩, -, rfl⟩
        refine ⟨mem_univ _, i, ?_⟩
        cases σ
        · exact .inr rfl
        · exact .inl rfl
    rw [h1, card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
    intro z z' h
    refine ho.einj (hp.inj ?_ ?_ (congrArg Fin.val h))
    · obtain ⟨i, σ⟩ := z; cases σ
      · exact ho.last i
      · exact ho.first i
    · obtain ⟨i, σ⟩ := z'; cases σ
      · exact ho.last i
      · exact ho.first i
  have cP : (freeL H S q).card = 6*Fintype.card I := by
    rw [freeL_card _ hV (fun v _ => hp.lt v) hp.inj, ← card_univ (α := I), mul_comm, ← Fintype.card_fin 6, ← card_univ (α := Fin 6), ← card_product]
    refine (card_nbij (fun z : I × Fin 6 => u z.1 z.2.succ.castSucc) (fun z _ => mem_filter.2 ⟨mem_univ _, ho.inner.mapsTo (Set.mem_univ z)⟩) (fun z _ z' _ h => ho.inner.injOn (Set.mem_univ z) (Set.mem_univ z') h) fun v hv => ?_).symm
    obtain ⟨z, _, rfl⟩ := ho.inner.surjOn (mem_filter.1 (mem_coe.1 hv)).2
    exact ⟨z, mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_univ _⟩), rfl⟩
  have cD : (freeD H a b S q).card = 7*Fintype.card I := by
    rw [freeD_card hL hp.len hp.linj, ← card_univ (α := I), mul_comm, ← Fintype.card_fin 7, ← card_univ (α := Fin 7), ← card_product]
    refine (card_nbij (fun z : I × Fin 7 => ed z.1 z.2) (fun z _ => mem_filter.2 ⟨mem_univ _, ho.links.mapsTo (Set.mem_univ z)⟩) (fun z _ z' _ h => ho.links.injOn (Set.mem_univ z) (Set.mem_univ z') h) fun v hv => ?_).symm
    obtain ⟨z, _, rfl⟩ := ho.links.surjOn (mem_filter.1 (mem_coe.1 hv)).2
    exact ⟨z, mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_univ _⟩), rfl⟩
  have eP : (initP g \ freeL H S q).card ≤ XL.card := by
    rw [← card_map Fin.valEmbedding]
    refine card_le_card fun y hy => ?_
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hy'
    have h1 : y.1 ∈ Pl g := mem_filter.2 ⟨mem_range.2 y.2, y.2, (mem_filter.1 h1).2⟩
    rw [mem_freeL] at h2; push_neg at h2
    obtain ⟨v, hv, h2⟩ := h2
    show y.1 ∈ XL
    rw [← h2] at h1 ⊢; exact us.lab v hv h1
  have eD : (initD g \ freeD H a b S q).card ≤ XD.card + (4*H/5 - cut) := by
    rw [← card_map Fin.valEmbedding]
    refine (card_le_card (t := XD ∪ Icc (cut+1) (4*H/5)) fun y hy => ?_).trans ((card_union_le _ _).trans (by rw [Nat.card_Icc]; omega))
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    show y.1 ∈ _
    by_cases hyc : cut < y.1
    · have h5 := (mem_filter.1 (mem_filter.1 (mem_sdiff.1 hy').1).1).2.2
      exact mem_union_right _ (mem_Icc.2 ⟨hyc, by omega⟩)
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hy'
    obtain ⟨h1, h1'⟩ := mem_filter.1 h1
    have h0 := (mem_filter.1 h1).2
    have h1 : y.1 ∈ Dl cut g := mem_filter.2 ⟨mem_range.2 y.2, ⟨h0.1, h0.2, not_lt.1 hyc⟩, y.2, h1'⟩
    rw [mem_freeD] at h2; push_neg at h2
    obtain ⟨l, hl, h2⟩ := h2 h0.1
    refine mem_union_left _ ?_
    rw [← h2] at h1 ⊢; exact us.len l hl h1
  have perm : Permitted g ρ (endL H u q) (freeL H S q) (freeD H a b S q) := by
    refine permitted_of (e := e) (fun y hy => ?_) ?_ ((Nat.cast_le.2 eP).trans n4) ?_ (fun d hd => ?_) ((Nat.cast_le.2 eD).trans n5) ?_ (disjoint_left.2 fun y hy hy' => ?_) he
    · obtain ⟨-, i, h⟩ := mem_filter.1 hy
      exact hE i y h
    · rw [ends]; push_cast; exact n1
    · rw [cP]; push_cast; exact n2
    · obtain ⟨h1, h2⟩ := mem_freeD.1 hd
      refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
      by_contra h3
      obtain ⟨l, h4, h5⟩ := long d.1 (by omega) d.2
      exact h2 l h4 h5
    · rw [cD]; push_cast; exact n3
    · obtain ⟨-, i, h⟩ := mem_filter.1 hy
      rw [mem_freeL] at hy'
      rcases h with h | h
      · exact hy' _ (ho.first i) h
      · exact hy' _ (ho.last i) h
  exact ho.fill hV hL (fun v _ => hp.lt v) hp.inj hp.len hp.linj (fun E P D A he ha hb => (good E P D A he ha hb).covers7 ha he.apart) perm par

/-- **The end of the labelling.** Greedy items `kd`, a leaf gadget `c, s, s'`, greedy items `kd'` of even degree, holes. -/
theorem end_fin {q₁ : V → ℕ} {kd' : ℕ → V ⊕ (V × V × V)} {N₁ : ℕ} {S₁ S₂ S₃ : Finset V} (g : Completion.Draw H → Hue) {cut : ℕ} {XL XD : Finset ℕ} {c₁ ρ e : ℝ} (hH : 6 ≤ H) (hV : Fintype.card V = H) (hL : Fintype.card 𝓛 + 1 = H) (hp : Part H a b S q₁)
    (us : Used a b S q₁ (Pl g) (Dl cut g) XL XD)
    (L1 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => x ∈ Pl g ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut g) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (L3 : ∀ C : Finset ℤ, C.card ≤ R → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl g ∧ H - x ∈ Pl g ∧ H - 1 - x ∈ Pl g) ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut g) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (Lp : ∀ c < H, ∀ ε < 2, c₁*H ≤ ((range H).filter fun x : ℕ => x % 2 = ε ∧ (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl g ∧ H - x ∈ Pl g ∧ H - 1 - x ∈ Pl g) ∧ ((c:ℤ) - x).natAbs ∈ Dl cut g).card)
    (its : Items H a b S kd N₀ R N) (e₁ : S₁ = upto S (fun i => itS (kd i)) N₀)
    {c s s' p : V} {l₀ : 𝓛} (hc : c ∉ S₁) (hs : s ∉ S₁) (hs' : s' ∉ S₁) (h1 : c ≠ s) (h2 : c ≠ s') (h3 : s ≠ s') (hpS : p ∈ S₁) (hl₀ : (a l₀ = .inr p ∧ b l₀ = c) ∨ (a l₀ = .inr c ∧ b l₀ = p))
    (e₂ : S₂ = S₁ ∪ {c, s, s'}) (hwl : ∀ l, Ins a b S₂ l → Ins a b S₁ l ∨ l = l₀) (its' : Items H a b S₂ kd' N₁ R N) (e₃ : S₃ = upto S₂ (fun i => itS (kd' i)) N₁)
    (dc : dgS a b S₃ c % 2 = 1) (dv : ∀ v ∈ S₃, v ∉ S₁ → v ≠ c → dgS a b S₃ v % 2 = 0)
    (big : (((2*R+3)*((2*R+3)*(N₀+N₁)) + (3*(3*(N₀+1) + XL.card) + 2*(R+1)*((R+1)*(N₀+1) + XD.card)) : ℕ) : ℝ) < c₁*H)
    (ho : Holes a b S₃ u ed) (hE0 : ∀ i, u i 0 ∈ S ∧ u i 7 ∈ S) (hE : ∀ i, ∀ x : Fin H, q₁ (u i 0) = x.val ∨ q₁ (u i 7) = x.val → x ∈ initE g)
    (good : CompletionGood ρ g) (long : ∀ d, cut < d → d < H → ∃ l, Ins a b S l ∧ llen a b q₁ l = d) (hcut : 5*cut ≤ 4*H)
    (n1 : ((initE g).card : ℝ) ≤ 2*Fintype.card I + e) (n2 : (6*Fintype.card I : ℝ) ≤ (initP g).card + e) (n3 : (7*Fintype.card I : ℝ) ≤ (initD g).card + e)
    (n4 : ((3*(N₀+N₁+1) + XL.card : ℕ) : ℝ) ≤ e) (n5 : ((R*(N₀+N₁) + 1 + XD.card + (4*H/5 - cut) : ℕ) : ℝ) ≤ e) (he : 3*e ≤ ρ*H) :
    ∃ q, Full H a b q ∧ (∀ v ∈ S, q v = q₁ v) ∧ (∀ i < N₀, ∀ c s s', kd i = .inr (c, s, s') → q s + q c = H ∧ q s' + q c + 1 = H) ∧ (q s + q c = H ∧ q s' + q c + 1 = H) ∧
      ∀ i < N₁, ∀ c s s', kd' i = .inr (c, s, s') → q s + q c = H ∧ q s' + q c + 1 = H := by
  have hPL : ∀ x ∈ Pl g, x < H := fun x hx => mem_range.1 (mem_filter.1 hx).1
  have hDL : ∀ d ∈ Dl cut g, 0 < d ∧ d < H := fun d hd => ⟨(mem_filter.1 hd).2.1.1, mem_range.1 (mem_filter.1 hd).1⟩
  have t0 : R*N₀ + 1 ≤ (R+1)*(N₀+1) := by have : (R+1)*(N₀+1) = R*N₀+R+N₀+1 := by ring
                                          omega
  have big' {M X D : ℕ} (hM : M ≤ N₀+N₁) (hX : X ≤ 3*(N₀+1) + XL.card) (hD : D ≤ (R+1)*(N₀+1) + XD.card) :
      (2*R+3)*((2*R+3)*M) + (3*X + 2*R*D) ≤ (2*R+3)*((2*R+3)*(N₀+N₁)) + (3*(3*(N₀+1) + XL.card) + 2*(R+1)*((R+1)*(N₀+1) + XD.card)) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)) (Nat.add_le_add (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul (by omega) hD))
  obtain ⟨q₂, X₁, D₁, p1, a1, u1, c1, d1, m1⟩ := greedy_used hH hp its hPL hDL us L1 L3 (lt_of_le_of_lt (Nat.cast_le.2 (big' (Nat.le_add_right _ _) (by omega) (Nat.le_add_left _ _))) big)
  rw [← e₁] at p1 u1
  have s1 : S ⊆ S₁ := by rw [e₁]; exact subset_union_left
  have s2 : S₁ ⊆ S₂ := by rw [e₂]; exact subset_union_left
  have s3 : S₂ ⊆ S₃ := by rw [e₃]; exact subset_union_left
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (∑ d ∈ range H, d + ∑ v ∈ S₁, dgS a b S₃ v * q₂ v + ∑ l ∈ univ.filter (Ins a b S₃), ctv a l + ∑ x ∈ endL H u q₁, x.val) % 2 := ⟨_, rfl⟩
  obtain ⟨q₃, X₂, D₂, p2, a2, u2, c2, d2, m2, m3, m4⟩ := gad_used hH p1 hDL u1 hc hs hs' h1 h2 h3 hpS hl₀ (by rw [← e₂]; exact hwl) (Lp (q₂ p) (p1.lt p) ε (hε ▸ Nat.mod_lt _ two_pos))
    (lt_of_le_of_lt (Nat.cast_le.2 (le_trans (Nat.add_le_add (Nat.mul_le_mul_left 3 (show X₁.card ≤ 3*(N₀+1) + XL.card by omega)) (Nat.mul_le_mul (show 2 ≤ 2*(R+1) by omega) (show D₁.card ≤ (R+1)*(N₀+1) + XD.card by omega))) (Nat.le_add_left _ _))) big)
  rw [← e₂] at p2 u2
  obtain ⟨q₄, X₃, D₃, p3, a3, u3, c3, d3, m5⟩ := greedy_used hH p2 its' hPL hDL u2 L1 L3 (lt_of_le_of_lt (Nat.cast_le.2 (big' (Nat.le_add_left _ _) (by omega) (by omega))) big)
  rw [← e₃] at p3 u3
  have a13 : ∀ v ∈ S₁, q₄ v = q₂ v := fun v hv => (a3 v (s2 hv)).trans (a2 v hv)
  have a0 : ∀ v ∈ S, q₄ v = q₁ v := fun v hv => (a13 v (s1 hv)).trans (a1 v hv)
  have cS : c ∈ S₂ := by rw [e₂]; exact mem_union_right _ (by simp)
  have sS : s ∈ S₂ := by rw [e₂]; exact mem_union_right _ (by simp)
  have sS' : s' ∈ S₂ := by rw [e₂]; exact mem_union_right _ (by simp)
  have endE : endL H u q₄ = endL H u q₁ := by
    unfold endL; exact filter_congr fun x _ => exists_congr fun i => by rw [a0 _ (hE0 i).1, a0 _ (hE0 i).2]
  have par : (∑ d ∈ freeD H a b S₃ q₄, d.val) % 2 = (∑ x ∈ endL H u q₄, x.val) % 2 := by
    have g1 := par_sum p3
    have g2 : (∑ v ∈ S₃, dgS a b S₃ v * q₄ v) % 2 = (∑ v ∈ S₁, dgS a b S₃ v * q₂ v + ε) % 2 := by
      have g3 : (∑ v ∈ S₃ \ S₁, dgS a b S₃ v * q₄ v) % 2 = ε % 2 := by
        rw [← add_sum_erase _ _ (mem_sdiff.2 ⟨s3 cS, hc⟩ : c ∈ S₃ \ S₁), Nat.add_mod, sum_nat_mod,
          sum_eq_zero fun v hv => by rw [Nat.mul_mod, dv v (mem_sdiff.1 (mem_erase.1 hv).2).1 (mem_sdiff.1 (mem_erase.1 hv).2).2 (mem_erase.1 hv).1, zero_mul]; rfl, Nat.mul_mod, dc, a3 c cS, m2]
        omega
      rw [← sum_sdiff (s2.trans s3), sum_congr rfl fun v (hv : v ∈ S₁) => by rw [a13 v hv]]
      omega
    rw [endE]; omega
  obtain ⟨q, z1, z2⟩ := holes_fin g hV hL p3 u3 ho (fun i x h => hE i x (by rw [a0 _ (hE0 i).1, a0 _ (hE0 i).2] at h; exact h)) good
    (fun d hd hd' => by obtain ⟨l, h4, h5⟩ := long d hd hd'; exact ⟨l, h4.mono (s1.trans (s2.trans s3)), by rw [llen_congr a0 h4, h5]⟩) hcut n1 n2 n3
    ((Nat.cast_le.2 (by omega)).trans n4) ((Nat.cast_le.2 (by have : R*(N₀+N₁) = R*N₀ + R*N₁ := mul_add _ _ _; omega)).trans n5) he par
  refine ⟨q, z2, fun v hv => (z1 v (s3 (s2 (s1 hv)))).trans (a0 v hv), fun i hi c s s' hk => ?_, ?_, fun i hi c s s' hk => ?_⟩
  · have h1 : ∀ v ∈ itS (kd i), q v = q₂ v := fun v hv => by
      have h2 : v ∈ S₁ := by rw [e₁]; exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_range.2 hi, hv⟩)
      exact (z1 v (s3 (s2 h2))).trans (a13 v h2)
    rw [h1 c (by rw [hk]; simp [itS]), h1 s (by rw [hk]; simp [itS]), h1 s' (by rw [hk]; simp [itS])]
    exact m1 i hi c s s' hk
  · rw [(z1 s (s3 sS)).trans (a3 s sS), (z1 c (s3 cS)).trans (a3 c cS), (z1 s' (s3 sS')).trans (a3 s' sS')]
    exact ⟨m3, m4⟩
  · have h1 : ∀ v ∈ itS (kd' i), q v = q₄ v := fun v hv => z1 v (by rw [e₃]; exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_range.2 hi, hv⟩))
    rw [h1 c (by rw [hk]; simp [itS]), h1 s (by rw [hk]; simp [itS]), h1 s' (by rw [hk]; simp [itS])]
    exact m5 i hi c s s' hk

end LargeTrees.LongChains
