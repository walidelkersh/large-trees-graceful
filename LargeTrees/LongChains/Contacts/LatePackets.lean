import LargeTrees.LongChains.Gadgets.Routing

/-!
# Class 4: short packets whose receivers are found after the labelling

`Lt i`: the unit `i` is short and has no gadget. `Late`: in the placement both neighbours in depth of such a packet are packets of `Str` in long units.
**`Neat.dem_late`**: then the demand of a unit differs from the one of the gadgets by at most `2e`, and by `2(W+2b)` more for every packet of `Str` in it.
(`Str` is a set of packets, not of units: an allowance for every packet of a unit could never be met, since a unit has at most one link gadget per packet.)
**`PlanL.of_good`**: a plan with such packets and a good labelling give a graceful tree.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {H : ℕ} {V Γ ι : Type} [Fintype V] [Fintype Γ] [Fintype ι]

/-- Late packets: the neighbours in depth are long and in `Str`. -/
structure Late (H : ℕ) (own : V → ι) (sh Lt : ι → Prop) (Str : V → Prop) (pos : V → ℕ) : Prop where
  lo : ∀ v, Lt (own v) → 0 < pos v ∧ pos v + 1 < H
  nb : ∀ v w, Lt (own v) → (pos w + 1 = pos v ∨ pos w = pos v + 1) → ¬ sh (own w) ∧ Str w

/-- Allowance for late packets. -/
noncomputable def exL (W b : ℤ) (own : V → ι) (Str : V → Prop) (i : ι) : ℤ := 2*(W + 2*b)*((univ.filter fun v => own v = i ∧ Str v).card : ℤ)

theorem abs_pw (j : ℕ) (x : ℤ) (hx : 0 ≤ x) : |(-1)^j*x| ≤ x := by
  rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h]
  · rw [one_mul, abs_of_nonneg hx]
  · rw [neg_one_mul, abs_neg, abs_of_nonneg hx]

/-- The size of a packet with and without its late neighbours. -/
theorem base_late {W e b : ℤ} {s l : ℕ → Prop} {d : ℕ → ℤ} (hls : ∀ j, l j → s j) (hd : ∀ j, s j → 0 ≤ d j ∧ d j ≤ W) (hb : 0 ≤ b) (j : ℕ) :
    |base H W e b s d j - base H W e b (fun j => s j ∧ ¬ l j) d j| ≤ (if 0 < j ∧ l (j-1) then W + 2*b else 0) + if j + 1 < H ∧ l (j+1) then W + 2*b else 0 := by
  have h1 : |(if 0 < j ∧ s (j-1) then W - d (j-1) + (-1)^j*(2*b) else 0) - (if 0 < j ∧ (s (j-1) ∧ ¬ l (j-1)) then W - d (j-1) + (-1)^j*(2*b) else 0)| ≤ if 0 < j ∧ l (j-1) then W + 2*b else 0 := by
    by_cases h : 0 < j ∧ l (j-1)
    · have h2 := hd _ (hls _ h.2); have h3 := abs_le.1 (abs_pw j (2*b) (by linarith))
      rw [if_pos ⟨h.1, hls _ h.2⟩, if_neg fun h' => h'.2.2 h.2, if_pos h, sub_zero, abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · rw [if_neg h]
      by_cases h' : 0 < j ∧ s (j-1)
      · rw [if_pos h', if_pos ⟨h'.1, h'.2, fun h2 => h ⟨h'.1, h2⟩⟩, sub_self, abs_zero]
      · rw [if_neg h', if_neg fun h2 => h' ⟨h2.1, h2.2.1⟩, sub_self, abs_zero]
  have h2 : |(if j + 1 < H ∧ s (j+1) then W - d (j+1) - (-1)^j*(2*b) else 0) - (if j + 1 < H ∧ (s (j+1) ∧ ¬ l (j+1)) then W - d (j+1) - (-1)^j*(2*b) else 0)| ≤ if j + 1 < H ∧ l (j+1) then W + 2*b else 0 := by
    by_cases h : j + 1 < H ∧ l (j+1)
    · have h2 := hd _ (hls _ h.2); have h3 := abs_le.1 (abs_pw j (2*b) (by linarith))
      rw [if_pos ⟨h.1, hls _ h.2⟩, if_neg fun h' => h'.2.2 h.2, if_pos h, sub_zero, abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · rw [if_neg h]
      by_cases h' : j + 1 < H ∧ s (j+1)
      · rw [if_pos h', if_pos ⟨h'.1, h'.2, fun h2 => h ⟨h'.1, h2⟩⟩, sub_self, abs_zero]
      · rw [if_neg h', if_neg fun h2 => h' ⟨h2.1, h2.2.1⟩, sub_self, abs_zero]
  unfold base
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h1 h2))
  congr 1; ring_nf

variable {W e b : ℤ} {S d : ι → ℤ} {own : V → ι} {sh Lt : ι → Prop} {Str : V → Prop} {ctr : Γ → V} {sd : Γ → Bool → V} {pos : V → ℕ} {u : ℕ → ι}

omit [Fintype ι] in
/-- **Demands with late packets.** -/
theorem Neat.dem_late (hg : Gads ctr sd) (hn : Neat H ctr sd pos) (hu : Ord own pos u) (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 0 ≤ W) (hL : Late H own sh Lt Str pos) (hls : ∀ i, Lt i → sh i) (hd : ∀ i, sh i → 0 ≤ d i ∧ d i ≤ W)
    (hc : ∀ v, sh (own v) → ¬ Lt (own v) → ∃ γ, ctr γ = v) (hcl : ∀ γ, ¬ Lt (own (ctr γ))) (ht : ∀ γ, sh (own (ctr γ)) → own (sd γ true) = own (sd γ false)) (i : ι) :
    |dem H W e b u S sh d i - need W own S sh d ctr sd i| ≤ 2*e + exL W b own Str i ∧ ((range H).filter (u · = i)).card = (univ.filter (own · = i)).card := by
  obtain ⟨h1, h2⟩ := hn.dem_le (W := W) (e := e) (b := b) (S := S) (sh := fun i => sh i ∧ ¬ Lt i) (d := d) hg hu he (fun v h => hc v h.1 h.2) (fun γ h => ht γ h.1) i
  refine ⟨?_, h2⟩
  have h3 : need W own S (fun i => sh i ∧ ¬ Lt i) d ctr sd i = need W own S sh d ctr sd i := by
    unfold need extra
    congr 1
    refine sum_congr rfl fun v _ => congrArg _ (sum_congr ?_ fun _ _ => rfl)
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => and_iff_left (hcl x.1)
  rw [h3] at h1
  have h4 : |dem H W e b u S sh d i - dem H W e b u S (fun i => sh i ∧ ¬ Lt i) d i| ≤ exL W b own Str i := by
    have e1 : dem H W e b u S sh d i - dem H W e b u S (fun i => sh i ∧ ¬ Lt i) d i =
        -∑ x ∈ (range H).filter (u · = i), (base H W e b (fun j => sh (u j)) (fun j => d (u j)) x - base H W e b (fun j => sh (u j) ∧ ¬ Lt (u j)) (fun j => d (u j)) x) := by
      unfold dem; rw [sum_sub_distrib]; ring
    rw [e1, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have k1 : ∀ x ∈ (range H).filter (u · = i), |base H W e b (fun j => sh (u j)) (fun j => d (u j)) x - base H W e b (fun j => sh (u j) ∧ ¬ Lt (u j)) (fun j => d (u j)) x| ≤ if ∃ w, pos w = x ∧ Str w then 2*(W + 2*b) else 0 := fun x hx => by
      obtain ⟨hx, hi⟩ := mem_filter.1 hx
      obtain ⟨w, rfl⟩ := hn.sur x (mem_range.1 hx)
      refine (base_late (H := H) (W := W) (e := e) (b := b) (s := fun j => sh (u j)) (l := fun j => Lt (u j)) (d := fun j => d (u j)) (fun _ h => hls _ h) (fun _ h => hd _ h) hb (pos w)).trans ?_
      have k2 : 0 < pos w ∧ Lt (u (pos w - 1)) → ∃ w', pos w' = pos w ∧ Str w' := fun h => by
        obtain ⟨v, hv⟩ := hn.sur (pos w - 1) (by have := mem_range.1 hx; omega)
        rw [← hv, hu] at h; exact ⟨w, rfl, (hL.nb v w h.2 (.inr (by omega))).2⟩
      have k3 : pos w + 1 < H ∧ Lt (u (pos w + 1)) → ∃ w', pos w' = pos w ∧ Str w' := fun h => by
        obtain ⟨v, hv⟩ := hn.sur (pos w + 1) h.1
        rw [← hv, hu] at h; exact ⟨w, rfl, (hL.nb v w h.2 (.inl hv.symm)).2⟩
      by_cases hs : ∃ w', pos w' = pos w ∧ Str w'
      · rw [if_pos hs]; split_ifs <;> linarith
      · rw [if_neg hs, if_neg fun h => hs (k2 h), if_neg fun h => hs (k3 h), add_zero]
    refine (sum_le_sum k1).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (by linarith)
    refine (card_le_card (t := (univ.filter fun v => own v = i ∧ Str v).image pos) fun x hx => ?_).trans card_image_le
    obtain ⟨hx, w, rfl, hs⟩ := mem_filter.1 hx
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (hu w).symm.trans (mem_filter.1 hx).2, hs⟩)
  have h5 := abs_le.1 h1; have h6 := abs_le.1 h4
  rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-- `Plan` with late packets: every short packet is the centre of a gadget or late, and the cut condition has the allowance `exL`. -/
structure PlanL {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℕ) (W e b l : ℤ) (own : V → ι) (K : ι → List V) (C : ι → List (Fin n)) (x : ι → Bool → Fin n) (y : ι → Bool → V) (sh Lt : ι → Prop) (Str : V → Prop) (d : ι → ℤ)
    (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (X : Multiset ((ι × Bool) × (ι × Bool))) (Y : Multiset ((Fin n × ℤ) × (ι × Bool)))
    (a₀ : Fin n) (z₀ : ι × Bool) (j₀ : ℕ) (ctr : Γ → V) (sd : Γ → Bool → V) (Λ₁ Λ₂ : Finset Γ) (cap : ℕ) : Prop where
  shift : Shifts W e b
  H1 : 1 ≤ H
  mem : ∀ v, v ∈ K (own v)
  own' : ∀ i, ∀ v ∈ K i, own v = i
  nodup : ∀ i, (K i).Nodup
  short : ∀ i, sh i → (d i = 0 ∧ (K i).length = 1 ∧ ((C i).length : ℤ) = 1) ∨ (12 ≤ d i ∧ 64*d i ≤ W ∧ d i % 8 = 4 ∧ (K i).length = 2 ∧ ((C i).length : ℤ) = 2*(2*d i+1))
  group : ∀ i, ¬ sh i → 2 ≤ (K i).length ∧ (((C i).length : ℤ) - (K i).length) % 2 = 0
  total : ∑ i, ((C i).length : ℤ) = H*(2*W+1) + 2*e
  gads : Gads ctr sd
  lts : ∀ i, Lt i → sh i
  ltc : ∀ γ, ¬ Lt (own (ctr γ))
  ctrs : ∀ v, sh (own v) → ¬ Lt (own v) → ∃ γ, ctr γ = v
  sides : ∀ γ, sh (own (ctr γ)) → ∀ σ, ¬ sh (own (sd γ σ))
  twin : ∀ γ, sh (own (ctr γ)) → own (sd γ true) = own (sd γ false)
  path : ∀ i, (C i).Chain' G.Adj
  xf : ∀ i, ∃ m, C i = x i false :: m
  xl : ∀ i, ∃ m, C i = m ++ [x i true]
  yf : ∀ i, ∃ m, K i = y i false :: m
  yl : ∀ i, ∃ m, K i = m ++ [y i true]
  verts : ∑ i, (C i : Multiset (Fin n)) + A.val = univ.val
  l0 : 0 ≤ l
  l1 : l + (H*(2*W+1) + 2*e) ≤ n
  lab : A.val.map g = (Ico 0 l).val + (Ico (l + (H*(2*W+1) + 2*e)) (n:ℤ)).val
  start : ∀ y ∈ EA, y.1 ∈ A ∧ y.2 ∈ A ∧ G.Adj y.1 y.2
  startL : EA.map (fun y => |g y.1 - g y.2|) = (Ico (H*(2*W+1) + 2*e + 1) (n:ℤ)).val
  linkX : ∀ y ∈ X, G.Adj (x y.1.1 y.1.2) (x y.2.1 y.2.2)
  linkY : ∀ y ∈ Y, y.1.1 ∈ A ∧ G.Adj y.1.1 (x y.2.1 y.2.2) ∧ g y.1.1 = l + ((2*W+1)*y.1.2 + e + W/2 + b)
  tip : a₀ ∈ A ∧ G.Adj a₀ (x z₀.1 z₀.2) ∧ |g a₀ - (l + port H W e j₀ b)| = H*(2*W+1) + 2*e
  wd₁ : Wide own sh ctr sd Λ₁
  wd₂ : Wide own sh ctr sd Λ₂
  lkd : Disjoint Λ₁ Λ₂
  cut : ∀ T : Finset ι, (∀ i ∈ T, ¬ sh i) → ∑ i ∈ T, (need W own (fun i => ((C i).length : ℤ)) sh d ctr sd i + exL W b own Str i + (2*e + 8*((univ.filter (own · = i)).card : ℤ))) ≤ 2*cap*crG own ctr sd Λ₁ T ∨
    ∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T), (-need W own (fun i => ((C i).length : ℤ)) sh d ctr sd i + exL W b own Str i + (2*e + 8*((univ.filter (own · = i)).card : ℤ))) ≤ 2*cap*crG own ctr sd Λ₁ T
  cap : 100*((cap:ℤ) + 8*(4*(e+12+2*b)+8)) ≤ W

/-- **A plan with late packets and a good placement gives a graceful tree.** -/
theorem PlanL.graceful {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {l : ℤ} {K : ι → List V} {C : ι → List (Fin n)} {x : ι → Bool → Fin n} {y : ι → Bool → V}
    {A : Finset (Fin n)} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {X : Multiset ((ι × Bool) × (ι × Bool))} {Y : Multiset ((Fin n × ℤ) × (ι × Bool))}
    {a₀ : Fin n} {z₀ : ι × Bool} {j₀ : ℕ} {Λ₁ Λ₂ : Finset Γ} {cap : ℕ} (h : PlanL G H W e b l own K C x y sh Lt Str d A g EA X Y a₀ z₀ j₀ ctr sd Λ₁ Λ₂ cap)
    (hn : Neat H ctr sd pos) (hL : Late H own sh Lt Str pos) (hz : pos (y z₀.1 z₀.2) = j₀) (hq : Lens H K y X Y pos) : Graceful G := by
  obtain ⟨v₀, -⟩ := hn.sur 0 h.H1
  haveI : Nonempty V := ⟨v₀⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ι, Ord own pos u := ⟨fun j => own (Function.invFun pos j), fun v => by show own _ = _; rw [Function.leftInverse_invFun hn.inj v]⟩
  have sh' := h.shift
  have hiso : ∀ v, sh (own v) → 0 < pos v ∧ pos v + 1 < H ∧ ∀ w, pos w = pos v + 1 → ¬ sh (own w) := fun v hv => by
    by_cases hl : Lt (own v)
    · exact ⟨(hL.lo v hl).1, (hL.lo v hl).2, fun w hw => (hL.nb v w hl (.inr hw)).1⟩
    · obtain ⟨γ, rfl⟩ := h.ctrs v hv hl; obtain ⟨σ, h1, h2⟩ := hn.nx γ
      exact ⟨by omega, h2 ▸ hn.lt _, fun w hw => by rw [hn.inj (hw.trans h2.symm)]; exact h.sides γ hv _⟩
  have hU : Units H W e b (fun i => (K i).map pos) u (fun i => ((C i).length : ℤ)) sh d :=
    { hW := sh'.hW, h8 := sh'.h8, he := sh'.he, he' := sh'.he', he4 := sh'.he4, hb := sh'.hb, hb4 := sh'.hb4, hb' := sh'.hb', H1 := h.H1
      mem := fun j hj => by obtain ⟨v, rfl⟩ := hn.sur j hj; rw [hu]; exact List.mem_map_of_mem (h.mem v)
      own := fun i j hj => by obtain ⟨v, h1, rfl⟩ := List.mem_map.1 hj; exact ⟨hn.lt v, (hu v).trans (h.own' i v h1)⟩
      nodup := fun i => (h.nodup i).map hn.inj
      short := fun i hi => by simpa only [List.length_map] using h.short i hi
      group := fun i hi => by simpa only [List.length_map] using h.group i hi
      first := fun h1 => by
        obtain ⟨v, hv⟩ := hn.sur 0 h.H1
        rw [← hv, hu] at h1; have := (hiso v h1).1; omega
      last := fun h1 => by
        obtain ⟨v, hv⟩ := hn.sur (H-1) (by have := h.H1; omega)
        rw [← hv, hu] at h1; have := (hiso v h1).2.1; omega
      iso := fun j hj h1 h2 => by
        obtain ⟨v, rfl⟩ := hn.sur j (by omega)
        obtain ⟨w, hw⟩ := hn.sur _ hj
        rw [hu] at h1; rw [← hw, hu] at h2; exact (hiso v h1).2.2 w hw h2
      total := h.total }
  have W0 : 0 ≤ W := by have := sh'.hW; linarith
  have e0 : 0 ≤ e := by have := sh'.he; linarith
  have b0 := sh'.hb
  have hR : Routes H W e b u (fun i => ((C i).length : ℤ)) sh d := by
    refine Routes.of_cut (by linarith) h.cap (h.wd₁.sub hn hu) (h.wd₂.sub hn hu) (hn.disj_bds h.gads h.lkd) (h.wd₁.joins h.gads hn hu) (h.wd₂.joins h.gads hn hu) fun T hT => ?_
    have c1 : (crG own ctr sd Λ₁ T : ℤ) ≤ ((bdry H u sh).filter (Cross u T)).card := by
      exact_mod_cast (hn.crG_le h.gads hu T).trans (card_le_card (filter_subset_filter _ (h.wd₁.sub hn hu)))
    have c2 : 2*(cap:ℤ)*crG own ctr sd Λ₁ T ≤ 2*cap*((bdry H u sh).filter (Cross u T)).card := mul_le_mul_of_nonneg_left c1 (by positivity)
    have c3 (i : ι) := hn.dem_late (W := W) (b := b) (S := fun i => ((C i).length : ℤ)) (d := d) h.gads hu e0 b0 W0 hL h.lts (fun i hi => by rcases h.short i hi with h | h <;> omega) h.ctrs h.ltc h.twin i
    refine (h.cut T hT).imp (fun h1 => (sum_le_sum fun i _ => ?_).trans (h1.trans c2)) fun h1 => (sum_le_sum fun i _ => ?_).trans (h1.trans c2)
    · rw [(c3 i).2]; linarith [(abs_le.1 (c3 i).1).2]
    · rw [(c3 i).2]; linarith [(abs_le.1 (c3 i).1).1]
  refine Lift.graceful hG (x := x) (r := fun i s => pos (y i s)) (A := A) (g := g) (EA := EA) (X := X) (Y := Y) (a₀ := a₀) (z₀ := z₀) (l := l) ?_ hU hR
  exact
    { path := h.path, xf := h.xf, xl := h.xl
      rf := fun i => by obtain ⟨m, hm⟩ := h.yf i; exact ⟨m.map pos, by rw [hm]; rfl⟩
      rl := fun i => by obtain ⟨m, hm⟩ := h.yl i; exact ⟨m.map pos, by rw [hm, List.map_append]; rfl⟩
      verts := h.verts, l0 := h.l0, l1 := h.l1, lab := h.lab, start := h.start, startL := h.startL, linkX := h.linkX, linkY := h.linkY
      tip := ⟨h.tip.1, h.tip.2.1, by rw [hz]; exact h.tip.2.2⟩
      quot := by unfold Lens at hq; rw [← hq]; simp only [List.map_map]; rfl }

omit [Fintype Γ] in
/-- Placement by depths of a good labelling. -/
theorem Good.neat {ctr : Γ → V} {sd : Γ → Bool → V} {E : Multiset (V × V)} {Y : Multiset (ℤ × V)} {q : V → ℕ} (hg : Gads ctr sd) (hq : Good H ctr sd E Y q) : Neat H ctr sd fun v => ldep H (q v) := by
  have hrk (v) : rk H (ldep H (q v)) = q v := rk_dep (hq.lt v)
  have hinj : Function.Injective fun v => ldep H (q v) := fun v w e => hq.inj (by have := congrArg (rk H) e; simpa only [hrk] using this)
  refine
    { inj := hinj, lt := fun v => dep_lt (hq.lt v)
      sur := fun j hj => by
        have h1 : (univ.image fun v => ldep H (q v)) = range H := eq_of_subset_of_card_le (fun j hj => by obtain ⟨v, -, rfl⟩ := mem_image.1 hj; exact mem_range.2 (dep_lt (hq.lt v)))
          (by rw [card_range, card_image_of_injective _ hinj, card_univ, hq.card])
        obtain ⟨v, -, e⟩ := mem_image.1 (h1 ▸ mem_range.2 hj); exact ⟨v, e⟩
      nx := fun γ => by
        obtain ⟨σ, h1, h2⟩ := hq.mir γ
        have a1 := hq.lt (ctr γ); have a2 := hq.lt (sd γ σ); have a3 := hq.lt (sd γ !σ)
        have a4 : q (sd γ σ) ≠ q (ctr γ) := fun h3 => hg.cs γ γ σ (hq.inj h3).symm
        have a5 : q (sd γ !σ) ≠ q (ctr γ) := fun h3 => hg.cs γ γ _ (hq.inj h3).symm
        by_cases h3 : 2*q (ctr γ) < H
        · refine ⟨σ, ?_, ?_⟩ <;> · unfold ldep; split_ifs <;> omega
        · refine ⟨!σ, ?_, ?_⟩
          · unfold ldep; split_ifs <;> omega
          · rw [Bool.not_not]; unfold ldep; split_ifs <;> omega }

omit [Fintype V] [Fintype ι] in
/-- Late packets in terms of the labels: the packets with the labels `H - x`, `H - 1 - x` are long and strong. -/
theorem Late.of_lab {q : V → ℕ} (hlt : ∀ v, q v < H) (hls : ∀ i, Lt i → sh i) (h0 : ∀ v, Lt (own v) → 0 < q v)
    (hr : ∀ v w, Lt (own v) → (q w + q v = H ∨ q w + q v + 1 = H) → ¬ sh (own w) ∧ Str w) : Late H own sh Lt Str fun v => ldep H (q v) := by
  have hs : ∀ v, Lt (own v) → 2*q v ≠ H ∧ 2*q v + 1 ≠ H := fun v hv =>
    ⟨fun h => (hr v v hv (.inl (by omega))).1 (hls _ hv), fun h => (hr v v hv (.inr (by omega))).1 (hls _ hv)⟩
  refine ⟨fun v hv => ?_, fun v w hv h => hr v w hv ?_⟩
  · have h1 := h0 v hv; have h2 := hs v hv; have h3 := hlt v
    unfold ldep; split_ifs <;> omega
  · have h1 := h0 v hv; have h2 := hs v hv; have h3 := hlt v; have h4 := hlt w
    unfold ldep at h; split_ifs at h <;> omega

/-- **Plan with late packets and a good labelling.** -/
theorem PlanL.of_good {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {l : ℤ} {K : ι → List V} {C : ι → List (Fin n)} {x : ι → Bool → Fin n} {y : ι → Bool → V}
    {A : Finset (Fin n)} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {X : Multiset ((ι × Bool) × (ι × Bool))} {Y : Multiset ((Fin n × ℤ) × (ι × Bool))}
    {a₀ : Fin n} {z₀ : ι × Bool} {j₀ : ℕ} {Λ₁ Λ₂ : Finset Γ} {cap : ℕ} (h : PlanL G H W e b l own K C x y sh Lt Str d A g EA X Y a₀ z₀ j₀ ctr sd Λ₁ Λ₂ cap)
    {q : V → ℕ} (hq : Good H ctr sd (packE K y X) (packY y Y) q) (h0 : ∀ v, Lt (own v) → 0 < q v)
    (hr : ∀ v w, Lt (own v) → (q w + q v = H ∨ q w + q v + 1 = H) → ¬ sh (own w) ∧ Str w) (hj : j₀ < H) (hz : q (y z₀.1 z₀.2) = rk H j₀) : Graceful G := by
  have hrk (v) : rk H (ldep H (q v)) = q v := rk_dep (hq.lt v)
  refine h.graceful hG (hq.neat h.gads) (Late.of_lab hq.lt h.lts h0 hr) ?_ ?_
  · show ldep H (q _) = j₀
    rw [hz]; unfold ldep rk; split_ifs <;> omega
  · unfold Lens
    rw [← hq.len, packE, packY, Multiset.map_add, Multiset.map_map, Multiset.map_map, show (∑ i, cons2 (K i)).map (fun e : V × V => |(q e.1 : ℤ) - q e.2|) = ∑ i, (cons2 (K i)).map (fun e : V × V => |(q e.1 : ℤ) - q e.2|) from
      map_sum (Multiset.mapAddMonoidHom fun e : V × V => |(q e.1 : ℤ) - q e.2|) _ _]
    simp only [hrk]
    congr 2
    exact sum_congr rfl fun i _ => dl_cons2 (fun v => (q v : ℤ)) (K i)

end LargeTrees.LongChains
