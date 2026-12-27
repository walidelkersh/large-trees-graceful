import LargeTrees.LongChains.Ports.Labels
import LargeTrees.LongChains.Ports.Units
import LargeTrees.Reduction

/-!
# Classes 3/4: lifting a quotient labelling (Younso, Lemma `join` and `automatic_midpoint_ports.tex`)

`Lift`: a tree `G` cut into a labelled start `A` (outer bands) and units (paths) on the depths `0, …, H-1`; the links between units, and
between start and units, have quotient lengths `1, …, H-1`, and one extra link, the cut tip, has length `S = H D + 2e`.
`Lift.graceful`: with the flow property `Routes`, `G` is graceful.
-/

namespace LargeTrees.LongChains
open Finset

/-! ### Labels and lengths of lists -/

theorem map_msum {α β ι : Type} (f : α → β) (m : ι → Multiset α) (s : Finset ι) : (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := map_sum (Multiset.mapAddMonoidHom f) m s

theorem mem_msum {α ι : Type} {m : ι → Multiset α} {s : Finset ι} {a : α} : a ∈ ∑ i ∈ s, m i ↔ ∃ i ∈ s, a ∈ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, Multiset.mem_add, ih]; simp

/-- Consecutive pairs of a list. -/
def prs {V : Type} : List V → Multiset (V × V)
  | a :: b :: l => {(a, b)} + prs (b :: l)
  | _ => 0

theorem pr_adj {n : ℕ} {G : SimpleGraph (Fin n)} : ∀ l : List (Fin n), l.Chain' G.Adj → ∀ x ∈ prs l, G.Adj x.1 x.2
  | [], _, x, hx => absurd hx (Multiset.not_mem_zero x)
  | [_], _, x, hx => absurd hx (Multiset.not_mem_zero x)
  | a :: b :: l, h, x, hx => by
    rw [List.chain'_cons] at h
    rcases Multiset.mem_add.1 hx with h1 | h1
    · rw [Multiset.mem_singleton.1 h1]; exact h.1
    · exact pr_adj (b :: l) h.2 x h1

theorem pr_map {V : Type} (f : V → ℤ) : ∀ l : List V, (prs l).map (fun x => |f x.1 - f x.2|) = dl (l.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by rw [prs, Multiset.map_add, pr_map f (b :: l)]; rfl

theorem dl_shift (c : ℤ) : ∀ l : List ℤ, dl (l.map (c + ·)) = dl l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := dl_shift c (b :: l)
    rw [List.map_cons] at this
    rw [List.map_cons, List.map_cons, dl, this, dl]; congr 3; ring

theorem dl_append (x y : ℤ) (l₂ : List ℤ) : ∀ l₁ : List ℤ, dl (l₁ ++ [x] ++ y :: l₂) = dl (l₁ ++ [x]) + {|x - y|} + dl (y :: l₂)
  | [] => by simp [dl]
  | [a] => by show {|a - x|} + ({|x - y|} + dl (y :: l₂)) = {|a - x|} + 0 + {|x - y|} + dl (y :: l₂); abel
  | a :: b :: l => by
    have := dl_append x y l₂ (b :: l)
    simp only [List.cons_append, dl] at this ⊢
    rw [this]; abel

/-- Concatenating the packets of a unit. -/
theorem dl_flat {P : ℕ → List ℤ} {α β r : ℕ → ℤ} {D : ℤ} : ∀ (J : List ℕ) (j : ℕ), (∀ i ∈ j :: J, (∃ l, P i = α i :: l) ∧ ∃ l, P i = l ++ [β i]) →
    (j :: J).Chain' (fun x y => |β x - α y| = D*|r x - r y|) →
    dl ((j :: J).flatMap P) = ((j :: J).map fun i => dl (P i)).sum + (dl ((j :: J).map r)).map (D * ·) ∧ ∃ l, (j :: J).flatMap P = α j :: l
  | [], j, h, _ => by
    obtain ⟨⟨l, hl⟩, -⟩ := h j (by simp)
    exact ⟨by simp [dl], l, by simpa using hl⟩
  | i :: J, j, h, hc => by
    rw [List.chain'_cons] at hc
    obtain ⟨h1, l, hl⟩ := dl_flat J i (fun x hx => h x (List.mem_cons_of_mem _ hx)) hc.2
    obtain ⟨⟨l₁, hl₁⟩, l₂, hl₂⟩ := h j (by simp)
    have h2 : (j :: i :: J).flatMap P = P j ++ (i :: J).flatMap P := List.flatMap_cons
    refine ⟨?_, l₁ ++ (i :: J).flatMap P, by rw [h2, hl₁]; rfl⟩
    have h3 : ((j :: i :: J).map fun i => dl (P i)).sum = dl (P j) + ((i :: J).map fun i => dl (P i)).sum := by rw [List.map_cons, List.sum_cons]
    rw [h2, hl, hl₂, dl_append, ← hl₂, ← hl, h1, hc.1, h3]
    show _ = _ + Multiset.map (D * ·) ({|r j - r i|} + dl ((i :: J).map r))
    rw [Multiset.map_add, Multiset.map_singleton]; abel

theorem coe_flat (P : ℕ → List ℤ) : ∀ J : List ℕ, ((J.flatMap P : List ℤ) : Multiset ℤ) = (J.map fun j => (P j : Multiset ℤ)).sum
  | [] => rfl
  | j :: J => by rw [List.flatMap_cons, ← Multiset.coe_add, coe_flat P J, List.map_cons, List.sum_cons]

/-- Prescribed labels along disjoint lists. -/
theorem exists_label {V ι : Type} (C : ι → List V) (L : ι → List ℤ) (g : V → ℤ) (hl : ∀ i, (C i).length = (L i).length) (hn : ∀ i, (C i).Nodup)
    (hd : ∀ i j, i ≠ j → List.Disjoint (C i) (C j)) : ∃ f : V → ℤ, (∀ i, (C i).map f = L i) ∧ ∀ v, (∀ i, v ∉ C i) → f v = g v := by
  classical
  refine ⟨fun v => if h : ∃ i, v ∈ C i then (L h.choose).getD ((C h.choose).idxOf v) 0 else g v, fun i => ?_, fun v hv => dif_neg fun ⟨i, hi⟩ => hv i hi⟩
  refine List.ext_getElem (by rw [List.length_map, hl]) fun k h1 h2 => ?_
  rw [List.length_map] at h1
  have hm : (C i)[k] ∈ C i := List.getElem_mem h1
  have hex : ∃ j, (C i)[k] ∈ C j := ⟨i, hm⟩
  have he : hex.choose = i := by
    by_contra h
    exact hd _ _ h hex.choose_spec hm
  rw [List.getElem_map, dif_pos hex, he, List.idxOf_getElem (hn i), List.getD_eq_getElem _ _ h2]

/-- **Graceful from a list of links.** -/
theorem graceful_of_links {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) (f : Fin n → ℤ) (hf : univ.val.map f = (Ico (0:ℤ) n).val)
    (E : Multiset (Fin n × Fin n)) (hE : ∀ x ∈ E, G.Adj x.1 x.2) (hl : E.map (fun x => |f x.1 - f x.2|) = (Ico (1:ℤ) n).val) : Graceful G := by
  classical
  have hr : ∀ v, 0 ≤ f v ∧ f v < n := fun v => by
    have : f v ∈ univ.val.map f := Multiset.mem_map_of_mem f (mem_univ v)
    rw [hf] at this; exact mem_Ico.1 (mem_def.2 this)
  have hinj : Function.Injective f := fun a b hab =>
    (Multiset.nodup_map_iff_inj_on univ.nodup).1 (by rw [hf]; exact (Ico (0:ℤ) n).nodup) a (mem_univ _) b (mem_univ _) hab
  let g : Fin n → Fin n := fun v => ⟨(f v).toNat, by have := hr v; omega⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b h => hinj (by have h1 := congrArg Fin.val h; have := hr a; have := hr b; simp only [g] at h1; omega), rfl⟩
  let len : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun i j => (((Equiv.ofBijective g hg) i).val - (((Equiv.ofBijective g hg) j).val : ℤ)).natAbs, fun i j => by dsimp; omega⟩
  have hlen : ∀ x : Fin n × Fin n, (len s(x.1, x.2) : ℤ) = |f x.1 - f x.2| := fun x => by
    show (((((f x.1).toNat : ℕ) : ℤ) - (((f x.2).toNat : ℕ) : ℤ)).natAbs : ℤ) = _
    rw [Int.toNat_of_nonneg (hr _).1, Int.toNat_of_nonneg (hr _).1, Int.natCast_natAbs]
  let E' : Multiset (Sym2 (Fin n)) := E.map fun x => s(x.1, x.2)
  have hE' : (E'.map len).map (fun k : ℕ => (k:ℤ)) = (Ico (1:ℤ) n).val := by
    rw [Multiset.map_map, Multiset.map_map, ← hl]; exact Multiset.map_congr rfl fun x _ => hlen x
  have hnd1 : (E'.map len).Nodup := Multiset.Nodup.of_map _ (by rw [hE']; exact (Ico (1:ℤ) n).nodup)
  have hnd : E'.Nodup := Multiset.Nodup.of_map _ hnd1
  have hcard : Multiset.card E' = n - 1 := by
    have := congrArg Multiset.card hE'
    rw [Multiset.card_map, Multiset.card_map] at this
    rw [this]; show (Ico (1:ℤ) n).card = _; rw [Int.card_Ico]; omega
  have hsub : (⟨E', hnd⟩ : Finset _) ⊆ G.edgeFinset := fun e he => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 (mem_def.1 he)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hE x hx
  have hEq : (⟨E', hnd⟩ : Finset _) = G.edgeFinset := eq_of_subset_of_card_le hsub (by
    have h1 := hG.card_edgeFinset
    rw [Fintype.card_fin] at h1
    show _ ≤ Multiset.card E'
    rw [hcard]; omega)
  refine ⟨Equiv.ofBijective g hg, ?_⟩
  show Set.BijOn len _ _
  rw [← hEq]
  have hmem : ∀ k : ℕ, k ∈ E'.map len ↔ 1 ≤ k ∧ k ≤ n - 1 := fun k => by
    have h1 : k ∈ E'.map len ↔ (k:ℤ) ∈ (E'.map len).map (fun k : ℕ => (k:ℤ)) := by simp
    rw [h1, hE', ← mem_def, mem_Ico]; omega
  refine ⟨fun e he => ?_, fun e he e' he' h => ?_, fun k hk => ?_⟩
  · simp only [coe_Icc, Set.mem_Icc]
    exact (hmem _).1 (Multiset.mem_map_of_mem len (mem_def.1 (mem_coe.1 he)))
  · exact (Multiset.nodup_map_iff_inj_on hnd).1 hnd1 e (mem_def.1 (mem_coe.1 he)) e' (mem_def.1 (mem_coe.1 he')) h
  · simp only [coe_Icc, Set.mem_Icc] at hk
    obtain ⟨e, he, h⟩ := Multiset.mem_map.1 ((hmem k).2 hk)
    exact ⟨e, mem_coe.2 (mem_def.2 he), h⟩

/-! ### The lifting theorem -/

/-- A tree cut into a labelled start and units on the inner ranks. `x i s`, `r i s`: end vertex and end depth of unit `i` (`s = false`: first,
`s = true`: last); `X`: links between units; `Y`: links from start vertices of quotient rank `γ` (relative to the inner interval) to units; `a₀`, `z₀`: the cut tip. -/
structure Lift {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℕ) (W e b l : ℤ) {ι : Type} [Fintype ι] (J : ι → List ℕ) (C : ι → List (Fin n)) (x : ι → Bool → Fin n) (r : ι → Bool → ℕ)
    (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (X : Multiset ((ι × Bool) × (ι × Bool))) (Y : Multiset ((Fin n × ℤ) × (ι × Bool)))
    (a₀ : Fin n) (z₀ : ι × Bool) : Prop where
  path : ∀ i, (C i).Chain' G.Adj
  xf : ∀ i, ∃ m, C i = x i false :: m
  xl : ∀ i, ∃ m, C i = m ++ [x i true]
  rf : ∀ i, ∃ m, J i = r i false :: m
  rl : ∀ i, ∃ m, J i = m ++ [r i true]
  verts : ∑ i, (C i : Multiset (Fin n)) + A.val = univ.val
  l0 : 0 ≤ l
  l1 : l + (H*(2*W+1) + 2*e) ≤ n
  lab : A.val.map g = (Ico 0 l).val + (Ico (l + (H*(2*W+1) + 2*e)) (n:ℤ)).val
  start : ∀ y ∈ EA, y.1 ∈ A ∧ y.2 ∈ A ∧ G.Adj y.1 y.2
  startL : EA.map (fun y => |g y.1 - g y.2|) = (Ico (H*(2*W+1) + 2*e + 1) (n:ℤ)).val
  linkX : ∀ y ∈ X, G.Adj (x y.1.1 y.1.2) (x y.2.1 y.2.2)
  linkY : ∀ y ∈ Y, y.1.1 ∈ A ∧ G.Adj y.1.1 (x y.2.1 y.2.2) ∧ g y.1.1 = l + ((2*W+1)*y.1.2 + e + W/2 + b)
  tip : a₀ ∈ A ∧ G.Adj a₀ (x z₀.1 z₀.2) ∧ |g a₀ - (l + port H W e (r z₀.1 z₀.2) b)| = H*(2*W+1) + 2*e
  quot : ∑ i, dl ((J i).map fun j => (rk H j : ℤ)) + X.map (fun y => |(rk H (r y.1.1 y.1.2) : ℤ) - rk H (r y.2.1 y.2.2)|) +
    Y.map (fun y : (Fin n × ℤ) × (ι × Bool) => |y.1.2 - (rk H (r y.2.1 y.2.2) : ℤ)|) = (Ico (1:ℤ) H).val

/-- **LIFT.** -/
theorem Lift.graceful {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {H : ℕ} {W e b l : ℤ} {ι : Type} [Fintype ι] {J : ι → List ℕ} {u : ℕ → ι} {sh : ι → Prop} {d : ι → ℤ}
    {C : ι → List (Fin n)} {x : ι → Bool → Fin n} {r : ι → Bool → ℕ} {A : Finset (Fin n)} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {X : Multiset ((ι × Bool) × (ι × Bool))}
    {Y : Multiset ((Fin n × ℤ) × (ι × Bool))} {a₀ : Fin n} {z₀ : ι × Bool} (h : Lift G H W e b l J C x r A g EA X Y a₀ z₀)
    (hU : Units H W e b J u (fun i => ((C i).length : ℤ)) sh d) (hR : Routes H W e b u (fun i => ((C i).length : ℤ)) sh d) : Graceful G := by
  classical
  obtain ⟨p, q, s, φ, hw, hS, hends⟩ := hU.word hR
  obtain ⟨P, hP, hPv, hPl⟩ := hw.labels
  obtain ⟨D, hD⟩ : ∃ D, D = 2*W+1 := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = (H:ℤ)*(2*W+1) + 2*e := ⟨_, rfl⟩
  have k1 := hU.hW; have k2 := hU.he; have H1 := hU.H1
  have hDS : 1 ≤ S := by rw [hSd]; have : (1:ℤ) ≤ H := by exact_mod_cast H1
                         nlinarith
  have hjH : ∀ i, ∀ j ∈ J i, j < H := fun i j hj => (hU.own i j hj).1
  -- sums over units
  have hsum {M : Type} [AddCommMonoid M] (F : ℕ → M) (i : ι) : ((J i).map F).sum = ∑ j ∈ (range H).filter (u · = i), F j := by
    rw [← List.sum_toFinset _ (hU.nodup i), hU.toFinset_eq]
  have hsum' {M : Type} [AddCommMonoid M] (F : ℕ → M) : ∑ i, ((J i).map F).sum = ∑ j ∈ range H, F j := by
    rw [sum_congr rfl fun i _ => hsum F i]; exact sum_fiberwise _ _ _
  -- the label list of a unit
  let L : ι → List ℤ := fun i => ((J i).flatMap P).map (l + ·)
  have hLl : ∀ i, (C i).length = (L i).length := fun i => by
    have h1 : (((J i).flatMap P).length : ℤ) = ((J i).map fun j => ((P j).length : ℤ)).sum := by
      rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]; rfl
    have h2 := hS i
    rw [← hsum] at h2
    have h3 : ((J i).map fun j => ((P j).length : ℤ)) = (J i).map fun x => 2*wdt W e x + 1 + net W (fun j => sh (u j)) (fun j => d (u j)) φ s H x - net W (fun j => sh (u j)) (fun j => d (u j)) φ s H (x+1) :=
      List.map_congr_left fun j hj => (hP j (hjH i j hj)).2.2
    rw [List.length_map]
    rw [h3, h2] at h1
    exact_mod_cast h1.symm
  have hnod : (∑ i, (C i : Multiset (Fin n)) + A.val).Nodup := by rw [h.verts]; exact univ.nodup
  have hCn : ∀ i, (C i).Nodup := fun i => Multiset.coe_nodup.1 (Multiset.nodup_of_le ((single_le_sum (f := fun i => (C i : Multiset (Fin n))) (fun _ _ => Multiset.zero_le _) (mem_univ i)).trans (Multiset.le_add_right _ _)) hnod)
  have hCd : ∀ i j, i ≠ j → List.Disjoint (C i) (C j) := fun i j hij => by
    have h1 : (C i : Multiset (Fin n)) + C j ≤ ∑ i, (C i : Multiset (Fin n)) + A.val := by
      rw [← sum_pair (f := fun i => (C i : Multiset (Fin n))) hij]
      exact (sum_le_sum_of_subset (subset_univ _)).trans (Multiset.le_add_right _ _)
    have := (Multiset.nodup_add.1 (Multiset.nodup_of_le h1 hnod)).2.2
    exact (Multiset.coe_disjoint _ _).1 this
  have hCA : ∀ v ∈ A, ∀ i, v ∉ C i := fun v hv i hi => by
    have := (Multiset.nodup_add.1 hnod).2.2
    exact Multiset.disjoint_left.1 this (mem_msum.2 ⟨i, mem_univ i, Multiset.mem_coe.2 hi⟩) hv
  obtain ⟨f, hfC, hfA⟩ := exists_label C L g hLl hCn hCd
  have hfA' : ∀ v ∈ A, f v = g v := fun v hv => hfA v (hCA v hv)
  -- lengths inside a unit
  have hunit : ∀ i, dl (L i) = ((J i).map fun j => dl (P j)).sum + (dl ((J i).map fun j => (rk H j : ℤ))).map (D * ·) ∧
      f (x i false) = l + port H W e (r i false) b ∧ f (x i true) = l + port H W e (r i true) b := fun i => by
    obtain ⟨m, hm⟩ := h.rf i; obtain ⟨m', hm'⟩ := h.rl i
    have hc : (J i).Chain' (fun y z => |port H W e y (q y) - port H W e z (p z)| = D*|(rk H y : ℤ) - rk H z|) := by
      rw [List.chain'_iff_get]
      intro k hk
      have h1 := (hends i k (by omega)).2.2 (by omega)
      simp only [List.get_eq_getElem]
      rw [h1, port, port, hD, ← abs_of_nonneg (show 0 ≤ 2*W+1 by omega), ← abs_mul, abs_of_nonneg (show 0 ≤ 2*W+1 by omega)]
      congr 1; ring
    have hPi : ∀ j ∈ J i, (∃ l, P j = port H W e j (p j) :: l) ∧ ∃ l, P j = l ++ [port H W e j (q j)] := fun j hj => ⟨(hP j (hjH i j hj)).1, (hP j (hjH i j hj)).2.1⟩
    have h1 := dl_flat (P := P) (α := fun j => port H W e j (p j)) (β := fun j => port H W e j (q j)) (r := fun j => (rk H j : ℤ)) (D := D) m (r i false) (by rw [← hm]; exact hPi) (by rw [← hm]; exact hc)
    rw [← hm] at h1
    refine ⟨(dl_shift l _).trans h1.1, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := h.xf i; obtain ⟨c', hc'⟩ := h1.2
      have h2 := hfC i
      have h3 : 0 < (J i).length := by rw [hm]; simp
      have h4 := (hends i 0 h3).1 rfl
      have h5 : (J i)[0] = r i false := by simp only [hm]; rfl
      rw [hc] at h2
      simp only [L, hc', List.map_cons] at h2
      rw [(List.cons.inj h2).1, ← h5, h4]
    · obtain ⟨c, hc⟩ := h.xl i
      obtain ⟨c', hc'⟩ := (hPi (r i true) (by rw [hm']; simp)).2
      have h2 := hfC i
      have h3 : (J i).length = m'.length + 1 := by rw [hm']; simp
      have h4 := (hends i m'.length (by omega)).2.1 h3.symm
      have h5 : (J i)[m'.length]'(by omega) = r i true := by simp only [hm']; simp
      have h6 : L i = (m'.flatMap P ++ c').map (l + ·) ++ [l + port H W e (r i true) (q (r i true))] := by
        show ((J i).flatMap P).map (l + ·) = _
        rw [hm', List.flatMap_append, List.flatMap_singleton, hc', ← List.append_assoc, List.map_append, List.map_singleton]
      rw [hc, h6, List.map_append, List.map_singleton] at h2
      have h7 := (List.append_inj' h2 rfl).2
      rw [(List.cons.inj h7).1, ← h5, h4]
  have hend : ∀ z : ι × Bool, f (x z.1 z.2) = l + port H W e (r z.1 z.2) b := fun z => by
    obtain ⟨i, t⟩ := z
    cases t
    exacts [(hunit i).2.1, (hunit i).2.2]
  have hport (y z : ℤ) : |(D*y + e + W/2 + b) - (D*z + e + W/2 + b)| = D*|y - z| := by
    rw [← abs_of_nonneg (show 0 ≤ D by omega), ← abs_mul, abs_of_nonneg (show 0 ≤ D by omega)]; congr 1; ring
  -- all links
  let ES : Multiset (Fin n × Fin n) := ∑ i, prs (C i)
  let EX : Multiset (Fin n × Fin n) := X.map fun y => (x y.1.1 y.1.2, x y.2.1 y.2.2)
  let EY : Multiset (Fin n × Fin n) := Y.map fun y => (y.1.1, x y.2.1 y.2.2)
  refine graceful_of_links hG f ?_ (ES + EX + EY + {(a₀, x z₀.1 z₀.2)} + EA) ?_ ?_
  · -- labels
    have h1 : (∑ i, (C i : Multiset (Fin n))).map f = ∑ i, (L i : Multiset ℤ) := by
      rw [map_msum]
      exact sum_congr rfl fun i _ => by rw [Multiset.map_coe, hfC i]
    have h2 : ∑ i, (L i : Multiset ℤ) = (Ico l (l + S)).val := by
      have h3 : ∀ i, (L i : Multiset ℤ) = (((J i).map fun j => (P j : Multiset ℤ)).sum).map (l + ·) := fun i => by rw [← coe_flat, Multiset.map_coe]
      rw [sum_congr rfl fun i _ => h3 i, ← map_msum, hsum', hPv, ← hSd]
      have h4 : (Ico l (l + S)).val = (Ico 0 S).val.map (· + l) := by clear * -; sum_tac'
      rw [h4]; exact Multiset.map_congr rfl fun y _ => add_comm l y
    have h4 : A.val.map f = A.val.map g := Multiset.map_congr rfl fun v hv => hfA' v hv
    have h5 := h.l0; have h6 := h.l1
    rw [← hSd] at h6
    rw [← h.verts, Multiset.map_add, h1, h2, h4, h.lab, ← hSd, ← iv_add h5 (show l ≤ n by omega), ← iv_add (show l ≤ l + S by omega) h6]; abel
  · -- adjacency
    intro y hy
    rcases Multiset.mem_add.1 hy with hy | hy
    · rcases Multiset.mem_add.1 hy with hy | hy
      · rcases Multiset.mem_add.1 hy with hy | hy
        · rcases Multiset.mem_add.1 hy with hy | hy
          · obtain ⟨i, -, hi⟩ := mem_msum.1 hy
            exact pr_adj _ (h.path i) y hi
          · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy; exact h.linkX z hz
        · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy; exact (h.linkY z hz).2.1
      · rw [Multiset.mem_singleton.1 hy]; exact h.tip.2.1
    · exact (h.start y hy).2.2
  · -- lengths
    have h1 : ES.map (fun y => |f y.1 - f y.2|) = ∑ j ∈ range H, dl (P j) + (∑ i, dl ((J i).map fun j => (rk H j : ℤ))).map (D * ·) := by
      rw [map_msum,
        sum_congr rfl fun i _ => (pr_map f (C i)).trans ((congrArg dl (hfC i)).trans (hunit i).1), sum_add_distrib, hsum', map_msum]
    have h2 : EX.map (fun y => |f y.1 - f y.2|) = (X.map (fun y => |(rk H (r y.1.1 y.1.2) : ℤ) - rk H (r y.2.1 y.2.2)|)).map (D * ·) := by
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun y _ => ?_
      show |f (x y.1.1 y.1.2) - f (x y.2.1 y.2.2)| = D*_
      rw [hend y.1, hend y.2, add_sub_add_left_eq_sub, port, port, ← hD, hport]
    have h3 : EY.map (fun y => |f y.1 - f y.2|) = (Y.map (fun y : (Fin n × ℤ) × (ι × Bool) => |y.1.2 - (rk H (r y.2.1 y.2.2) : ℤ)|)).map (D * ·) := by
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun y hy => ?_
      obtain ⟨g1, -, g2⟩ := h.linkY y hy
      show |f y.1.1 - f (x y.2.1 y.2.2)| = D*_
      rw [hfA' _ g1, g2, hend y.2, add_sub_add_left_eq_sub, port, ← hD, hport]
    have h4 : EA.map (fun y => |f y.1 - f y.2|) = (Ico (S+1) (n:ℤ)).val := by
      rw [hSd, ← h.startL]
      exact Multiset.map_congr rfl fun y hy => by obtain ⟨g1, g2, -⟩ := h.start y hy; rw [hfA' _ g1, hfA' _ g2]
    have h5 : |f a₀ - f (x z₀.1 z₀.2)| = S := by rw [hfA' _ h.tip.1, hend z₀, h.tip.2.2, hSd]
    have h6 : (Ico (1:ℤ) H).val.map (D * ·) = ∑ i ∈ range (H-1), {((i:ℤ)+1)*(2*W+1)} := by
      have h7 : Ico (1:ℤ) H = (range (H-1)).image fun i : ℕ => (i:ℤ)+1 := by
        ext z; simp only [mem_Ico, mem_image, mem_range]
        exact ⟨fun ⟨a, b⟩ => ⟨(z-1).toNat, by omega, by omega⟩, fun ⟨i, hi, hz⟩ => by omega⟩
      rw [h7, image_val_of_injOn (fun a _ b _ h => by have h : (a:ℤ)+1 = b+1 := h; omega), Multiset.map_map, ← hD]
      have h8 : ∀ m : Multiset ℕ, m.map ((D * ·) ∘ fun i : ℕ => (i:ℤ)+1) = (m.map fun i : ℕ => ({((i:ℤ)+1)*D} : Multiset ℤ)).sum := fun m => by
        induction m using Multiset.induction_on with
        | empty => rfl
        | cons a m ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ih, ← Multiset.singleton_add]; congr 2; show D*((a:ℤ)+1) = _; ring
      exact h8 _
    rw [Multiset.map_add, Multiset.map_add, Multiset.map_add, Multiset.map_add, h1, h2, h3, h4, Multiset.map_singleton, h5]
    have h7 := congrArg (Multiset.map (D * ·)) h.quot
    rw [Multiset.map_add, Multiset.map_add, h6] at h7
    have h8 := h.l0; have h9 := h.l1
    rw [← hSd] at h9
    rw [← hSd] at hPl
    have h11 : S < n := by
      have h12 : g a₀ ∈ A.val.map g := Multiset.mem_map_of_mem g h.tip.1
      rw [h.lab, ← hSd, Multiset.mem_add, ← mem_def, ← mem_def, mem_Ico, mem_Ico] at h12; omega
    have h10 : (Ico (1:ℤ) S).val + {S} + (Ico (S+1) (n:ℤ)).val = (Ico (1:ℤ) n).val := by clear * - h11 hDS; sum_tac'
    rw [← h10, ← hPl, ← h7]; abel

end LargeTrees.LongChains
