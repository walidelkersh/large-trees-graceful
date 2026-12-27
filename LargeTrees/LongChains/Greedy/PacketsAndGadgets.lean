import LargeTrees.LongChains.Greedy.Abstract

/-!
# Classes 3/4: greedy placement of packets and gadgets

Links: `a l` is a packet or a fixed number (contact with the start), `b l` a packet. A labelling `q` is known on `S`. The items `it 0, …, it (N-1)` are disjoint sets of packets
(one packet, or a gadget with its two sides); item `i` is placed by one number `x < H`, which gives its packets the labels `tm i x v`.
If every item always keeps enough choices with labels in `P` and lengths in `D`, all items can be placed with different new labels and different new lengths.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {V 𝓛 : Type} [Fintype 𝓛]

/-- Value of the first end of a link. -/
def lv (q : V → ℕ) : ℤ ⊕ V → ℤ
  | .inl c => c
  | .inr v => q v

/-- Length of a link. -/
def llen (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (q : V → ℕ) (l : 𝓛) : ℕ := (lv q (a l) - q (b l)).natAbs

/-- The link lies inside `S`. -/
def Ins (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (l : 𝓛) : Prop := (∀ v, a l = .inr v → v ∈ S) ∧ b l ∈ S

/-- Packets known before item `i`. -/
noncomputable def upto (S : Finset V) (it : ℕ → Finset V) (i : ℕ) : Finset V := S ∪ (range i).biUnion it

/-- Links completed by item `i`. -/
noncomputable def fresh (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (it : ℕ → Finset V) (i : ℕ) : Finset 𝓛 :=
  univ.filter fun l => Ins a b (upto S it (i+1)) l ∧ ¬ Ins a b (upto S it i) l

/-- The labelling after item `i` was placed with the number `x`. -/
noncomputable def put (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (i x : ℕ) (q : V → ℕ) (v : V) : ℕ := if v ∈ it i then tm i x v else q v

/-- The number `x` is a good choice for item `i`. -/
def Okay (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ) (i : ℕ) (q : V → ℕ) (x : ℕ) : Prop :=
  (∀ v ∈ it i, tm i x v ∈ P) ∧ (∀ v ∈ it i, ∀ v' ∈ it i, tm i x v = tm i x v' → v = v') ∧ (∀ l ∈ fresh a b S it i, llen a b (put it tm i x q) l ∈ D) ∧
    ∀ l ∈ fresh a b S it i, ∀ l' ∈ fresh a b S it i, llen a b (put it tm i x q) l = llen a b (put it tm i x q) l' → l = l'

private lemma int_natAbs_sub_comm (x y : ℤ) : (x - y).natAbs = (y - x).natAbs := by
  obtain h1 | h1 := Int.natAbs_eq (x - y) <;> obtain h2 | h2 := Int.natAbs_eq (y - x) <;> omega

private noncomputable def lb (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (q₀ : V → ℕ)
    (f : ℕ → ℕ) : ℕ → V → ℕ
  | 0 => q₀
  | i + 1 => put it tm i (f i) (lb it tm q₀ f i)

private lemma lb_congr (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (q₀ : V → ℕ)
    {f g : ℕ → ℕ} {i : ℕ} (h : ∀ j < i, f j = g j) :
    lb it tm q₀ f i = lb it tm q₀ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change put it tm i (f i) (lb it tm q₀ f i) = put it tm i (g i) (lb it tm q₀ g i)
    rw [h i (Nat.lt_succ_self i), ih fun j hj => h j (Nat.lt_succ_of_lt hj)]

private lemma lb_not_mem (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (q₀ : V → ℕ)
    (f : ℕ → ℕ) (i : ℕ) {v : V} (hv : v ∉ (range i).biUnion it) :
    lb it tm q₀ f i v = q₀ v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hvi : v ∉ it i := fun h => hv (mem_biUnion.2 ⟨i, mem_range.2 (Nat.lt_succ_self i), h⟩)
    have hv_prev : v ∉ (range i).biUnion it := fun h => by
      rcases mem_biUnion.1 h with ⟨j, hj, hvj⟩
      exact hv (mem_biUnion.2 ⟨j, mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 hj)), hvj⟩)
    change put it tm i (f i) (lb it tm q₀ f i) v = q₀ v
    unfold put
    rw [if_neg hvi]
    exact ih hv_prev

private lemma lb_mem {N : ℕ} (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (q₀ : V → ℕ)
    (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j)) (f : ℕ → ℕ)
    {j k : ℕ} (hj : j + 1 ≤ k) (hk : k ≤ N) {v : V} (hv : v ∈ it j) :
    lb it tm q₀ f k v = tm j (f j) v := by
  revert hj hk
  induction k with
  | zero =>
    intro hj _
    omega
  | succ k ih =>
    intro hj hk
    change put it tm k (f k) (lb it tm q₀ f k) v = tm j (f j) v
    by_cases hkj : k = j
    · subst hkj
      unfold put
      rw [if_pos hv]
    · have hkN : k < N := by omega
      have hjk : j < k := by omega
      have hv_not : v ∉ it k := disjoint_right.1 (hd k hkN j hjk) hv
      unfold put
      rw [if_neg hv_not]
      exact ih (by omega) (by omega)

private lemma lb_eq_of_mem_upto {N : ℕ} (S : Finset V) (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ)
    (q₀ : V → ℕ) (hS : ∀ i < N, Disjoint (it i) S)
    (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j))
    (f : ℕ → ℕ) {m k : ℕ} (hm : m ≤ k) (hk : k ≤ N) {u : V} (hu : u ∈ upto S it m) :
    lb it tm q₀ f k u = lb it tm q₀ f m u := by
  revert hm hk
  induction k with
  | zero =>
    intro hm _
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ k ih =>
    intro hm hk
    by_cases hmk : m = k + 1
    · subst hmk
      rfl
    · have hkN : k < N := by omega
      have hu_not : u ∉ it k := by
        have hu' := hu
        rw [upto, mem_union, mem_biUnion] at hu'
        rcases hu' with huS | ⟨j, hj, huj⟩
        · exact disjoint_right.1 (hS k hkN) huS
        · exact disjoint_right.1 (hd k hkN j (by rw [mem_range] at hj; omega)) huj
      change put it tm k (f k) (lb it tm q₀ f k) u = lb it tm q₀ f m u
      unfold put
      rw [if_neg hu_not]
      exact ih (by omega) (by omega)

omit [Fintype 𝓛] in
private lemma llen_eq_of_Ins {N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (q₀ : V → ℕ)
    (hS : ∀ i < N, Disjoint (it i) S) (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j))
    (f : ℕ → ℕ) {m k : ℕ} (hm : m ≤ k) (hk : k ≤ N) {l : 𝓛} (hl : Ins a b (upto S it m) l) :
    llen a b (lb it tm q₀ f k) l = llen a b (lb it tm q₀ f m) l := by
  have hb : lb it tm q₀ f k (b l) = lb it tm q₀ f m (b l) :=
    lb_eq_of_mem_upto S it tm q₀ hS hd f hm hk hl.2
  have ha : lv (lb it tm q₀ f k) (a l) = lv (lb it tm q₀ f m) (a l) := by
    cases ha_eq : a l with
    | inl c => rfl
    | inr v =>
      simp only [lv]
      exact congrArg (fun n : ℕ => (n : ℤ))
        (lb_eq_of_mem_upto S it tm q₀ hS hd f hm hk (hl.1 v ha_eq))
  unfold llen
  rw [ha, hb]

/-- Labels below `H`, different on the packets known before item `i`. -/
def Fine (H : ℕ) (S : Finset V) (it : ℕ → Finset V) (i : ℕ) (q : V → ℕ) : Prop := (∀ v, q v < H) ∧ Set.InjOn q (upto S it i)

private noncomputable def packC (H N : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ) (i : ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  if i < N ∧ Fine H S it i (lb it tm q₀ f i) then
    (range H).filter fun x => Okay a b S it tm P D i (lb it tm q₀ f i) x
  else ∅

private noncomputable def packR (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (i : ℕ) (f : ℕ → ℕ) (x : ℕ) : Finset (ℕ ⊕ ℕ) :=
  ((it i).image fun v => Sum.inl (tm i x v)) ∪
    ((fresh a b S it i).image fun l => Sum.inr (llen a b (put it tm i x (lb it tm q₀ f i)) l))

private lemma packC_congr (H N : ℕ) (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    {i : ℕ} {f g : ℕ → ℕ} (hfg : ∀ j < i, f j = g j) :
    packC H N a b S q₀ it tm P D i f = packC H N a b S q₀ it tm P D i g := by
  unfold packC
  rw [lb_congr it tm q₀ hfg]

private lemma packR_congr (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ)
    {i : ℕ} {f g : ℕ → ℕ} (hfg : ∀ j < i, f j = g j) :
    packR a b S q₀ it tm i f = packR a b S q₀ it tm i g := by
  funext x
  unfold packR
  rw [lb_congr it tm q₀ hfg]

private lemma lb_lt_H {H N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (h0 : ∀ v, q₀ v < H) (hP : ∀ x ∈ P, x < H) (f : ℕ → ℕ) {i : ℕ}
    (hf : ∀ j < i, f j ∈ packC H N a b S q₀ it tm P D j f) :
    ∀ v, lb it tm q₀ f i v < H := by
  cases i with
  | zero => exact h0
  | succ i =>
    have hfi : f i ∈ packC H N a b S q₀ it tm P D i f := hf i (Nat.lt_succ_self i)
    by_cases hcond : i < N ∧ Fine H S it i (lb it tm q₀ f i)
    · unfold packC at hfi
      rw [if_pos hcond, mem_filter] at hfi
      intro v
      change put it tm i (f i) (lb it tm q₀ f i) v < H
      unfold put
      by_cases hv : v ∈ it i
      · rw [if_pos hv]
        exact hP _ (hfi.2.1 v hv)
      · rw [if_neg hv]
        exact hcond.2.1 v
    · unfold packC at hfi
      rw [if_neg hcond] at hfi
      exact absurd hfi (not_mem_empty _)

private lemma lb_inj {H N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ) (hq : Set.InjOn q₀ S) (hP2 : ∀ x ∈ P, ∀ v ∈ S, q₀ v ≠ x)
    (hS : ∀ i < N, Disjoint (it i) S) (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j)) (f : ℕ → ℕ) {i : ℕ} (hi : i ≤ N)
    (hf : ∀ j < i, f j ∈ packC H N a b S q₀ it tm P D j f ∧ ∀ k < j, Disjoint (packR a b S q₀ it tm j f (f j)) (packR a b S q₀ it tm k f (f k))) :
    Set.InjOn (lb it tm q₀ f i) (upto S it i) := by
  have up0 : upto S it 0 = S := by simp [upto]
  induction i with
  | zero => rw [up0]; exact hq
  | succ i ih =>
    have ih := ih (by omega) fun j hj => hf j (by omega)
    obtain ⟨hC, hR⟩ := hf i (Nat.lt_succ_self i)
    have ok : Okay a b S it tm P D i (lb it tm q₀ f i) (f i) := by
      unfold packC at hC
      split_ifs at hC with h
      · exact (mem_filter.1 hC).2
      · exact absurd hC (not_mem_empty _)
    -- a new label is different from the old ones
    have key : ∀ u ∈ it i, ∀ u' ∈ upto S it i, tm i (f i) u ≠ lb it tm q₀ f i u' := fun u hu u' hu' e => by
      rcases mem_union.1 hu' with h | h
      · rw [lb_eq_of_mem_upto S it tm q₀ hS hd f (Nat.zero_le i) (by omega) (by rw [up0]; exact h)] at e
        exact hP2 _ (ok.1 u hu) u' h e.symm
      · obtain ⟨j, hj, h⟩ := mem_biUnion.1 h
        have hj := mem_range.1 hj
        rw [lb_mem it tm q₀ hd f (by omega : j + 1 ≤ i) (by omega) h] at e
        refine disjoint_left.1 (hR j hj) (mem_union_left _ (mem_image_of_mem _ hu)) ?_
        rw [e]; exact mem_union_left _ (mem_image_of_mem _ h)
    have old {u : V} (hu : u ∈ upto S it (i+1)) (h : u ∉ it i) : u ∈ upto S it i := by
      rcases mem_union.1 hu with h1 | h1
      · exact mem_union_left _ h1
      · obtain ⟨j, hj, h2⟩ := mem_biUnion.1 h1
        have hj := mem_range.1 hj
        have : j ≠ i := fun e => h (e ▸ h2)
        exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 (by omega), h2⟩)
    intro u hu u' hu' e
    change put it tm i (f i) (lb it tm q₀ f i) u = put it tm i (f i) (lb it tm q₀ f i) u' at e
    unfold put at e
    by_cases h : u ∈ it i <;> by_cases h' : u' ∈ it i
    · rw [if_pos h, if_pos h'] at e; exact ok.2.1 u h u' h' e
    · rw [if_pos h, if_neg h'] at e; exact absurd e (key u h u' (old (mem_coe.1 hu') h'))
    · rw [if_neg h, if_pos h'] at e; exact absurd e.symm (key u' h' u (old (mem_coe.1 hu) h))
    · rw [if_neg h, if_neg h'] at e; exact ih (mem_coe.2 (old (mem_coe.1 hu) h)) (mem_coe.2 (old (mem_coe.1 hu') h')) e

private lemma packC_card_gt {H N r : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (h0 : ∀ v, q₀ v < H) (hP : ∀ x ∈ P, x < H)
    (he : ∀ i < N, ∀ q : V → ℕ, Fine H S it i q → r * (r * N) < ((range H).filter fun x => Okay a b S it tm P D i q x).card)
    (hq : Set.InjOn q₀ S) (hP2 : ∀ x ∈ P, ∀ v ∈ S, q₀ v ≠ x) (hS : ∀ i < N, Disjoint (it i) S) (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j))
    {i : ℕ} (hi : i < N) (f : ℕ → ℕ) (hf : ∀ j < i, f j ∈ packC H N a b S q₀ it tm P D j f ∧ ∀ k < j, Disjoint (packR a b S q₀ it tm j f (f j)) (packR a b S q₀ it tm k f (f k))) :
    r * ((∅ : Finset (ℕ ⊕ ℕ)).card + r * N) < (packC H N a b S q₀ it tm P D i f).card := by
  have hlb : Fine H S it i (lb it tm q₀ f i) := ⟨lb_lt_H a b S q₀ it tm P D h0 hP f fun j hj => (hf j hj).1, lb_inj a b S q₀ it tm P D hq hP2 hS hd f hi.le hf⟩
  unfold packC
  rw [if_pos ⟨hi, hlb⟩, card_empty, Nat.zero_add]
  exact he i hi (lb it tm q₀ f i) hlb

private lemma packR_card_le {H N r : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (hr : ∀ i < N, 2 * (fresh a b S it i).card + (it i).card ≤ r)
    (i : ℕ) (f : ℕ → ℕ) (o : ℕ) (ho : o ∈ packC H N a b S q₀ it tm P D i f) :
    (packR a b S q₀ it tm i f o).card ≤ r := by
  by_cases hcond : i < N ∧ Fine H S it i (lb it tm q₀ f i)
  · unfold packR
    have h1 := card_union_le ((it i).image fun v => (Sum.inl (tm i o v) : ℕ ⊕ ℕ))
      ((fresh a b S it i).image fun l => (Sum.inr (llen a b (put it tm i o (lb it tm q₀ f i)) l) : ℕ ⊕ ℕ))
    have h2 : ((it i).image fun v => (Sum.inl (tm i o v) : ℕ ⊕ ℕ)).card ≤ (it i).card := card_image_le
    have h3 : ((fresh a b S it i).image fun l => (Sum.inr (llen a b (put it tm i o (lb it tm q₀ f i)) l) : ℕ ⊕ ℕ)).card ≤
        (fresh a b S it i).card := card_image_le
    have h4 := hr i hcond.1
    omega
  · unfold packC at ho
    rw [if_neg hcond] at ho
    exact absurd ho (not_mem_empty _)

private lemma mem_packC_range {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V} {q₀ : V → ℕ}
    {it : ℕ → Finset V} {tm : ℕ → ℕ → V → ℕ} {P D : Finset ℕ} {i : ℕ} {f : ℕ → ℕ} {o : ℕ}
    (ho : o ∈ packC H N a b S q₀ it tm P D i f) : o ∈ range H := by
  by_cases hcond : i < N ∧ Fine H S it i (lb it tm q₀ f i)
  · unfold packC at ho
    rw [if_pos hcond, mem_filter] at ho
    exact ho.1
  · unfold packC at ho
    rw [if_neg hcond] at ho
    exact absurd ho (not_mem_empty _)

private lemma fresh_llen_eq {N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (it : ℕ → Finset V)
    (tm : ℕ → ℕ → V → ℕ) (hS : ∀ i < N, Disjoint (it i) S)
    (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j))
    (hin : ∀ i < N, ∀ l, b l ∈ it i → ∀ v ∈ it i, a l ≠ .inr v)
    {i : ℕ} (hi : i < N) (q : V → ℕ) {l : 𝓛} (hl : l ∈ fresh a b S it i) :
    ∃ v ∈ it i, ∃ c : ℤ, ∀ x : ℕ, llen a b (put it tm i x q) l = (c - (tm i x v : ℤ)).natAbs := by
  unfold fresh at hl
  rw [mem_filter] at hl
  have hl_succ : Ins a b (upto S it (i + 1)) l := hl.2.1
  have hl_not : ¬ Ins a b (upto S it i) l := hl.2.2
  have hmem_succ : ∀ u, u ∈ upto S it (i + 1) ↔ u ∈ upto S it i ∨ u ∈ it i := by
    intro u
    simp only [upto, mem_union, mem_biUnion, mem_range]
    constructor
    · rintro (huS | ⟨j, hj, huj⟩)
      · exact Or.inl (Or.inl huS)
      · by_cases hji : j = i
        · subst hji
          exact Or.inr huj
        · exact Or.inl (Or.inr ⟨j, by omega, huj⟩)
    · rintro ((huS | ⟨j, hj, huj⟩) | hui)
      · exact Or.inl huS
      · exact Or.inr ⟨j, by omega, huj⟩
      · exact Or.inr ⟨i, Nat.lt_succ_self i, hui⟩
  have hdisj : ∀ u ∈ it i, u ∉ upto S it i := by
    intro u hui hu_upto
    rw [upto, mem_union, mem_biUnion] at hu_upto
    rcases hu_upto with huS | ⟨j, hj, huj⟩
    · exact disjoint_left.1 (hS i hi) hui huS
    · exact disjoint_left.1 (hd i hi j (mem_range.1 hj)) hui huj
  by_cases hb_mem : b l ∈ upto S it i
  · have hb_not : b l ∉ it i := fun h => hdisj (b l) h hb_mem
    cases ha_eq : a l with
    | inl c₀ =>
      exfalso
      exact hl_not ⟨fun v hv => (by rw [ha_eq] at hv; cases hv), hb_mem⟩
    | inr v =>
      have hv_not : v ∉ upto S it i := fun hv =>
        hl_not ⟨fun u hu => (by rw [ha_eq] at hu; injection hu with hvu; subst hvu; exact hv), hb_mem⟩
      have hv_it : v ∈ it i := ((hmem_succ v).1 (hl_succ.1 v ha_eq)).resolve_left hv_not
      refine ⟨v, hv_it, (q (b l) : ℤ), fun x => ?_⟩
      unfold llen
      rw [ha_eq]
      simp only [lv, put]
      rw [if_pos hv_it, if_neg hb_not]
      exact int_natAbs_sub_comm _ _
  · have hb_it : b l ∈ it i := ((hmem_succ (b l)).1 hl_succ.2).resolve_left hb_mem
    refine ⟨b l, hb_it, lv q (a l), fun x => ?_⟩
    have ha_lv : lv (put it tm i x q) (a l) = lv q (a l) := by
      cases ha_eq : a l with
      | inl c₀ => rfl
      | inr u =>
        have hu_not : u ∉ it i := fun hu => hin i hi l hb_it u hu ha_eq
        simp only [lv, put]
        rw [if_neg hu_not]
    unfold llen
    rw [ha_lv]
    simp only [put]
    rw [if_pos hb_it]

private lemma card_filter_tm_int_le_one {H : ℕ} (tm : ℕ → V → ℕ) (v : V) (t : ℤ)
    (hinj : ∀ x < H, ∀ x' < H, tm x v = tm x' v → x = x') :
    ((range H).filter fun x => (tm x v : ℤ) = t).card ≤ 1 := by
  rw [card_le_one]
  intro x hx x' hx'
  rw [mem_filter, mem_range] at hx hx'
  exact hinj x hx.1 x' hx'.1 (by omega)

private lemma count_inl_le {H N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (hinj : ∀ i < N, ∀ v ∈ it i, ∀ x < H, ∀ x' < H, tm i x v = tm i x' v → x = x')
    {i : ℕ} (hi : i < N) (f : ℕ → ℕ) (y : ℕ) :
    ((packC H N a b S q₀ it tm P D i f).filter fun o =>
      Sum.inl y ∈ packR a b S q₀ it tm i f o).card ≤ (it i).card := by
  have hle1 : ∀ v ∈ it i, ((range H).filter fun o => tm i o v = y).card ≤ 1 := by
    intro v hv
    rw [card_le_one]
    intro x hx x' hx'
    rw [mem_filter, mem_range] at hx hx'
    exact hinj i hi v hv x hx.1 x' hx'.1 (hx.2.trans hx'.2.symm)
  have hsub : (packC H N a b S q₀ it tm P D i f).filter
        (fun o => Sum.inl y ∈ packR a b S q₀ it tm i f o) ⊆
      (it i).biUnion fun v => (range H).filter fun o => tm i o v = y := by
    intro o ho
    obtain ⟨hoC, hoR⟩ := mem_filter.1 ho
    have hoH : o ∈ range H := mem_packC_range hoC
    unfold packR at hoR
    rw [mem_union] at hoR
    rcases hoR with hL | hR
    · rcases mem_image.1 hL with ⟨v, hv, hvy⟩
      injection hvy with hvy'
      rw [mem_biUnion]
      exact ⟨v, hv, mem_filter.2 ⟨hoH, hvy'⟩⟩
    · rcases mem_image.1 hR with ⟨l, _, hly⟩
      cases hly
  calc ((packC H N a b S q₀ it tm P D i f).filter fun o =>
          Sum.inl y ∈ packR a b S q₀ it tm i f o).card
      ≤ ((it i).biUnion fun v => (range H).filter fun o => tm i o v = y).card := card_le_card hsub
    _ ≤ (it i).card * 1 :=
        card_biUnion_le_card_mul (it i) (fun v => (range H).filter fun o => tm i o v = y) 1 hle1
    _ = (it i).card := Nat.mul_one _

private lemma count_inr_le {H N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (hS : ∀ i < N, Disjoint (it i) S) (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j))
    (hinj : ∀ i < N, ∀ v ∈ it i, ∀ x < H, ∀ x' < H, tm i x v = tm i x' v → x = x')
    (hin : ∀ i < N, ∀ l, b l ∈ it i → ∀ v ∈ it i, a l ≠ .inr v)
    {i : ℕ} (hi : i < N) (f : ℕ → ℕ) (d : ℕ) :
    ((packC H N a b S q₀ it tm P D i f).filter fun o =>
      Sum.inr d ∈ packR a b S q₀ it tm i f o).card ≤ 2 * (fresh a b S it i).card := by
  have hle2 : ∀ l ∈ fresh a b S it i,
      ((range H).filter fun o => llen a b (put it tm i o (lb it tm q₀ f i)) l = d).card ≤ 2 := by
    intro l hl
    obtain ⟨v, hv, c, hc⟩ := fresh_llen_eq a b S it tm hS hd hin hi (lb it tm q₀ f i) hl
    obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Finset ℕ, A₁ = (range H).filter fun o => (tm i o v : ℤ) = c - d :=
      ⟨_, rfl⟩
    obtain ⟨A₂, hA₂⟩ : ∃ A₂ : Finset ℕ, A₂ = (range H).filter fun o => (tm i o v : ℤ) = c + d :=
      ⟨_, rfl⟩
    have hsub_A : (range H).filter (fun o => llen a b (put it tm i o (lb it tm q₀ f i)) l = d) ⊆
        A₁ ∪ A₂ := by
      intro o ho
      rw [mem_filter, mem_range] at ho
      have hlen : (c - (tm i o v : ℤ)).natAbs = d := by rw [← hc o, ho.2]
      obtain hnat | hnat := Int.natAbs_eq (c - (tm i o v : ℤ))
      · rw [hlen] at hnat
        rw [mem_union, hA₁, mem_filter, mem_range]
        exact Or.inl ⟨ho.1, by omega⟩
      · rw [hlen] at hnat
        rw [mem_union, hA₂, mem_filter, mem_range]
        exact Or.inr ⟨ho.1, by omega⟩
    have hA₁_le : A₁.card ≤ 1 := by
      rw [hA₁]
      exact card_filter_tm_int_le_one (tm i) v (c - d) (hinj i hi v hv)
    have hA₂_le : A₂.card ≤ 1 := by
      rw [hA₂]
      exact card_filter_tm_int_le_one (tm i) v (c + d) (hinj i hi v hv)
    exact (card_le_card hsub_A).trans ((card_union_le A₁ A₂).trans (by omega))
  have hsub : (packC H N a b S q₀ it tm P D i f).filter
        (fun o => Sum.inr d ∈ packR a b S q₀ it tm i f o) ⊆
      (fresh a b S it i).biUnion fun l =>
        (range H).filter fun o => llen a b (put it tm i o (lb it tm q₀ f i)) l = d := by
    intro o ho
    obtain ⟨hoC, hoR⟩ := mem_filter.1 ho
    have hoH : o ∈ range H := mem_packC_range hoC
    unfold packR at hoR
    rw [mem_union] at hoR
    rcases hoR with hL | hR
    · rcases mem_image.1 hL with ⟨v, _, hvy⟩
      cases hvy
    · rcases mem_image.1 hR with ⟨l, hl, hld⟩
      injection hld with hld'
      rw [mem_biUnion]
      exact ⟨l, hl, mem_filter.2 ⟨hoH, hld'⟩⟩
  calc ((packC H N a b S q₀ it tm P D i f).filter fun o =>
          Sum.inr d ∈ packR a b S q₀ it tm i f o).card
      ≤ ((fresh a b S it i).biUnion fun l =>
          (range H).filter fun o => llen a b (put it tm i o (lb it tm q₀ f i)) l = d).card :=
        card_le_card hsub
    _ ≤ (fresh a b S it i).card * 2 :=
        card_biUnion_le_card_mul (fresh a b S it i)
          (fun l => (range H).filter fun o => llen a b (put it tm i o (lb it tm q₀ f i)) l = d)
          2 hle2
    _ = 2 * (fresh a b S it i).card := Nat.mul_comm _ _

private lemma packR_filter_card_le {H N r : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ)
    (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (hS : ∀ i < N, Disjoint (it i) S) (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j))
    (hinj : ∀ i < N, ∀ v ∈ it i, ∀ x < H, ∀ x' < H, tm i x v = tm i x' v → x = x')
    (hin : ∀ i < N, ∀ l, b l ∈ it i → ∀ v ∈ it i, a l ≠ .inr v)
    (hr : ∀ i < N, 2 * (fresh a b S it i).card + (it i).card ≤ r)
    (i : ℕ) (f : ℕ → ℕ) (z : ℕ ⊕ ℕ) :
    ((packC H N a b S q₀ it tm P D i f).filter fun o => z ∈ packR a b S q₀ it tm i f o).card ≤ r := by
  by_cases hcond : i < N ∧ Fine H S it i (lb it tm q₀ f i)
  · have hi := hcond.1
    have hri := hr i hi
    cases z with
    | inl y => exact (count_inl_le a b S q₀ it tm P D hinj hi f y).trans (by omega)
    | inr d => exact (count_inr_le a b S q₀ it tm P D hS hd hinj hin hi f d).trans (by omega)
  · unfold packC
    rw [if_neg hcond, filter_empty, card_empty]
    exact Nat.zero_le r

/-- A new link was completed by one of the items. -/
theorem fresh_of_Ins {N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (it : ℕ → Finset V)
    {l : 𝓛} (hlN : Ins a b (upto S it N) l) (hl0 : ¬ Ins a b S l) :
    ∃ i < N, l ∈ fresh a b S it i := by
  have hex : ∃ k, Ins a b (upto S it k) l := ⟨N, hlN⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  have hm_spec : Ins a b (upto S it m) l := by
    rw [hm]
    exact Nat.find_spec hex
  have hm_le : m ≤ N := by
    rw [hm]
    exact Nat.find_min' hex hlN
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, upto, range_zero, biUnion_empty, union_empty] at hm_spec
    exact hl0 hm_spec
  have hsucc : m - 1 + 1 = m := by omega
  refine ⟨m - 1, by omega, ?_⟩
  unfold fresh
  rw [mem_filter]
  refine ⟨mem_univ l, ?_, ?_⟩
  · rwa [hsucc]
  · have hlt : m - 1 < Nat.find hex := by
      rw [← hm]
      omega
    exact Nat.find_min hex hlt

/-- **Greedy placement.** -/
theorem greedy_pack {H r N : ℕ} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (q₀ : V → ℕ) (it : ℕ → Finset V) (tm : ℕ → ℕ → V → ℕ) (P D : Finset ℕ)
    (h0 : ∀ v, q₀ v < H) (hq : Set.InjOn q₀ S) (hP : ∀ x ∈ P, x < H) (hP2 : ∀ x ∈ P, ∀ v ∈ S, q₀ v ≠ x) (hS : ∀ i < N, Disjoint (it i) S) (hd : ∀ i < N, ∀ j < i, Disjoint (it i) (it j))
    (hinj : ∀ i < N, ∀ v ∈ it i, ∀ x < H, ∀ x' < H, tm i x v = tm i x' v → x = x')
    (hin : ∀ i < N, ∀ l, b l ∈ it i → ∀ v ∈ it i, a l ≠ .inr v)
    (hr : ∀ i < N, 2*(fresh a b S it i).card + (it i).card ≤ r)
    (he : ∀ i < N, ∀ q : V → ℕ, Fine H S it i q → r*(r*N) < ((range H).filter fun x => Okay a b S it tm P D i q x).card) :
    ∃ q : V → ℕ, (∀ v, q v < H) ∧ (∀ v, v ∉ upto S it N \ S → q v = q₀ v) ∧ (∀ v ∈ upto S it N \ S, q v ∈ P) ∧ Set.InjOn q (upto S it N \ S : Finset V) ∧
      (∀ l, Ins a b (upto S it N) l → ¬ Ins a b S l → llen a b q l ∈ D) ∧
      (∀ l l', Ins a b (upto S it N) l → ¬ Ins a b S l → Ins a b (upto S it N) l' → ¬ Ins a b S l' → llen a b q l = llen a b q l' → l = l') ∧ ∀ i < N, ∃ x < H, ∀ v ∈ it i, q v = tm i x v := by
  obtain ⟨f, hf⟩ := greedy_items (O := ℕ) (Z := ℕ ⊕ ℕ) N r ∅
    (packC H N a b S q₀ it tm P D)
    (packR a b S q₀ it tm)
    (fun i f g hfg => packC_congr H N a b S q₀ it tm P D hfg)
    (fun i f g hfg => packR_congr a b S q₀ it tm hfg)
    (fun i hi f hf => packC_card_gt a b S q₀ it tm P D h0 hP he hq hP2 hS hd hi f hf)
    (fun i f o ho => packR_card_le a b S q₀ it tm P D hr i f o ho)
    (fun i f z => packR_filter_card_le a b S q₀ it tm P D hS hd hinj hin hr i f z)
  have hfC : ∀ i < N, f i ∈ packC H N a b S q₀ it tm P D i f := fun i hi => (hf i hi).1
  have hf_okay : ∀ i < N, Okay a b S it tm P D i (lb it tm q₀ f i) (f i) := fun i hi => by
    have hfi := hfC i hi
    have hlb : Fine H S it i (lb it tm q₀ f i) := ⟨lb_lt_H a b S q₀ it tm P D h0 hP f fun j hj => hfC j (lt_trans hj hi),
      lb_inj a b S q₀ it tm P D hq hP2 hS hd f hi.le fun j hj => ⟨hfC j (lt_trans hj hi), (hf j (lt_trans hj hi)).2.2⟩⟩
    unfold packC at hfi
    rw [if_pos ⟨hi, hlb⟩, mem_filter] at hfi
    exact hfi.2
  have mem_sdiff_upto : ∀ {v : V}, v ∈ upto S it N \ S → ∃ i < N, v ∈ it i := by
    intro v hv
    rw [mem_sdiff, upto, mem_union, mem_biUnion] at hv
    rcases hv.1 with hvS | ⟨i, hi, hvi⟩
    · exact absurd hvS hv.2
    · exact ⟨i, mem_range.1 hi, hvi⟩
  refine ⟨lb it tm q₀ f N, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ⟨f i, mem_range.1 (mem_packC_range (hfC i hi)), fun v hv => lb_mem it tm q₀ hd f (by omega) le_rfl hv⟩⟩
  · exact lb_lt_H a b S q₀ it tm P D h0 hP f hfC
  · intro v hv
    have hv_not : v ∉ (range N).biUnion it := by
      intro hmem
      rw [mem_biUnion] at hmem
      rcases hmem with ⟨i, hi, hvi⟩
      rw [mem_range] at hi
      have hvS : v ∉ S := disjoint_left.1 (hS i hi) hvi
      apply hv
      rw [mem_sdiff, upto, mem_union, mem_biUnion]
      exact ⟨Or.inr ⟨i, mem_range.2 hi, hvi⟩, hvS⟩
    exact lb_not_mem it tm q₀ f N hv_not
  · intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_sdiff_upto hv
    rw [lb_mem it tm q₀ hd f (by omega : i + 1 ≤ N) le_rfl hvi]
    exact (hf_okay i hi).1 v hvi
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [mem_coe] at hv₁ hv₂
    obtain ⟨i₁, hi₁, hv₁i⟩ := mem_sdiff_upto hv₁
    obtain ⟨i₂, hi₂, hv₂i⟩ := mem_sdiff_upto hv₂
    rw [lb_mem it tm q₀ hd f (by omega : i₁ + 1 ≤ N) le_rfl hv₁i,
        lb_mem it tm q₀ hd f (by omega : i₂ + 1 ≤ N) le_rfl hv₂i] at heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hdisj := (hf i₂ hi₂).2.2 i₁ hlt
      have hm₁ : Sum.inl (tm i₁ (f i₁) v₁) ∈ packR a b S q₀ it tm i₁ f (f i₁) := by
        unfold packR
        exact mem_union.2 (Or.inl (mem_image_of_mem _ hv₁i))
      have hm₂ : Sum.inl (tm i₂ (f i₂) v₂) ∈ packR a b S q₀ it tm i₂ f (f i₂) := by
        unfold packR
        exact mem_union.2 (Or.inl (mem_image_of_mem _ hv₂i))
      rw [← heq] at hm₂
      exact absurd hm₁ (disjoint_left.1 hdisj hm₂)
    · exact (hf_okay i₁ hi₁).2.1 v₁ hv₁i v₂ hv₂i heq
    · have hdisj := (hf i₁ hi₁).2.2 i₂ hgt
      have hm₁ : Sum.inl (tm i₁ (f i₁) v₁) ∈ packR a b S q₀ it tm i₁ f (f i₁) := by
        unfold packR
        exact mem_union.2 (Or.inl (mem_image_of_mem _ hv₁i))
      have hm₂ : Sum.inl (tm i₂ (f i₂) v₂) ∈ packR a b S q₀ it tm i₂ f (f i₂) := by
        unfold packR
        exact mem_union.2 (Or.inl (mem_image_of_mem _ hv₂i))
      rw [heq] at hm₁
      exact absurd hm₂ (disjoint_left.1 hdisj hm₁)
  · intro l hlN hl0
    obtain ⟨i, hi, hfl⟩ := fresh_of_Ins a b S it hlN hl0
    have hfl_ins : Ins a b (upto S it (i + 1)) l := by
      unfold fresh at hfl
      exact (mem_filter.1 hfl).2.1
    have hlen : llen a b (lb it tm q₀ f N) l = llen a b (put it tm i (f i) (lb it tm q₀ f i)) l :=
      llen_eq_of_Ins a b S it tm q₀ hS hd f (by omega : i + 1 ≤ N) le_rfl hfl_ins
    rw [hlen]
    exact (hf_okay i hi).2.2.1 l hfl
  · intro l l' hlN hl0 hlN' hl0' heq
    obtain ⟨i, hi, hfl⟩ := fresh_of_Ins a b S it hlN hl0
    obtain ⟨i', hi', hfl'⟩ := fresh_of_Ins a b S it hlN' hl0'
    have hfl_ins : Ins a b (upto S it (i + 1)) l := by
      unfold fresh at hfl
      exact (mem_filter.1 hfl).2.1
    have hfl'_ins : Ins a b (upto S it (i' + 1)) l' := by
      unfold fresh at hfl'
      exact (mem_filter.1 hfl').2.1
    have hlen : llen a b (lb it tm q₀ f N) l = llen a b (put it tm i (f i) (lb it tm q₀ f i)) l :=
      llen_eq_of_Ins a b S it tm q₀ hS hd f (by omega : i + 1 ≤ N) le_rfl hfl_ins
    have hlen' : llen a b (lb it tm q₀ f N) l' = llen a b (put it tm i' (f i') (lb it tm q₀ f i')) l' :=
      llen_eq_of_Ins a b S it tm q₀ hS hd f (by omega : i' + 1 ≤ N) le_rfl hfl'_ins
    rw [hlen, hlen'] at heq
    rcases lt_trichotomy i i' with hlt | rfl | hgt
    · have hdisj := (hf i' hi').2.2 i hlt
      have hm : Sum.inr (llen a b (put it tm i (f i) (lb it tm q₀ f i)) l) ∈
          packR a b S q₀ it tm i f (f i) := by
        unfold packR
        exact mem_union.2 (Or.inr (mem_image_of_mem _ hfl))
      have hm' : Sum.inr (llen a b (put it tm i' (f i') (lb it tm q₀ f i')) l') ∈
          packR a b S q₀ it tm i' f (f i') := by
        unfold packR
        exact mem_union.2 (Or.inr (mem_image_of_mem _ hfl'))
      rw [← heq] at hm'
      exact absurd hm (disjoint_left.1 hdisj hm')
    · exact (hf_okay i hi).2.2.2 l hfl l' hfl' heq
    · have hdisj := (hf i hi).2.2 i' hgt
      have hm : Sum.inr (llen a b (put it tm i (f i) (lb it tm q₀ f i)) l) ∈
          packR a b S q₀ it tm i f (f i) := by
        unfold packR
        exact mem_union.2 (Or.inr (mem_image_of_mem _ hfl))
      have hm' : Sum.inr (llen a b (put it tm i' (f i') (lb it tm q₀ f i')) l') ∈
          packR a b S q₀ it tm i' f (f i') := by
        unfold packR
        exact mem_union.2 (Or.inr (mem_image_of_mem _ hfl'))
      rw [heq] at hm
      exact absurd hm' (disjoint_left.1 hdisj hm)

end LargeTrees.LongChains
