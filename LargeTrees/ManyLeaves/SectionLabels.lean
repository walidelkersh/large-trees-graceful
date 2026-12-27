import LargeTrees.ManyLeaves.Anchor.Fresh
import LargeTrees.ManyLeaves.Identities
import LargeTrees.ManyLeaves.Indexed

/-!
# Labels of long sections (`chains.tex`, "Replacing a section", "Cap ranks"; `degree.tex`)

Section `i < r` runs from a label `U i` to a label `c i` through `2w + 12` new vertices:
six-edge connection from `U i` to the cap `(w+2j)M + 2a`, indexed path, cap `(w+j)M + a`, six-edge
connection to `c i`, where `a = a i` and `j = 1` for odd `a`, `j = 4` for even `a`. Connection labels
lie in the reserve `R` modulo `L`, all others in `Z`.
-/

open Finset

namespace LargeTrees.ManyLeaves

/-- Interior labels of the connection from `V + 2S` to `V` with parameter `Y` (`connect6`). -/
def con (V S Y : ℤ) : ℕ → ℤ
  | 0 => Y
  | 1 => V + 2 * S - Y
  | 2 => V + 2 * S - 2 * Y
  | 3 => S - Y
  | _ => V + S - Y

/-- One connection: its interior labels lie in `R`, avoid `X` and are distinct. -/
theorem exists_conn {L : ℕ} (hL : 0 < L) (R : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    {V S : ℤ} (hV : 0 < V) (n : ℕ) (X : Finset ℤ) (hX : X.card ≤ 5 * n)
    (hS : (L : ℤ) * (100 * (n + 2)) ≤ S) :
    ∃ Y : ℤ, S < 3 * Y ∧ 3 * Y < 2 * S ∧ (∀ m < 5, ((con V S Y m : ℤ) : ZMod L) ∈ R) ∧
      (∀ m < 5, con V S Y m ∉ X) ∧
      ∀ m < 5, ∀ m' < 5, con V S Y m = con V S Y m' → m = m' := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  obtain ⟨ρ, h0, h1, h2, h3, h4⟩ := hR V S
  obtain ⟨ρ, rfl⟩ := ZMod.intCast_surjective ρ
  let α : ℕ → ℤ := fun m => con 0 0 1 m
  let β : ℕ → ℤ := fun m => con V S 0 m
  have hcon : ∀ y m, con V S y m = α m * y + β m := by
    intro y m
    rcases m with _ | _ | _ | _ | m <;> simp only [α, β, con] <;> ring
  let I : Finset (ℤ × ℤ) := (range 5 ×ˢ X).image (fun p => (α p.1, β p.1 - p.2)) ∪
    (range 5 ×ˢ range 5).image fun p => if p.1 = p.2 then (1, 0) else (α p.1 - α p.2, β p.1 - β p.2)
  let C := Anchor.gridIn (S / 3) ((2 * S + 2) / 3) L ρ
  have hC : 25 * n + 26 ≤ C.card := by
    refine Anchor.card_gridIn_ge hL' _ ?_
    have e1 : 3 * ((2 * S + 2) / 3 - S / 3) ≥ S := by omega
    push_cast
    nlinarith
  have hI : I.card < C.card := by
    have e1 : I.card ≤ 5 * X.card + 25 :=
      (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp))
        (card_image_le.trans (by simp)))
    omega
  obtain ⟨Y, hYC, hY⟩ := exists_avoid C I Prod.fst Prod.snd (by
    intro p hp
    rcases mem_union.1 hp with hp | hp <;> obtain ⟨⟨m, m'⟩, hm, rfl⟩ := mem_image.1 hp
    · left
      have hm := mem_range.1 (mem_product.1 hm).1
      simp only at hm ⊢
      interval_cases m <;> simp [α, con]
    · obtain ⟨h5, h5'⟩ := mem_product.1 hm
      simp only [mem_range] at h5 h5' ⊢
      split_ifs with hmm
      · simp
      · simp only [α, β]
        interval_cases m <;> interval_cases m' <;> simp only [con] <;> omega) hI
  obtain ⟨hlo, hhi, hdvd⟩ := Anchor.mem_gridIn hL' hYC
  have hYρ : (Y : ZMod L) = ρ := by
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
  refine ⟨Y, by omega, by omega, fun m hm => ?_, fun m hm hmX => ?_, fun m hm m' hm' he => ?_⟩
  · interval_cases m <;> simp only [con] <;> push_cast <;> rw [hYρ] <;> assumption
  · refine hY (α m, β m - con V S Y m) (mem_union_left _ (mem_image.2
      ⟨(m, con V S Y m), mem_product.2 ⟨mem_range.2 hm, hmX⟩, rfl⟩)) ?_
    show α m * Y + (β m - con V S Y m) = 0
    rw [hcon]; ring
  · by_contra hne
    refine hY (α m - α m', β m - β m') (mem_union_right _ (mem_image.2
      ⟨(m, m'), mem_product.2 ⟨mem_range.2 hm, mem_range.2 hm'⟩, if_neg hne⟩)) ?_
    show (α m - α m') * Y + (β m - β m') = 0
    rw [hcon, hcon] at he
    linear_combination he

/-- Finitely many connections, chosen one after the other: all interior labels are distinct. -/
theorem exists_conns {ι : Type*} [DecidableEq ι] {L : ℕ} (hL : 0 < L) (R : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (V S : ι → ℤ) (N : ℕ) (s : Finset ι) (hs : s.card ≤ N)
    (h : ∀ k ∈ s, 0 < V k ∧ (L : ℤ) * (100 * (N + 2)) ≤ S k) :
    ∃ Y : ι → ℤ, (∀ k ∈ s, S k < 3 * Y k ∧ 3 * Y k < 2 * S k ∧
        ∀ m < 5, ((con (V k) (S k) (Y k) m : ℤ) : ZMod L) ∈ R) ∧
      ∀ k ∈ s, ∀ m < 5, ∀ k' ∈ s, ∀ m' < 5,
        con (V k) (S k) (Y k) m = con (V k') (S k') (Y k') m' → k = k' ∧ m = m' := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert k₀ s hk₀ ih =>
    rw [card_insert_of_not_mem hk₀] at hs
    obtain ⟨Y, h1, h2⟩ := ih (by omega) fun k hk => h k (mem_insert_of_mem hk)
    obtain ⟨hV, hS⟩ := h k₀ (mem_insert_self _ _)
    obtain ⟨y, a1, a2, a3, a4, a5⟩ := exists_conn hL R hR hV N
      ((s ×ˢ range 5).image fun p => con (V p.1) (S p.1) (Y p.1) p.2)
      (card_image_le.trans (by rw [card_product, card_range]; omega)) hS
    have hold : ∀ k ∈ s, Function.update Y k₀ y k = Y k := fun k hk =>
      Function.update_of_ne (ne_of_mem_of_not_mem hk hk₀) _ _
    have hnew : ∀ k ∈ s, ∀ m < 5, ∀ m' < 5, con (V k₀) (S k₀) y m ≠ con (V k) (S k) (Y k) m' :=
      fun k hk m hm m' hm' he => a4 m hm
        (mem_image.2 ⟨(k, m'), mem_product.2 ⟨hk, mem_range.2 hm'⟩, he.symm⟩)
    refine ⟨Function.update Y k₀ y, fun k hk => ?_, fun k hk m hm k' hk' m' hm' he => ?_⟩
    · rcases mem_insert.1 hk with e | hs
      · subst e; rw [Function.update_self]; exact ⟨a1, a2, a3⟩
      · rw [hold k hs]; exact h1 k hs
    · rcases mem_insert.1 hk with e | hs <;> rcases mem_insert.1 hk' with e' | hs'
      · rw [e, e', Function.update_self] at he; exact ⟨e.trans e'.symm, a5 m hm m' hm' he⟩
      · rw [e, Function.update_self, hold k' hs'] at he
        exact absurd he (hnew k' hs' m hm m' hm')
      · rw [e', Function.update_self, hold k hs] at he
        exact absurd he.symm (hnew k hs m' hm' m hm)
      · rw [hold k hs, hold k' hs'] at he; exact h2 k hs m hm k' hs' m' hm' he

/-- `connect6` along a path `x` read at positions `0, …, 6`. -/
theorem con_lengths {V S Y : ℤ} (hV : 0 < V) (h1 : S < 3 * Y) (h2 : 3 * Y < 2 * S) (x : ℕ → ℤ)
    (h0 : x 0 = V + 2 * S) (h : ∀ m < 5, x (m + 1) = con V S Y m) (h6 : x 6 = V) :
    ((Multiset.range 6).map fun k => |x (k + 1) - x k|) =
      (Multiset.range 5).map (con V S Y) + {V} := by
  have := connect6 rfl hV h1 h2
  have e1 := h 0 (by omega)
  have e2 := h 1 (by omega)
  have e3 := h 2 (by omega)
  have e4 := h 3 (by omega)
  have e5 := h 4 (by omega)
  simp only [zero_add, Nat.reduceAdd, con] at e1 e2 e3 e4 e5
  simp only [Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero,
    zero_add, Nat.reduceAdd, h0, e1, e2, e3, e4, e5, h6, con]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at this ⊢
  calc _ = _ := by abel
    _ = _ := this
    _ = _ := by abel

/-- Labels of a connection lie strictly between `0` and its upper end. -/
theorem con_bounds {V S Y : ℤ} (hV : 0 < V) (h1 : S < 3 * Y) (h2 : 3 * Y < 2 * S) {m : ℕ}
    (hm : m < 5) : 0 < con V S Y m ∧ con V S Y m < V + 2 * S := by
  interval_cases m <;> simp only [con] <;> omega

/-- A section: connection to `A`, indexed path `q`, cap `B`, connection to `c`. -/
def sec (w : ℕ) (U A B c S Y S' Y' : ℤ) (q : ℕ → ℤ) (p : ℕ) : ℤ :=
  if p = 0 then U else if p < 6 then con A S Y (p - 1) else if p = 6 then A
  else if p < 2 * w + 7 then q (p - 7) else if p = 2 * w + 7 then B
  else if p < 2 * w + 13 then con c S' Y' (p - (2 * w + 8)) else c

section
variable {w : ℕ} {U A B c S Y S' Y' : ℤ} {q : ℕ → ℤ}

theorem sec_zero : sec w U A B c S Y S' Y' q 0 = U := rfl

theorem sec_con {m : ℕ} (hm : m < 5) : sec w U A B c S Y S' Y' q (m + 1) = con A S Y m := by
  unfold sec
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

theorem sec_A : sec w U A B c S Y S' Y' q 6 = A := rfl

theorem sec_mid {t : ℕ} (ht : t < 2 * w) : sec w U A B c S Y S' Y' q (7 + t) = q t := by
  unfold sec
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left]

theorem sec_B : sec w U A B c S Y S' Y' q (2 * w + 7) = B := by
  unfold sec
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem sec_con' {m : ℕ} (hm : m < 5) :
    sec w U A B c S Y S' Y' q (2 * w + 8 + m) = con c S' Y' m := by
  unfold sec
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem sec_c : sec w U A B c S Y S' Y' q (2 * w + 13) = c := by
  unfold sec
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

end

/-- Balance of one section. -/
theorem sec_balance {w j : ℕ} {M a U A B c S Y S' Y' : ℤ} {v : ℕ → ℕ} (hv : BoundedSkeleton.IsEO w 0 j v)
    (hj : j < w) (ha : 0 < a) (haM : a < M) (hA : A = (w + 2 * j) * M + 2 * a)
    (hB : B = (w + j) * M + a) (hU : U = A + 2 * S) (hBc : B = c + 2 * S') (hA0 : 0 < A)
    (hc0 : 0 < c) (h1 : S < 3 * Y) (h2 : 3 * Y < 2 * S) (h1' : S' < 3 * Y') (h2' : 3 * Y' < 2 * S')
    (x : ℕ → ℤ) (hx : x = sec w U A B c S Y S' Y' (ipath w M a v)) :
    ((Multiset.range (2 * w + 13)).map fun k => |x (k + 1) - x k|) + cls w M a =
      ((Multiset.range (2 * w + 12)).map fun k => x (k + 1)) + {c} + cls w M (2 * a) := by
  have hsplit : ∀ (f : ℕ → ℤ) n m, (Multiset.range (n + m)).map f =
      (Multiset.range n).map f + (Multiset.range m).map fun k => f (n + k) := fun f n m => by
    rw [Multiset.range_add, Multiset.map_add, Multiset.map_map]; rfl
  have hone : ∀ f : ℕ → ℤ, (Multiset.range 1).map f = {f 0} := fun f => rfl
  have xmid : ∀ t < 2 * w, x (7 + t) = ipath w M a v t := fun t ht => by rw [hx, sec_mid ht]
  have xA : x 6 = A := by rw [hx, sec_A]
  have xB : x (2 * w + 7) = B := by rw [hx, sec_B]
  have xc : x (2 * w + 13) = c := by rw [hx, sec_c]
  -- lengths
  have l1 := con_lengths hA0 h1 h2 x (by rw [hx, sec_zero, hU])
    (fun m hm => by rw [hx, sec_con hm]) xA
  have l2 := con_lengths hc0 h1' h2' (fun k => x (2 * w + 7 + k)) (by simp only [add_zero, xB, hBc])
    (fun m hm => by
      simp only
      rw [show 2 * w + 7 + (m + 1) = 2 * w + 8 + m by omega, hx, sec_con' hm]) xc
  have l3 := ipath_lengths hv hj ha (ha.trans haM)
  rw [← hA, ← hB] at l3
  have L : ((Multiset.range (2 * w + 13)).map fun k => |x (k + 1) - x k|) =
      ((Multiset.range 5).map (con A S Y) + {A}) + ({|ipath w M a v 0 - A|} +
        (((Multiset.range (2 * w - 1)).map fun k => |ipath w M a v (k + 1) - ipath w M a v k|) +
          ({|B - ipath w M a v (2 * w - 1)|} + ((Multiset.range 5).map (con c S' Y') + {c})))) := by
    rw [show 2 * w + 13 = 6 + (1 + ((2 * w - 1) + (1 + 6))) by omega, hsplit, hsplit, hsplit, hsplit,
      hone, hone, l1, ← l2]
    congr 2
    · have := xmid 0 (by omega)
      simp only [add_zero, Nat.reduceAdd] at this ⊢
      rw [xA, this]
    · congr 1
      · refine Multiset.map_congr rfl fun k hk => ?_
        have hk := Multiset.mem_range.1 hk
        rw [← xmid k (by omega), ← xmid (k + 1) (by omega)]
        congr 3 <;> omega
      · congr 1
        · rw [← xmid (2 * w - 1) (by omega), ← xB]
          congr 4 <;> omega
        · refine Multiset.map_congr rfl fun k _ => ?_
          congr 3 <;> omega
  -- ranks
  have R : ((Multiset.range (2 * w + 12)).map fun k => x (k + 1)) =
      (Multiset.range 5).map (con A S Y) + ({A} + (cls w M a + ({B} +
        (Multiset.range 5).map (con c S' Y')))) := by
    rw [show 2 * w + 12 = 5 + (1 + (2 * w + (1 + 5))) by omega, hsplit, hsplit, hsplit, hsplit,
      hone, hone, ← ipath_ranks hv ha haM]
    congr 1
    · exact Multiset.map_congr rfl fun k hk => by rw [hx, sec_con (Multiset.mem_range.1 hk)]
    · congr 1
      · simp only [add_zero, Nat.reduceAdd, xA]
      · congr 1
        · refine Multiset.map_congr rfl fun k hk => ?_
          rw [← xmid k (Multiset.mem_range.1 hk)]
          congr 1; omega
        · congr 1
          · rw [← xB]; congr 2; omega
          · refine Multiset.map_congr rfl fun k hk => ?_
            rw [← sec_con' (w := w) (U := U) (A := A) (B := B) (S := S) (Y := Y)
              (q := ipath w M a v) (Multiset.mem_range.1 hk), ← hx]
            congr 1; omega
  rw [L, R]
  simp only [← Multiset.singleton_add] at l3
  calc _ = (Multiset.range 5).map (con A S Y) + {A} + (Multiset.range 5).map (con c S' Y') + {c} +
        cls w M a + ({|ipath w M a v 0 - A|} + ({|B - ipath w M a v (2 * w - 1)|} +
          (Multiset.range (2 * w - 1)).map fun k => |ipath w M a v (k + 1) - ipath w M a v k|)) := by
        abel
    _ = _ := by rw [l3]; abel

section
variable {w j j' : ℕ} {M a a' : ℤ} {v v' : ℕ → ℕ}

theorem ipath_bounds (h : BoundedSkeleton.IsEO w 0 j v) (ha : 0 < a) (haM : a < M) {k : ℕ} (hk : k < 2 * w) :
    0 < ipath w M a v k ∧ ipath w M a v k < w * M := by
  have hb : v k < w := by
    have := h.bound (Nat.zero_le 1) (k := k) (by omega)
    split_ifs at this <;> omega
  have hb' : (v k : ℤ) + 1 ≤ w := by exact_mod_cast hb
  have h0 : (0 : ℤ) ≤ v k := by positivity
  unfold ipath
  split_ifs <;> constructor <;> nlinarith

/-- Indexed labels determine the residue `a`. -/
theorem ipath_res (ha : 0 < a) (haM : 2 * a < M) (ha' : 0 < a') (haM' : 2 * a' < M) {k k' : ℕ}
    (he : ipath w M a v k = ipath w M a' v' k') : a = a' := by
  have key : ∀ t e : ℤ, t * M = e → |e| < M → e = 0 := fun t e h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd ⟨t, by rw [← h1, mul_comm]⟩ h2
  unfold ipath at he
  split_ifs at he
  · have := key ((v k : ℤ) - v' k') (a' - a) (by linarith) (by rw [abs_lt]; omega)
    omega
  · have := key ((w : ℤ) - v' k' - v k) (a' + a) (by linarith) (by rw [abs_lt]; omega)
    omega
  · have := key ((w : ℤ) - v k - v' k') (a' + a) (by linarith) (by rw [abs_lt]; omega)
    omega
  · have := key ((v k : ℤ) - v' k') (a' - a) (by linarith) (by rw [abs_lt]; omega)
    omega

theorem ipath_inj (h : BoundedSkeleton.IsEO w 0 j v) (ha : 0 < a) (haM : 2 * a < M) {k k' : ℕ}
    (hk : k < 2 * w) (hk' : k' < 2 * w) (he : ipath w M a v k = ipath w M a v k') : k = k' := by
  have hnd : (cls w M a).Nodup := by
    refine Multiset.Nodup.map_on (fun s _ s' _ hs => ?_) (Multiset.nodup_range _)
    rcases abs_eq_abs.1 hs with hs | hs
    · have h1 : ((s : ℤ) - w) * M = (s' - w) * M := by linarith
      have := mul_right_cancel₀ (by omega : M ≠ 0) h1
      omega
    · have := Int.eq_zero_of_abs_lt_dvd (m := M) (x := 2 * a)
        ⟨2 * w - s - s', by linarith⟩ (by rw [abs_lt]; omega)
      omega
  rw [← ipath_ranks h ha (by omega)] at hnd
  exact Multiset.inj_on_of_nodup_map hnd k (Multiset.mem_range.2 hk) k' (Multiset.mem_range.2 hk') he

end

/-- Positions of the ranks of the section with index `a`: below `w M`, or one of two caps. -/
def Occ (w M : ℕ) (a : ℕ) (y : ℤ) : Prop :=
  y < w * M ∨ (a % 2 = 1 ∧ (y = (w + 2) * M + 2 * a ∨ y = (w + 1) * M + a)) ∨ (a % 2 = 0 ∧ (y = (w + 8) * M + 2 * a ∨ y = (w + 4) * M + a))

theorem section_labels {L M w r : ℕ} (hL : 0 < L) (hLM : L ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w)
    (R Z : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hRZ : Disjoint R Z) (hZ2 : ∀ z ∈ Z, 2 * z ∈ Z) (hZn : ∀ z ∈ Z, -z ∈ Z)
    (a : ℕ → ℕ) (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod L) ∈ Z)
    (hinj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (U c : ℕ → ℤ) (hU2 : ∀ i < r, Even (U i)) (hc2 : ∀ i < r, Even (c i)) (hc0 : ∀ i < r, 0 < c i)
    (g : ℤ) (hg : (L : ℤ) * (400 * (r + 1)) ≤ g)
    (hU : ∀ i < r, ((w : ℤ) + 9) * M + g ≤ U i) (hc : ∀ i < r, c i + g ≤ ((w : ℤ) + 1) * M) :
    ∃ x : ℕ → ℕ → ℤ, (∀ i < r, x i 0 = U i ∧ x i (2 * w + 13) = c i) ∧
      -- interior labels: positive, below `U i`, distinct, with controlled residues
      (∀ i < r, ∀ k < 2 * w + 12, 0 < x i (k + 1) ∧ x i (k + 1) < U i) ∧
      (∀ i < r, ∀ k < 2 * w + 12, ∀ i' < r, ∀ k' < 2 * w + 12,
        x i (k + 1) = x i' (k' + 1) → i = i' ∧ k = k') ∧
      (∀ i < r, ∀ k < 2 * w + 12,
        ((x i (k + 1) : ℤ) : ZMod L) ∈ if 5 ≤ k ∧ k < 2 * w + 7 then Z else R) ∧
      -- balance of each section
      (∀ i < r, ((Multiset.range (2 * w + 13)).map fun k => |x i (k + 1) - x i k|) + cls w M (a i) =
        ((Multiset.range (2 * w + 12)).map fun k => x i (k + 1)) + {c i} + cls w M (2 * (a i : ℤ))) ∧
      ∀ i < r, ∀ k < 2 * w + 12, 5 ≤ k → k < 2 * w + 7 → Occ w M (a i) (x i (k + 1)) := by
  let j : ℕ → ℕ := fun i => if a i % 2 = 1 then 1 else 4
  have hj : ∀ i, j i < w := fun i => by simp only [j]; split_ifs <;> omega
  choose v hv using fun i => BoundedSkeleton.exists_isEO w 0 (j i) (Nat.zero_le 1) (hj i) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ i, A i = (w + 2 * j i) * M + 2 * a i := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℤ, ∀ i, B i = (w + j i) * M + a i := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = w * M := ⟨_, rfl⟩
  have hW2 : ∃ e, W = 2 * e := by
    obtain ⟨e, he⟩ := hw
    exact ⟨e * M, by rw [hW, he]; push_cast; ring⟩
  have hM2 : ∃ e : ℤ, (M : ℤ) = 2 * e + 1 := by
    obtain ⟨e, he⟩ := hM
    exact ⟨e, by rw [he]; push_cast; ring⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg
  -- the two bands of caps
  have hband : ∀ i, (a i % 2 = 1 ∧ A i = W + 2 * M + 2 * a i ∧ B i = W + M + a i) ∨
      (a i % 2 = 0 ∧ A i = W + 8 * M + 2 * a i ∧ B i = W + 4 * M + a i) := fun i => by
    rcases Nat.mod_two_eq_zero_or_one (a i) with h | h
    · refine Or.inr ⟨h, ?_, ?_⟩ <;> simp only [hA, hB, hW, j, h] <;> norm_num <;> ring
    · refine Or.inl ⟨h, ?_, ?_⟩ <;> simp only [hA, hB, hW, j, h] <;> norm_num <;> ring
  have ha' : ∀ i < r, (0 : ℤ) < a i ∧ 2 * (a i : ℤ) < M := fun i hi => by have := ha i hi; omega
  have hU' : ∀ i < r, W + 9 * M + g ≤ U i := fun i hi => by have := hU i hi; rw [hW]; linarith
  have hc' : ∀ i < r, c i + g ≤ W + M := fun i hi => by have := hc i hi; rw [hW]; linarith
  -- half gaps
  have hSA : ∀ i < r, ∃ S, U i = A i + 2 * S ∧ g ≤ 2 * S := fun i hi => by
    refine ⟨(U i - A i) / 2, ?_⟩
    have := hU' i hi; have := ha' i hi; have := (hU2 i hi).two_dvd
    rcases hband i with h | h <;> omega
  have hSB : ∀ i < r, ∃ S, B i = c i + 2 * S ∧ g ≤ 2 * S := fun i hi => by
    refine ⟨(B i - c i) / 2, ?_⟩
    have := hc' i hi; have := ha' i hi; have := (hc2 i hi).two_dvd
    rcases hband i with h | h <;> omega
  choose! S hS using hSA
  choose! S' hS' using hSB
  obtain ⟨Y, hY, hYi⟩ := exists_conns hL R hR
    (fun p : ℕ × Bool => cond p.2 (A p.1) (c p.1)) (fun p => cond p.2 (S p.1) (S' p.1)) (2 * r)
    (range r ×ˢ univ) (by simp [mul_comm]) (by
      rintro ⟨i, b⟩ hp
      have hi := mem_range.1 (mem_product.1 hp).1
      have := hS i hi; have := hS' i hi; have := hc0 i hi; have := ha' i hi
      push_cast
      cases b
      · exact ⟨hc0 i hi, by simp only [cond]; linarith⟩
      · exact ⟨by simp only [cond]; rcases hband i with h | h <;> omega, by simp only [cond]; linarith⟩)
  have hmem : ∀ i < r, ∀ b, (i, b) ∈ range r ×ˢ (univ : Finset Bool) := fun i hi b =>
    mem_product.2 ⟨mem_range.2 hi, mem_univ _⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ → ℤ, ∀ i, x i = sec w (U i) (A i) (B i) (c i) (S i) (Y (i, true))
    (S' i) (Y (i, false)) (ipath w M (a i) (v i)) := ⟨_, fun _ => rfl⟩
  have hY1 := fun i hi => hY (i, true) (hmem i hi _)
  have hY2 := fun i hi => hY (i, false) (hmem i hi _)
  simp only [cond] at hY1 hY2
  -- the five kinds of positions
  have hpos : ∀ k < 2 * w + 12, k < 5 ∨ k = 5 ∨ (∃ t < 2 * w, k = 6 + t) ∨ k = 2 * w + 6 ∨
      ∃ m < 5, k = 2 * w + 7 + m := fun k hk => by
    by_cases h1 : k < 6
    · omega
    by_cases h2 : k < 2 * w + 6
    · exact Or.inr (Or.inr (Or.inl ⟨k - 6, by omega, by omega⟩))
    by_cases h3 : k = 2 * w + 6
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k - (2 * w + 7), by omega, by omega⟩)))
  have x1 : ∀ i, ∀ m < 5, x i (m + 1) = con (A i) (S i) (Y (i, true)) m := fun i m hm => by
    rw [hx, sec_con hm]
  have x2 : ∀ i, x i (5 + 1) = A i := fun i => by rw [hx, sec_A]
  have x3 : ∀ i, ∀ t < 2 * w, x i (6 + t + 1) = ipath w M (a i) (v i) t := fun i t ht => by
    rw [hx, show 6 + t + 1 = 7 + t by omega, sec_mid ht]
  have x4 : ∀ i, x i (2 * w + 6 + 1) = B i := fun i => by rw [hx, sec_B]
  have x5 : ∀ i, ∀ m < 5, x i (2 * w + 7 + m + 1) = con (c i) (S' i) (Y (i, false)) m :=
    fun i m hm => by rw [hx, show 2 * w + 7 + m + 1 = 2 * w + 8 + m by omega, sec_con' hm]
  have hM0 : ((M : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 hLM
  have hres : ∀ i < r, ∀ k < 2 * w + 12,
      ((x i (k + 1) : ℤ) : ZMod L) ∈ if 5 ≤ k ∧ k < 2 * w + 7 then Z else R := by
    intro i hi k hk
    have haZ := (ha i hi).2.2
    rcases hpos k hk with h | rfl | ⟨t, ht, rfl⟩ | rfl | ⟨m, hm, rfl⟩
    · rw [if_neg (by omega), x1 i k h]; exact (hY1 i hi).2.2 k h
    · rw [if_pos (by omega), x2, hA, Int.cast_add, Int.cast_mul, hM0]
      simpa using hZ2 _ haZ
    · rw [if_pos (by omega), x3 i t ht]
      unfold ipath
      split_ifs
      · rw [Int.cast_add, Int.cast_mul, hM0]; simpa using haZ
      · rw [Int.cast_sub, Int.cast_mul, hM0]; simpa using hZn _ haZ
    · rw [if_pos (by omega), x4, hB, Int.cast_add, Int.cast_mul, hM0]
      simpa using haZ
    · rw [if_neg (by omega), x5 i m hm]; exact (hY2 i hi).2.2 m hm
  have hip : ∀ i < r, ∀ t < 2 * w, 0 < ipath w M (a i) (v i) t ∧ ipath w M (a i) (v i) t < W :=
    fun i hi t ht => by
      have := ha' i hi
      rw [hW]; exact ipath_bounds (hv i) this.1 (by omega) ht
  refine ⟨x, fun i hi => ⟨by rw [hx, sec_zero], by rw [hx, sec_c]⟩, fun i hi k hk => ?_,
    fun i hi k hk i' hi' k' hk' he => ?_, hres, fun i hi => ?_, fun i hi k hk h5 h6 => ?_⟩
  · have b1 := hU' i hi; have b2 := ha' i hi; have b3 := hc' i hi; have b4 := hc0 i hi
    have b5 := hS i hi; have b6 := hS' i hi
    have hA0 : 0 < A i := by rcases hband i with h | h <;> omega
    have hBU : B i < U i := by rcases hband i with h | h <;> omega
    rcases hpos k hk with h | rfl | ⟨t, ht, rfl⟩ | rfl | ⟨m, hm, rfl⟩
    · rw [x1 i k h, b5.1]; exact con_bounds hA0 (hY1 i hi).1 (hY1 i hi).2.1 h
    · rw [x2]; omega
    · rw [x3 i t ht]; have := hip i hi t ht; omega
    · rw [x4]; omega
    · rw [x5 i m hm]
      have := con_bounds b4 (hY2 i hi).1 (hY2 i hi).2.1 hm
      omega
  · have e1 := hres i hi k hk
    have e2 := hres i' hi' k' hk'
    rw [he] at e1
    have b1 := ha' i hi; have b2 := ha' i' hi'
    have hcap := hband i; have hcap' := hband i'
    have hdis : ∀ {z}, z ∈ R → z ∈ Z → False := fun h1 h2 => disjoint_left.1 hRZ h1 h2
    have hcase : (5 ≤ k ∧ k < 2 * w + 7) ↔ (5 ≤ k' ∧ k' < 2 * w + 7) := by
      constructor <;> intro h <;> by_contra h'
      · rw [if_pos h] at e1; rw [if_neg h'] at e2; exact hdis e2 e1
      · rw [if_pos h] at e2; rw [if_neg h'] at e1; exact hdis e1 e2
    rcases hpos k hk with h | rfl | ⟨t, ht, rfl⟩ | rfl | ⟨m, hm, rfl⟩ <;>
      rcases hpos k' hk' with h' | rfl | ⟨t', ht', rfl⟩ | rfl | ⟨m', hm', rfl⟩ <;>
      first | (exfalso; omega) | skip
    · rw [x1 i k h, x1 i' k' h'] at he
      have := hYi (i, true) (hmem i hi _) k h (i', true) (hmem i' hi' _) k' h' he
      simpa using this
    · rw [x1 i k h, x5 i' m' hm'] at he
      have := hYi (i, true) (hmem i hi _) k h (i', false) (hmem i' hi' _) m' hm' he
      simp at this
    · rw [x2, x2] at he
      exact ⟨hinj i hi i' hi' (by omega), rfl⟩
    · rw [x2, x3 i' t' ht'] at he
      have := hip i' hi' t' ht'; omega
    · rw [x2, x4] at he; omega
    · rw [x3 i t ht, x2] at he
      have := hip i hi t ht; omega
    · rw [x3 i t ht, x3 i' t' ht'] at he
      have := ipath_res b1.1 b1.2 b2.1 b2.2 he
      obtain rfl := hinj i hi i' hi' (by exact_mod_cast this)
      exact ⟨rfl, by rw [ipath_inj (hv i) b1.1 b1.2 ht ht' he]⟩
    · rw [x3 i t ht, x4] at he
      have := hip i hi t ht; omega
    · rw [x4, x2] at he; omega
    · rw [x4, x3 i' t' ht'] at he
      have := hip i' hi' t' ht'; omega
    · rw [x4, x4] at he
      exact ⟨hinj i hi i' hi' (by omega), rfl⟩
    · rw [x5 i m hm, x1 i' k' h'] at he
      have := hYi (i, false) (hmem i hi _) m hm (i', true) (hmem i' hi' _) k' h' he
      simp at this
    · rw [x5 i m hm, x5 i' m' hm'] at he
      have := hYi (i, false) (hmem i hi _) m hm (i', false) (hmem i' hi' _) m' hm' he
      simpa using this
  · have b := ha' i hi
    obtain ⟨y1, y2, -⟩ := hY1 i hi
    obtain ⟨y1', y2', -⟩ := hY2 i hi
    exact sec_balance (hv i) (hj i) b.1 (by omega) (hA i) (hB i) (hS i hi).1 (hS' i hi).1
      (by rcases hband i with h | h <;> omega) (hc0 i hi) y1 y2 y1' y2' (x i) (hx i)
  · rcases hpos k hk with h | rfl | ⟨t, ht, rfl⟩ | rfl | ⟨m, hm, rfl⟩
    · omega
    · rw [x2]
      rcases hband i with ⟨h, h1, -⟩ | ⟨h, h1, -⟩
      · exact Or.inr (Or.inl ⟨h, Or.inl (by rw [h1, hW]; ring)⟩)
      · exact Or.inr (Or.inr ⟨h, Or.inl (by rw [h1, hW]; ring)⟩)
    · rw [x3 i t ht]; exact Or.inl (hW ▸ (hip i hi t ht).2)
    · rw [x4]
      rcases hband i with ⟨h, -, h1⟩ | ⟨h, -, h1⟩
      · exact Or.inr (Or.inl ⟨h, Or.inr (by rw [h1, hW]; ring)⟩)
      · exact Or.inr (Or.inr ⟨h, Or.inr (by rw [h1, hW]; ring)⟩)
    · omega

end LargeTrees.ManyLeaves
