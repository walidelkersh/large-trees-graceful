import LargeTrees.LongChains.Ports.Word

/-!
# Classes 3/4: from band coordinates to labels (Younso, `automatic_midpoint_ports.tex` §3)

`Word.labels`: for `n = H D + 2e`, `D = 2W+1`, the packets of a word are label lists that partition `[0, n)`; packet `j` runs from
`port j (p j)` to `port j (q j)`, `port j x = D g + e + W/2 + x` with `g` the rank of depth `j`; their consecutive differences together with
`D, 2D, …, (H-1)D` are exactly `1, …, n-1`; the lengths of the lists are prescribed by the flow (`net`).
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

/-- Consecutive absolute differences of a list of labels. -/
def dl : List ℤ → Multiset ℤ
  | a :: b :: l => {|a - b|} + dl (b :: l)
  | _ => 0

/-- Coordinates of depth `j` in the coordinates of depth `0`. -/
def kap (W e : ℤ) : ℕ → BV → BV
  | 0 => id
  | j + 1 => kap W e j ∘ tau (wdt W e j)

/-- Offsets of the majority and minority bands of depth `j`. -/
def off (W e : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | j + 1 => ((off W e j).2 + wdt W e j, (off W e j).1 + wdt W e j + 1)

def orig (W e : ℤ) (j : ℕ) : ℤ := (off W e j).1 + (off W e j).2

theorem orig_succ (W e : ℤ) (j : ℕ) : orig W e (j+1) = orig W e j + (2*wdt W e j + 1) := by simp only [orig, off]; ring

theorem mv_kap (W e : ℤ) : ∀ j, Mv (kap W e j) (orig W e j)
  | 0 => fun a b => ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, by simp [kap, orig, off]⟩⟩
  | j + 1 => by
    have := (mv_tau (wdt W e j)).comp (mv_kap W e j)
    rw [orig_succ, add_comm (orig W e j)]; exact this

theorem kap_eq (W e : ℤ) : ∀ (j : ℕ) (t : Bool) (i : ℤ), kap W e j (t, i) = (if j % 2 = 0 then t else !t, i + if t = true then (off W e j).1 else (off W e j).2)
  | 0, t, i => by cases t <;> simp [kap, off]
  | j + 1, t, i => by
    rw [kap, Function.comp, tau]
    simp only
    rw [kap_eq W e j]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have h' : (j+1) % 2 = 1 := by omega
      cases t <;> simp [h, h', off] <;> ring
    · have h' : (j+1) % 2 = 0 := by omega
      cases t <;> simp [h, h', off] <;> ring

theorem off_odd (W e : ℤ) : ∀ g : ℕ, off W e (2*g+1) = (g*(2*W+1) + W + e, g*(2*W+1) + W + 1 + e)
  | 0 => by simp [off, wdt]; ring
  | g + 1 => by
    have h := off_odd W e g
    rw [show 2*(g+1)+1 = 2*g+1+1+1 by ring, off, off, h]
    simp only [wdt, Nat.succ_ne_zero, if_false, add_zero, Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem off_even (W e : ℤ) (g : ℕ) : off W e (2*g+2) = ((g+1)*(2*W+1) + e, (g+1)*(2*W+1) + e) := by
  rw [show 2*g+2 = 2*g+1+1 by ring, off, off_odd]
  simp only [wdt, Nat.succ_ne_zero, if_false, add_zero, Prod.mk.injEq]
  constructor <;> ring

theorem orig_eq (W e : ℤ) {j : ℕ} (hj : j ≠ 0) : orig W e j = j*(2*W+1) + 2*e := by
  obtain ⟨g, h | h⟩ := Nat.even_or_odd' j
  · obtain ⟨k, rfl⟩ : ∃ k, g = k+1 := ⟨g-1, by omega⟩
    subst h
    rw [show 2*(k+1) = 2*k+2 by ring, orig, off_even]; push_cast; ring
  · subst h; rw [orig, off_odd]; push_cast; ring

/-- Label of a global position: majority side of depth `0` from below, the other side from above. -/
def lam (n : ℤ) (x : BV) : ℤ := if x.1 = true then x.2 else n - 1 - x.2

theorem dl_lam (n : ℤ) : ∀ p : List BV, (∀ x ∈ xs p, x ≤ n - 1) → dl (p.map (lam n)) = (xs p).map (n - 1 - ·) + ds p
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    rw [xs_cc] at h
    have ih := dl_lam n (b :: l) fun x hx => h x (mem_add.2 (.inr hx))
    rw [List.map_cons, List.map_cons, dl, ← List.map_cons, ih, xs_cc, ds_cc, Multiset.map_add]
    have h1 : ({|lam n a - lam n b|} : Multiset ℤ) = (lk a b).map (n - 1 - ·) + ld a b := by
      obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
      have h2 : s ≠ t → x + y ≤ n - 1 := fun hst => h _ (mem_add.2 (.inl (by simp [lk, hst])))
      cases s <;> cases t <;> simp [lk, ld, lam]
      · rw [abs_sub_comm]
      · rw [abs_of_nonneg (by have := h2 (by simp); omega)]; ring
      · rw [abs_of_nonpos (by have := h2 (by simp); omega)]; ring
    rw [h1]; abel

/-- Telescoping of transfers. -/
theorem telescope {α : Type} {M B u v : ℕ → Multiset α} (hu : u 0 = 0) (hv : v 0 = 0) : ∀ H : ℕ, (∀ j < H, M j + v j + u (j+1) = B j + u j + v (j+1)) →
    ∑ j ∈ Finset.range H, M j + u H = ∑ j ∈ Finset.range H, B j + v H
  | 0, _ => by simp [hu, hv]
  | H + 1, h => by
    have h1 := telescope hu hv H fun j hj => h j (by omega)
    have h2 := h H (by omega)
    refine add_left_cancel (a := u H + v H) ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    calc _ = (∑ j ∈ Finset.range H, M j + u H) + (M H + v H + u (H+1)) := by abel
      _ = _ := by rw [h1, h2]; abel

theorem map_kap_sd (W e : ℤ) (j : ℕ) (t : Bool) (a b : ℤ) : (sd t a b).map (kap W e j) =
    sd (if j % 2 = 0 then t else !t) (a + if t = true then (off W e j).1 else (off W e j).2) (b + if t = true then (off W e j).1 else (off W e j).2) := by
  obtain ⟨c, hc⟩ : ∃ c, c = if t = true then (off W e j).1 else (off W e j).2 := ⟨_, rfl⟩
  rw [← hc]
  have h : (Finset.Ico (a+c) (b+c)).val = (Finset.Ico a b).val.map (· + c) := by sum_tac'
  rw [sd, map_map, sd, h, map_map]
  exact map_congr rfl fun x _ => by rw [Function.comp, kap_eq, ← hc]; rfl

theorem off_nonneg {W e : ℤ} (hW : 0 ≤ W) (he : 0 ≤ e) : ∀ j, 0 ≤ (off W e j).1 ∧ 0 ≤ (off W e j).2
  | 0 => by simp [off]
  | j + 1 => by
    have h := off_nonneg hW he j
    have h1 : 0 ≤ wdt W e j := by unfold wdt; split_ifs <;> omega
    simp only [off]; omega

/-- Bands of the first `j` depths in global coordinates. -/
theorem sum_bands {W e : ℤ} (hW : 0 ≤ W) (he : 0 ≤ e) : ∀ j : ℕ, ∑ i ∈ Finset.range j, (sd false 0 (wdt W e i) + sd true 0 (wdt W e i + 1)).map (kap W e i) =
    sd true 0 (if j % 2 = 0 then (off W e j).1 else (off W e j).2) + sd false 0 (if j % 2 = 0 then (off W e j).2 else (off W e j).1)
  | 0 => by simp [off, sd]
  | j + 1 => by
    have h := off_nonneg hW he j
    have h1 : 0 ≤ wdt W e j := by unfold wdt; split_ifs <;> omega
    rw [Finset.sum_range_succ, sum_bands hW he j, Multiset.map_add, map_kap_sd, map_kap_sd]
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
    · have h' : (j+1) % 2 = 1 := by omega
      simp only [h2, h', off, if_true, one_ne_zero, if_false, Bool.false_eq_true, zero_add]
      rw [← sd_add true h.1 (show (off W e j).1 ≤ (off W e j).1 + wdt W e j + 1 by omega), ← sd_add false h.2 (show (off W e j).2 ≤ (off W e j).2 + wdt W e j by omega),
        show wdt W e j + (off W e j).2 = (off W e j).2 + wdt W e j by ring, show wdt W e j + 1 + (off W e j).1 = (off W e j).1 + wdt W e j + 1 by ring]; abel
    · have h' : (j+1) % 2 = 0 := by omega
      simp only [h2, h', off, if_true, one_ne_zero, if_false, Bool.false_eq_true, Bool.not_false, Bool.not_true, zero_add]
      rw [← sd_add false h.1 (show (off W e j).1 ≤ (off W e j).1 + wdt W e j + 1 by omega), ← sd_add true h.2 (show (off W e j).2 ≤ (off W e j).2 + wdt W e j by omega),
        show wdt W e j + (off W e j).2 = (off W e j).2 + wdt W e j by ring, show wdt W e j + 1 + (off W e j).1 = (off W e j).1 + wdt W e j + 1 by ring]; abel

theorem lam_bands {n a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) : (sd true 0 a + sd false 0 b).map (lam n) = (Finset.Ico 0 n).val := by
  have h1 : (sd true 0 a).map (lam n) = (Finset.Ico 0 a).val := by
    rw [sd, map_map]; conv_rhs => rw [← Multiset.map_id (Finset.Ico 0 a).val]
    exact map_congr rfl fun x _ => rfl
  have h2 : (sd false 0 b).map (lam n) = (Finset.Ico a n).val := by
    rw [sd, map_map, show (lam n ∘ fun i => (false, i)) = fun i => (n - 1) - i from rfl]; sum_tac'
  rw [Multiset.map_add, h1, h2, iv_add ha (by omega)]

/-- Sums of all depths, with the skipped values. -/
theorem sum_sums {W e : ℤ} (hW : 0 ≤ W) (he : 0 ≤ e) : ∀ j : ℕ, ∑ i ∈ Finset.range j, ((Finset.Ico 0 (2*wdt W e i)).val.map (· + orig W e i) + {orig W e (i+1) - 1}) = (Finset.Ico 0 (orig W e j)).val ∧ 0 ≤ orig W e j
  | 0 => by simp [orig, off]
  | j + 1 => by
    obtain ⟨h, h0⟩ := sum_sums hW he j
    have h1 : 0 ≤ wdt W e j := by unfold wdt; split_ifs <;> omega
    refine ⟨?_, by rw [orig_succ]; omega⟩
    rw [Finset.sum_range_succ, h, orig_succ]
    clear h
    sum_tac'

/-- Rank of depth `j` in a word of `H` packets. -/
def rk (H j : ℕ) : ℕ := if j % 2 = 0 then j/2 else H - 1 - j/2

/-- Label of the port with coordinate `x` at depth `j`. -/
def port (H : ℕ) (W e : ℤ) (j : ℕ) (x : ℤ) : ℤ := (2*W+1)*rk H j + e + W/2 + x

theorem lam_port {H : ℕ} {W e : ℤ} (hW : (8:ℤ) ∣ W) {j : ℕ} (hj : j < H) (x : ℤ) : lam (orig W e H) (kap W e j (true, ix W e j x)) = port H W e j x := by
  rw [kap_eq, orig_eq W e (by omega : H ≠ 0)]
  simp only [if_true]
  obtain ⟨g, h | h⟩ := Nat.even_or_odd' j
  · have h2 : j % 2 = 0 := by omega
    simp only [h2, if_true, lam, port, rk]
    rw [show j/2 = g by omega]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · obtain rfl : j = 0 := by omega
      simp [ix, off]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, g = k+1 := ⟨g-1, by omega⟩
      have e1 : off W e j = _ := (congrArg (off W e) (show j = 2*k+2 by omega)).trans (off_even W e k)
      rw [e1, ix, if_neg (by omega), h, pow_mul]; push_cast; ring
  · have h2 : j % 2 = 1 := by omega
    simp only [h2, one_ne_zero, if_false, Bool.not_true, lam, port, rk, Bool.false_eq_true]
    have e1 : off W e j = _ := (congrArg (off W e) h).trans (off_odd W e g)
    rw [e1, show j/2 = g by omega, ix, if_neg (by omega), h, pow_succ, pow_mul]
    push_cast [Nat.cast_sub (show g ≤ H - 1 by omega), Nat.cast_sub (show 1 ≤ H by omega)]
    obtain ⟨R, hR⟩ := hW
    have : W/2 = 4*R := by omega
    rw [this, hR]; ring

namespace Word
variable {H : ℕ} {W e b : ℤ} {p q : ℕ → ℤ} {sh : ℕ → Prop} {d φ s : ℕ → ℤ}

/-- **PORTS.** Label lists for all packets of a word. -/
theorem labels (h : Word H W e b p q sh d φ s) : ∃ P : ℕ → List ℤ,
    (∀ j < H, (∃ l, P j = port H W e j (p j) :: l) ∧ (∃ l, P j = l ++ [port H W e j (q j)]) ∧
      ((P j).length : ℤ) = 2*wdt W e j + 1 + net W sh d φ s H j - net W sh d φ s H (j+1)) ∧
    ∑ j ∈ Finset.range H, (P j : Multiset ℤ) = (Finset.Ico 0 (H*(2*W+1) + 2*e)).val ∧
    ∑ j ∈ Finset.range H, dl (P j) + ∑ i ∈ Finset.range (H-1), {((i:ℤ)+1)*(2*W+1)} = (Finset.Ico 1 (H*(2*W+1) + 2*e)).val := by
  have hW := h.hW; have he := h.he; have H1 := h.H1
  obtain ⟨x, a, x0, xH, hn, hp⟩ := h.packets
  obtain ⟨n, hn'⟩ : ∃ n, n = orig W e H := ⟨_, rfl⟩
  have hnn : n = H*(2*W+1) + 2*e := by rw [hn', orig_eq W e (by omega)]
  -- vertices and sums in global coordinates
  have hM : ∑ j ∈ Finset.range H, (a j).1.map (kap W e j) = ∑ j ∈ Finset.range H, (sd false 0 (wdt W e j) + sd true 0 (wdt W e j + 1)).map (kap W e j) := by
    have := telescope (M := fun j => (a j).1.map (kap W e j)) (B := fun j => (sd false 0 (wdt W e j) + sd true 0 (wdt W e j + 1)).map (kap W e j))
      (u := fun j => (x j).vp.map (kap W e j)) (v := fun j => (x j).vm.map (kap W e j)) (by simp [x0]) (by simp [x0]) H fun j hj => by
        have h1 := congrArg (Multiset.map (kap W e j)) (hp j hj).2.1
        simp only [Multiset.map_add, Xfer.left, map_map] at h1 ⊢
        exact h1
    simpa [xH] using this
  have hX : ∑ j ∈ Finset.range H, ((a j).2.1 + (a j).2.2).map (· + orig W e j) = ∑ j ∈ Finset.range H, (Finset.Ico 0 (2*wdt W e j)).val.map (· + orig W e j) := by
    have := telescope (M := fun j => ((a j).2.1 + (a j).2.2).map (· + orig W e j)) (B := fun j => (Finset.Ico 0 (2*wdt W e j)).val.map (· + orig W e j))
      (u := fun j => (x j).xp.map (· + orig W e j)) (v := fun j => (x j).xm.map (· + orig W e j)) (by simp [x0]) (by simp [x0]) H fun j hj => by
        have h1 := congrArg (Multiset.map (· + orig W e j)) (hp j hj).2.2.1
        have h2 (Y : Multiset ℤ) : (Y.map (· + (2*wdt W e j + 1))).map (· + orig W e j) = Y.map (· + orig W e (j+1)) := by
          rw [map_map]; exact map_congr rfl fun y _ => by show y + (2*wdt W e j + 1) + orig W e j = _; rw [orig_succ]; ring
        simp only [Multiset.map_add, Xfer.left, h2] at h1 ⊢
        exact h1
    simpa [xH] using this
  have hS := (sum_sums (W := W) (e := e) (by omega) (by omega) H).1
  rw [Finset.sum_add_distrib, ← hX, ← hn'] at hS
  -- every used sum is at most `n - 1`
  have hle : ∀ j < H, ∀ y ∈ ((a j).2.1).map (· + orig W e j), y ≤ n - 1 := fun j hj y hy => by
    have h1 : y ∈ (Finset.Ico 0 n).val := by
      rw [← hS]
      have h2 : y ∈ ((a j).2.1 + (a j).2.2).map (· + orig W e j) := by rw [Multiset.map_add]; exact mem_add.2 (.inl hy)
      exact mem_add.2 (.inl (Multiset.mem_of_le (Finset.single_le_sum (f := fun j => ((a j).2.1 + (a j).2.2).map (· + orig W e j)) (fun _ _ => Multiset.zero_le _) (Finset.mem_range.2 hj)) h2))
    have := (Finset.mem_Ico.1 (Finset.mem_def.2 h1)).2; omega
  have hE : ∀ j < H, ((a j).2.2.map (2*wdt W e j - ·)) = ((a j).2.2.map (· + orig W e j)).map (n - 1 - ·) := fun j hj => by
    by_cases hl : j + 1 < H
    · rw [(hp j hj).2.2.2 hl]; rfl
    · rw [map_map]
      refine map_congr rfl fun y _ => ?_
      show _ = n - 1 - (y + orig W e j)
      rw [hn', show H = j+1 by omega, orig_succ]; ring
  -- the lists
  have hex : ∀ j, ∃ l : List ℤ, j < H → (∃ l', l = port H W e j (p j) :: l') ∧ (∃ l', l = l' ++ [port H W e j (q j)]) ∧ (l : Multiset ℤ) = ((a j).1.map (kap W e j)).map (lam n) ∧
      dl l = (((a j).2.1 + (a j).2.2).map (· + orig W e j)).map (n - 1 - ·) := fun j => by
    by_cases hj : j < H
    swap; · exact ⟨[], fun h => absurd h hj⟩
    obtain ⟨l, hl⟩ := Pt.map (mv_kap W e j) (hp j hj).1
    obtain ⟨l₁, h₁⟩ := hl.head; obtain ⟨l₂, h₂⟩ := hl.last
    refine ⟨l.map (lam n), fun _ => ⟨⟨l₁.map (lam n), ?_⟩, ⟨l₂.map (lam n), ?_⟩, by rw [← hl.verts, map_coe], ?_⟩⟩
    · rw [h₁, List.map_cons, hn', lam_port h.h8 hj]
    · rw [h₂, List.map_append, List.map_singleton, hn', lam_port h.h8 hj]
    · rw [dl_lam n l (by rw [hl.sums]; exact hle j hj), hl.sums, hl.diffs, hE j hj, Multiset.map_add, Multiset.map_add]
  choose P hP using hex
  refine ⟨P, fun j hj => ⟨(hP j hj).1, (hP j hj).2.1, ?_⟩, ?_, ?_⟩
  · have h1 := congrArg card (hP j hj).2.2.1
    rw [coe_card, card_map, card_map] at h1
    have h2 := congrArg (fun M => ((card M : ℕ) : ℤ)) (hp j hj).2.1
    have h3 := hn j (by omega); have h4 := hn (j+1) (by omega)
    have h5 : 0 ≤ wdt W e j := by unfold wdt; split_ifs <;> omega
    simp only [card_add, Nat.cast_add, Xfer.left, card_map] at h2
    rw [card_sd _ h5, card_sd _ (by omega)] at h2
    simp only [Xfer.net] at h3 h4
    rw [h1]; omega
  · rw [Finset.sum_congr rfl fun j hj => (hP j (Finset.mem_range.1 hj)).2.2.1]
    have hsum (F : ℕ → Multiset BV) : ∑ j ∈ Finset.range H, (F j).map (lam n) = (∑ j ∈ Finset.range H, F j).map (lam n) := (map_sum (Multiset.mapAddMonoidHom (lam n)) F _).symm
    rw [hsum, hM, sum_bands (by omega) (by omega), ← hnn]
    have h1 := off_nonneg (W := W) (e := e) (by omega) (by omega) H
    refine lam_bands (by split_ifs; exacts [h1.1, h1.2]) (by split_ifs; exacts [h1.2, h1.1]) ?_
    rw [hn', orig]; split_ifs <;> ring
  · rw [Finset.sum_congr rfl fun j hj => (hP j (Finset.mem_range.1 hj)).2.2.2]
    have hsum (F : ℕ → Multiset ℤ) : ∑ j ∈ Finset.range H, (F j).map (n - 1 - ·) = (∑ j ∈ Finset.range H, F j).map (n - 1 - ·) := (map_sum (Multiset.mapAddMonoidHom (n - 1 - ·)) F _).symm
    rw [hsum]
    have hS' := congrArg (Multiset.map (n - 1 - ·)) hS
    rw [Multiset.map_add, ← hsum fun i => {orig W e (i+1) - 1}] at hS'
    obtain ⟨K, hK⟩ : ∃ K, H = K+1 := ⟨H-1, by omega⟩
    have e1 : ∑ i ∈ Finset.range H, ({orig W e (i+1) - 1} : Multiset ℤ).map (n - 1 - ·) = {0} + ∑ i ∈ Finset.range (H-1), {((i:ℤ)+1)*(2*W+1)} := by
      rw [hK, Finset.sum_range_succ, Nat.add_sub_cancel, map_singleton, ← hK, ← hn', show n - 1 - (n - 1) = 0 by ring, add_comm, ← Finset.sum_range_reflect]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [map_singleton, orig_eq W e (by omega), hnn, hK]
      congr 1
      push_cast [Nat.cast_sub (show i ≤ K - 1 by omega), Nat.cast_sub (show 1 ≤ K by omega)]; ring
    rw [e1] at hS'
    have hpos : 0 < n := by rw [hnn]; have : (1:ℤ) ≤ H := by exact_mod_cast H1
                            nlinarith
    refine add_left_cancel (a := {0}) ?_
    calc _ = (Finset.Ico 0 n).val.map (n - 1 - ·) := by rw [← hS']; abel
      _ = _ := by rw [← hnn]; clear * - hpos; sum_tac'

end Word

end LargeTrees.LongChains
