import LargeTrees.LongChains.Ports.Signs
import LargeTrees.LongChains.Ports.Word

/-!
# Classes 3/4: units of packets (Younso, `automatic_midpoint_ports.tex` §§1–2)

A unit is a path of the tree that is cut into packets: a singleton, a pair of short packets of equal width, or an ordinary group.
`Units`: units placed on the depths `0, …, H-1`. `Units.ports`: port coordinates and states satisfying all conditions of `Word`.
`Routes`: every small enough demand on the groups is met by a flow with magnitudes in the allowed window.
`Units.word`: both together give a `Word` whose packets have the prescribed total order in every unit.
-/

namespace LargeTrees.LongChains
open Finset

structure Units (H : ℕ) (W e b : ℤ) {ι : Type} [Fintype ι] (J : ι → List ℕ) (u : ℕ → ι) (S : ι → ℤ) (sh : ι → Prop) (d : ι → ℤ) : Prop where
  hW : 20000 ≤ W
  h8 : (8:ℤ) ∣ W
  he : 18 ≤ e
  he' : 1000*e ≤ W
  he4 : e % 4 = 2
  hb : 0 ≤ b
  hb4 : (4:ℤ) ∣ b
  hb' : 5000*b ≤ W
  H1 : 1 ≤ H
  mem : ∀ j < H, j ∈ J (u j)
  own : ∀ i, ∀ j ∈ J i, j < H ∧ u j = i
  nodup : ∀ i, (J i).Nodup
  short : ∀ i, sh i → (d i = 0 ∧ (J i).length = 1 ∧ S i = 1) ∨ (12 ≤ d i ∧ 64*d i ≤ W ∧ d i % 8 = 4 ∧ (J i).length = 2 ∧ S i = 2*(2*d i+1))
  group : ∀ i, ¬ sh i → 2 ≤ (J i).length ∧ (S i - (J i).length) % 2 = 0
  first : ¬ sh (u 0)
  last : ¬ sh (u (H-1))
  iso : ∀ j, j + 1 < H → sh (u j) → ¬ sh (u (j+1))
  total : ∑ i, S i = H*(2*W+1) + 2*e

/-- Port coordinates with sign `σ` on each unit: `b` at the outer ends, `b ± 4` alternately at the inner links. -/
def pc {ι : Type} (b : ℤ) (J : ι → List ℕ) (u : ℕ → ι) (σ : ι → ℤ) (j : ℕ) : ℤ := b + if (J (u j)).idxOf j = 0 then 0 else (-1)^((J (u j)).idxOf j - 1)*(4*σ (u j))
def qc {ι : Type} (b : ℤ) (J : ι → List ℕ) (u : ℕ → ι) (σ : ι → ℤ) (j : ℕ) : ℤ := b + if (J (u j)).idxOf j + 1 = (J (u j)).length then 0 else (-1)^((J (u j)).idxOf j)*(4*σ (u j))
def sc (e : ℤ) (p q : ℕ → ℤ) (j : ℕ) : ℤ := e + ∑ i ∈ range j, (-1)^i*(p i + q i)

theorem sum_alt (c : ℤ) : ∀ j : ℕ, ∑ i ∈ range j, (-1:ℤ)^i*c = if j % 2 = 0 then 0 else c
  | 0 => rfl
  | j + 1 => by
    rw [sum_range_succ, sum_alt c j]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [if_pos h, if_neg (by omega), (Nat.even_iff.2 h).neg_one_pow]; ring
    · rw [if_neg (by omega), if_pos (by omega), (Nat.odd_iff.2 h).neg_one_pow]; ring

namespace Units
variable {H : ℕ} {W e b : ℤ} {ι : Type} [Fintype ι] {J : ι → List ℕ} {u : ℕ → ι} {S : ι → ℤ} {sh : ι → Prop} {d : ι → ℤ}

theorem idx (h : Units H W e b J u S sh d) {j : ℕ} (hj : j < H) : (J (u j)).idxOf j < (J (u j)).length := List.idxOf_lt_length_iff.2 (h.mem j hj)

/-- **Port coordinates and states.** -/
theorem ports (h : Units H W e b J u S sh d) : ∃ p q s : ℕ → ℤ,
    (∀ φ : ℕ → ℤ, (∀ j, j + 1 < H → ¬ sh (u j) → ¬ sh (u (j+1)) → 4*(e+12+2*b)+8 ≤ |φ (j+1)| ∧ 100*|φ (j+1)| ≤ W) → Word H W e b p q (fun j => sh (u j)) (fun j => d (u j)) φ s) ∧
    (∀ i (t : ℕ) (ht : t < (J i).length), (t = 0 → p (J i)[t] = b) ∧ (t + 1 = (J i).length → q (J i)[t] = b) ∧ ∀ ht' : t + 1 < (J i).length, q (J i)[t] = p (J i)[t+1]) := by
  classical
  let len : ℕ → ℕ := fun j => (J (u j)).length
  let t : ℕ → ℕ := fun j => (J (u j)).idxOf j
  let Z : Finset ℕ := (range H).filter fun j => 2 ≤ len j ∧ (t j = 0 ∨ t j + 1 = len j)
  let γ : ℕ → ℤ := fun j => if t j = 0 then (-1)^j else (-1)^(j + len j)
  have hγ : ∀ j, γ j = 1 ∨ γ j = -1 := fun j => by
    show (if t j = 0 then (-1:ℤ)^j else (-1)^(j + len j)) = 1 ∨ (if t j = 0 then (-1:ℤ)^j else (-1)^(j + len j)) = -1
    split_ifs <;> exact neg_one_pow_eq_or ℤ _
  have hu : ∀ v, (Z.filter fun x => u x = v).card ≤ 2 := fun v => by
    refine (card_le_card (t := {(J v).getD 0 0, (J v).getD ((J v).length - 1) 0}) fun x hx => ?_).trans card_le_two
    obtain ⟨hz, hv⟩ := mem_filter.1 hx
    subst hv
    obtain ⟨hy, -, hx'⟩ := mem_filter.1 hz
    have hi := h.idx (mem_range.1 hy)
    have hg : (J (u x))[(J (u x)).idxOf x] = x := List.getElem_idxOf hi
    rw [mem_insert, mem_singleton]
    rcases hx' with h0 | h0
    · left; rw [← (show t x = 0 from h0), List.getD_eq_getElem _ _ hi]; exact hg.symm
    · right
      have h1 : (J (u x)).length - 1 = (J (u x)).idxOf x := by have : (J (u x)).idxOf x + 1 = (J (u x)).length := h0; omega
      rw [h1, List.getD_eq_getElem _ _ hi]; exact hg.symm
  obtain ⟨σ, hσ, hsum⟩ := signs Z u γ hγ hu
  let p := pc b J u σ
  let q := qc b J u σ
  have hpow (n : ℕ) : (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1 := neg_one_pow_eq_or ℤ n
  -- the change at one depth
  have hch : ∀ j < H, (-1:ℤ)^j*(p j + q j) = (-1)^j*(2*b) + 4*(if j ∈ Z then γ j*σ (u j) else 0) := fun j hj => by
    have hi : t j < len j := h.idx hj
    have hZ : j ∈ Z ↔ 2 ≤ len j ∧ (t j = 0 ∨ t j + 1 = len j) := by simp [Z, hj]
    have hp : p j = b + if t j = 0 then 0 else (-1)^(t j - 1)*(4*σ (u j)) := rfl
    have hq : q j = b + if t j + 1 = len j then 0 else (-1)^(t j)*(4*σ (u j)) := rfl
    have hg : γ j = if t j = 0 then (-1)^j else (-1)^(j + len j) := rfl
    rw [hp, hq, hg]
    by_cases h0 : t j = 0
    · by_cases h1 : t j + 1 = len j
      · rw [if_pos h0, if_pos h1, if_neg (by rw [hZ]; omega)]; ring
      · rw [if_pos h0, if_neg h1, if_pos (hZ.2 (by omega)), if_pos h0, h0]; ring
    · obtain ⟨m, hm⟩ : ∃ m, t j = m + 1 := ⟨t j - 1, by omega⟩
      by_cases h1 : t j + 1 = len j
      · rw [if_neg h0, if_pos h1, if_pos (hZ.2 (by omega)), if_neg h0, ← h1, hm, Nat.add_sub_cancel]; ring
      · rw [if_neg h0, if_neg h1, if_neg (by rw [hZ]; omega), hm, Nat.add_sub_cancel]; ring
  have hs : ∀ j ≤ H, sc e p q j = e + (if j % 2 = 0 then 0 else 2*b) + 4*∑ x ∈ Z.filter (· < j), γ x*σ (u x) := fun j hj => by
    rw [sc, sum_congr rfl fun i hi => hch i (by have := mem_range.1 hi; omega), sum_add_distrib, sum_alt, ← mul_sum, ← sum_filter, add_assoc]
    congr 4
    ext x; simp only [mem_filter, mem_range]; tauto
  have hst : ∀ j ≤ H, ∃ A : ℤ, sc e p q j = e + (if j % 2 = 0 then 0 else 2*b) + 4*A ∧ -1 ≤ A ∧ A ≤ 3 := fun j hj => ⟨_, hs j hj, hsum j⟩
  have k1 := h.hb; have k2 := h.hb4; have k3 := h.he4
  have hpq : ∀ j < H, (-4 ≤ p j - b ∧ p j - b ≤ 4) ∧ (-4 ≤ q j - b ∧ q j - b ≤ 4) ∧ (2 ≤ len j → p j ≠ q j) ∧ (len j = 2 → p j + q j = 2*b+4 ∨ p j + q j = 2*b-4) := fun j hj => by
    have hi : t j < len j := h.idx hj
    have hp : p j = b + if t j = 0 then 0 else (-1)^(t j - 1)*(4*σ (u j)) := rfl
    have hq : q j = b + if t j + 1 = len j then 0 else (-1)^(t j)*(4*σ (u j)) := rfl
    rw [hp, hq]
    by_cases h0 : t j = 0
    · rw [if_pos h0, h0, pow_zero]
      rcases hσ (u j) with h1 | h1 <;> rw [h1] <;> split_ifs <;> omega
    · obtain ⟨m, hm⟩ : ∃ m, t j = m + 1 := ⟨t j - 1, by omega⟩
      rw [if_neg h0, hm, Nat.add_sub_cancel, pow_succ]
      rcases hσ (u j) with h1 | h1 <;> rcases hpow m with h2 | h2 <;> rw [h1, h2] <;> split_ifs <;> omega
  refine ⟨p, q, sc e p q, fun φ hφ => ?_, fun i r hr => ?_⟩
  · exact {
      hW := h.hW, h8 := h.h8, he := h.he, he' := h.he', hb := h.hb, hb4 := h.hb4, hb' := h.hb', H1 := h.H1
      s0 := by simp [sc]
      step := fun j _ => by rw [sc, sum_range_succ, sc]; ring
      lo := fun j hj => by obtain ⟨A, h1, h2, h3⟩ := hst j hj; rw [h1]; split_ifs <;> omega
      hi := fun j hj => by obtain ⟨A, h1, h2, h3⟩ := hst j hj; rw [h1]; split_ifs <;> omega
      mod := fun j hj => by obtain ⟨A, h1, h2, h3⟩ := hst j hj; rw [h1]; split_ifs <;> omega
      p4 := fun j hj => (hpq j hj).1
      q4 := fun j hj => (hpq j hj).2.1
      ord := fun j hj ho => (hpq j hj).2.2.1 (h.group _ ho).1
      first := h.first
      last := h.last
      iso := h.iso
      short := fun j hj ho => by
        rcases h.short _ ho with ⟨a1, a2, -⟩ | ⟨a1, a2, a3, a4, -⟩
        · have hi : t j < 1 := by rw [← a2]; exact h.idx hj
          have h0 : t j = 0 := by omega
          have hp : p j = b + if t j = 0 then 0 else (-1)^(t j - 1)*(4*σ (u j)) := rfl
          have hq : q j = b + if t j + 1 = (J (u j)).length then 0 else (-1)^(t j)*(4*σ (u j)) := rfl
          exact .inl ⟨a1, by rw [hp, if_pos h0, add_zero], by rw [hq, if_pos (by omega), add_zero]⟩
        · exact .inr ⟨a1, a2, a3, (hpq j hj).2.2.1 a4.ge, (hpq j hj).2.2.2 a4⟩
      flow := hφ }
  · have ho := fun r (hr : r < (J i).length) => (h.own i _ (List.getElem_mem hr)).2
    have hi := fun r (hr : r < (J i).length) => show (J i).idxOf (J i)[r] = r from List.idxOf_getElem (h.nodup i) r hr
    have hp := fun r (hr : r < (J i).length) => show p (J i)[r] = b + if r = 0 then 0 else (-1)^(r - 1)*(4*σ i) by
      show pc b J u σ _ = _; rw [pc, ho r hr, hi r hr]
    have hq := fun r (hr : r < (J i).length) => show q (J i)[r] = b + if r + 1 = (J i).length then 0 else (-1)^r*(4*σ i) by
      show qc b J u σ _ = _; rw [qc, ho r hr, hi r hr]
    refine ⟨fun h0 => by rw [hp r hr, if_pos h0, add_zero], fun h0 => by rw [hq r hr, if_pos h0, add_zero], fun h0 => ?_⟩
    rw [hq r hr, hp (r+1) h0, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

end Units

/-! ### Orders -/

section net
variable {H : ℕ} {W : ℤ} {sh : ℕ → Prop} {d φ s : ℕ → ℤ} {j : ℕ}
theorem net_zero : net W sh d φ s H 0 = 0 := by simp [net]
theorem net_top : net W sh d φ s H H = 0 := by simp [net]
theorem net_short (h0 : j ≠ 0) (hH : j ≠ H) (h : sh j) : net W sh d φ s H j = -(W - d j + s (j+1) - s j) := by rw [net, if_neg (by tauto), if_pos h]
theorem net_after (h0 : j ≠ 0) (hH : j ≠ H) (h : ¬ sh j) (h' : sh (j-1)) : net W sh d φ s H j = W - d (j-1) + s (j-1) - s j := by rw [net, if_neg (by tauto), if_neg h, if_pos h']
theorem net_ord (h0 : j ≠ 0) (hH : j ≠ H) (h : ¬ sh j) (h' : ¬ sh (j-1)) : net W sh d φ s H j = 2*φ j := by rw [net, if_neg (by tauto), if_neg h, if_neg h']
end net

open Classical in
/-- Order of packet `j` without flow, up to the choice of signs. -/
noncomputable def base (H : ℕ) (W e b : ℤ) (sh : ℕ → Prop) (d : ℕ → ℤ) (j : ℕ) : ℤ :=
  2*wdt W e j + 1 + (if 0 < j ∧ sh (j-1) then W - d (j-1) + (-1)^j*(2*b) else 0) + (if j + 1 < H ∧ sh (j+1) then W - d (j+1) - (-1)^j*(2*b) else 0)

open Classical in
/-- Every demand on the groups close to `S - base` is met by a flow over the ordinary boundaries, with magnitudes in the allowed window. -/
def Routes (H : ℕ) (W e b : ℤ) {ι : Type} [Fintype ι] (u : ℕ → ι) (S : ι → ℤ) (sh : ι → Prop) (d : ι → ℤ) : Prop :=
  ∀ h : ι → ℤ, (∀ i, sh i → h i = 0) → ∑ i, h i = 0 →
    (∀ i, ¬ sh i → |2*h i - (S i - ∑ x ∈ (range H).filter (u · = i), base H W e b (fun j => sh (u j)) (fun j => d (u j)) x)| ≤ 8*((range H).filter (u · = i)).card) →
    ∃ φ : ℕ → ℤ, (∀ j, j + 1 < H → ¬ sh (u j) → ¬ sh (u (j+1)) → 4*(e+12+2*b)+8 ≤ |φ (j+1)| ∧ 100*|φ (j+1)| ≤ W) ∧
      (∀ j, ¬ (0 < j ∧ j < H ∧ ¬ sh (u (j-1)) ∧ ¬ sh (u j)) → φ j = 0) ∧ ∀ i, ¬ sh i → ∑ x ∈ (range H).filter (u · = i), (φ x - φ (x+1)) = h i

namespace Units
variable {H : ℕ} {W e b : ℤ} {ι : Type} [Fintype ι] {J : ι → List ℕ} {u : ℕ → ι} {S : ι → ℤ} {sh : ι → Prop} {d : ι → ℤ}

open Classical in
theorem toFinset_eq (h : Units H W e b J u S sh d) (i : ι) : (J i).toFinset = (range H).filter (u · = i) := by
  ext x
  rw [List.mem_toFinset, mem_filter, mem_range]
  exact ⟨h.own i x, fun hx => hx.2 ▸ h.mem x hx.1⟩

open Classical in
theorem card_fib (h : Units H W e b J u S sh d) (i : ι) : ((range H).filter (u · = i)).card = (J i).length := by
  rw [← h.toFinset_eq, List.toFinset_card_of_nodup (h.nodup i)]

open Classical in
/-- **Units and a flow give a word.** -/
theorem word (h : Units H W e b J u S sh d) (hR : Routes H W e b u S sh d) : ∃ p q s φ : ℕ → ℤ,
    Word H W e b p q (fun j => sh (u j)) (fun j => d (u j)) φ s ∧
    (∀ i, ∑ x ∈ (range H).filter (u · = i), (2*wdt W e x + 1 + net W (fun j => sh (u j)) (fun j => d (u j)) φ s H x - net W (fun j => sh (u j)) (fun j => d (u j)) φ s H (x+1)) = S i) ∧
    (∀ i (t : ℕ) (ht : t < (J i).length), (t = 0 → p (J i)[t] = b) ∧ (t + 1 = (J i).length → q (J i)[t] = b) ∧ ∀ ht' : t + 1 < (J i).length, q (J i)[t] = p (J i)[t+1]) := by
  obtain ⟨p, q, s, hw, hends⟩ := h.ports
  have w0 := hw (fun _ => W/100) fun j _ _ _ => by
    have h1 := h.hW; have h2 := h.he'; have h3 := h.hb'; have h4 := h.hb
    show 4*(e+12+2*b)+8 ≤ |W/100| ∧ 100*|W/100| ≤ W
    rw [abs_of_nonneg (by omega)]; omega
  let shu : ℕ → Prop := fun j => sh (u j)
  let du : ℕ → ℤ := fun j => d (u j)
  let n0 : ℕ → ℤ := fun x => 2*wdt W e x + 1 + net W shu du 0 s H x - net W shu du 0 s H (x+1)
  have k1 := h.hW; have k2 := h.h8; have H1 := h.H1
  have hd : ∀ j < H, shu j → du j % 4 = 0 := fun j hj hs => by rcases w0.short j hj hs with ⟨a, -⟩ | ⟨-, -, a, -⟩ <;> (have : du j = d (u j) := rfl; omega)
  have hds : ∀ j < H, shu j → s (j+1) - s j = (-1)^j*(2*b) ∨ s (j+1) - s j = (-1)^j*(2*b) + 4 ∨ s (j+1) - s j = (-1)^j*(2*b) - 4 := fun j hj hs => by
    have h1 := w0.step j hj
    rcases w0.short j hj hs with ⟨-, a, a'⟩ | ⟨-, -, -, -, a⟩
    · left; rw [h1, a, a']; ring
    · right; rw [h1]
      rcases neg_one_pow_eq_or ℤ j with h2 | h2 <;> rw [h2] <;> omega
  have hne : ∀ j < H, shu j → 0 < j ∧ j + 1 < H := fun j hj hs =>
    ⟨Nat.pos_of_ne_zero fun h0 => h.first (h0 ▸ hs), Nat.lt_of_le_of_ne hj fun h0 => h.last (by rw [← h0, Nat.add_sub_cancel]; exact hs)⟩
  -- order of a short packet
  have hshort : ∀ j < H, shu j → n0 j = 2*du j + 1 := fun j hj hs => by
    obtain ⟨h0, h1⟩ := hne j hj hs
    show 2*wdt W e j + 1 + net W shu du 0 s H j - net W shu du 0 s H (j+1) = _
    rw [net_short (by omega) (by omega) hs, net_after (by omega) (by omega) (h.iso j h1 hs) hs, Nat.add_sub_cancel, wdt, if_neg (by omega)]; ring
  -- order of an ordinary packet
  have hord : ∀ j < H, ¬ shu j → |n0 j - base H W e b shu du j| ≤ 8 ∧ n0 j % 2 = 1 := fun j hj hs => by
    have hA : ∃ x : ℤ, net W shu du 0 s H j = (if 0 < j ∧ shu (j-1) then W - du (j-1) + (-1)^j*(2*b) else 0) + 4*x ∧ -1 ≤ x ∧ x ≤ 1 ∧ net W shu du 0 s H j % 2 = 0 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; exact ⟨0, by rw [net_zero, if_neg (by omega)]; rfl, by omega, by omega, by rw [net_zero]; rfl⟩
      by_cases h1 : shu (j-1)
      · have h2 := hds (j-1) (by omega) h1
        have h3 := hd (j-1) (by omega) h1
        rw [Nat.sub_add_cancel h0] at h2
        have h4 : (-1:ℤ)^j*(2*b) = -((-1)^(j-1)*(2*b)) := by conv_lhs => rw [← Nat.sub_add_cancel h0, pow_succ]
                                                             ring
        have m1 := w0.mod j (by omega); have m2 := w0.mod (j-1) (by omega)
        rw [net_after (by omega) (by omega) hs h1, if_pos ⟨h0, h1⟩, h4]
        have h5 : (W - du (j-1) + s (j-1) - s j) % 2 = 0 := by omega
        rcases h2 with h2 | h2 | h2
        · exact ⟨0, by linarith only [h2], by omega, by omega, h5⟩
        · exact ⟨-1, by linarith only [h2], by omega, by omega, h5⟩
        · exact ⟨1, by linarith only [h2], by omega, by omega, h5⟩
      · rw [net_ord (by omega) (by omega) hs h1, if_neg (by tauto)]; exact ⟨0, by simp, by omega, by omega, by simp⟩
    have hB : ∃ x : ℤ, net W shu du 0 s H (j+1) = -(if j + 1 < H ∧ shu (j+1) then W - du (j+1) - (-1)^j*(2*b) else 0) + 4*x ∧ -1 ≤ x ∧ x ≤ 1 ∧ net W shu du 0 s H (j+1) % 2 = 0 := by
      by_cases h0 : j + 1 = H
      · rw [h0, net_top, if_neg (by omega)]; exact ⟨0, by simp, by omega, by omega, by simp⟩
      by_cases h1 : shu (j+1)
      · have h2 := hds (j+1) (by omega) h1
        have h3 := hd (j+1) (by omega) h1
        have m1 := w0.mod (j+1) (by omega); have m2 := w0.mod (j+1+1) (by omega)
        rw [pow_succ] at h2
        rw [net_short (by omega) h0 h1, if_pos ⟨by omega, h1⟩]
        have h5 : (-(W - du (j+1) + s (j+1+1) - s (j+1))) % 2 = 0 := by omega
        rcases h2 with h2 | h2 | h2
        · exact ⟨0, by linarith only [h2], by omega, by omega, h5⟩
        · exact ⟨-1, by linarith only [h2], by omega, by omega, h5⟩
        · exact ⟨1, by linarith only [h2], by omega, by omega, h5⟩
      · rw [net_ord (by omega) h0 h1 (by rw [Nat.add_sub_cancel]; exact hs), if_neg (by tauto)]; exact ⟨0, by simp, by omega, by omega, by simp⟩
    obtain ⟨x, hx, x1, x2, x3⟩ := hA
    obtain ⟨y, hy, y1, y2, y3⟩ := hB
    have hn : n0 j = 2*wdt W e j + 1 + net W shu du 0 s H j - net W shu du 0 s H (j+1) := rfl
    refine ⟨?_, by rw [hn]; omega⟩
    rw [hn, hx, hy, base, abs_le]
    constructor <;> linarith only [x1, x2, y1, y2]
  -- demands
  let F : ι → Finset ℕ := fun i => (range H).filter (u · = i)
  have hF : ∀ i x, x ∈ F i → x < H ∧ u x = i := fun i x hx => by have := mem_filter.1 hx; exact ⟨mem_range.1 this.1, this.2⟩
  have hSs : ∀ i, sh i → ∑ x ∈ F i, n0 x = S i := fun i hi => by
    rw [sum_congr rfl fun x hx => (hshort x (hF i x hx).1 (by show sh (u x); rw [(hF i x hx).2]; exact hi)).trans (show 2*du x + 1 = 2*d i + 1 by show 2*d (u x) + 1 = _; rw [(hF i x hx).2]),
      sum_const, h.card_fib, nsmul_eq_mul]
    rcases h.short i hi with ⟨a1, a2, a3⟩ | ⟨-, -, -, a2, a3⟩
    · rw [a1, a2, a3]; norm_num
    · rw [a2, a3]; norm_num
  have hSo : ∀ i, ¬ sh i → (S i - ∑ x ∈ F i, n0 x) % 2 = 0 := fun i hi => by
    have h1 : ∃ y, ∑ x ∈ F i, n0 x = (F i).card + 2*y := ⟨∑ x ∈ F i, n0 x/2, by
      rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have := (hord x (hF i x hx).1 (by show ¬ sh (u x); rw [(hF i x hx).2]; exact hi)).2
      push_cast; omega⟩
    obtain ⟨y, hy⟩ := h1
    have h2 := (h.group i hi).2
    rw [hy, show ((F i).card : ℤ) = (J i).length by exact_mod_cast h.card_fib i]; omega
  have hsumF (f : ℕ → ℤ) : ∑ i, ∑ x ∈ F i, f x = ∑ x ∈ range H, f x := sum_fiberwise _ _ _
  have htot : ∑ x ∈ range H, n0 x = H*(2*W+1) + 2*e := by
    have h1 : ∀ x, n0 x = (2*W + 1 + if x = 0 then 2*e else 0) + (net W shu du 0 s H x - net W shu du 0 s H (x+1)) := fun x => by
      show 2*wdt W e x + 1 + net W shu du 0 s H x - net W shu du 0 s H (x+1) = _
      rw [wdt]; split_ifs <;> ring
    rw [sum_congr rfl fun x _ => h1 x, sum_add_distrib, sum_range_sub', net_zero, net_top, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq' (range H) 0, if_pos (mem_range.2 (by omega))]; ring
  let dm : ι → ℤ := fun i => (S i - ∑ x ∈ F i, n0 x)/2
  have hdm : ∀ i, 2*dm i = S i - ∑ x ∈ F i, n0 x := fun i => by
    show 2*((S i - ∑ x ∈ F i, n0 x)/2) = _
    by_cases hi : sh i
    · rw [hSs i hi, sub_self]; rfl
    · have := hSo i hi; omega
  obtain ⟨φ, f1, f2, f3⟩ := hR dm (fun i hi => by have := hdm i; rw [hSs i hi] at this; omega)
    (by
      have : 2*∑ i, dm i = 0 := by rw [mul_sum, sum_congr rfl fun i _ => hdm i, sum_sub_distrib, h.total, hsumF, htot, sub_self]
      omega)
    (fun i hi => by
      rw [hdm i, show ∀ a b c : ℤ, a - b - (a - c) = c - b from fun a b c => by ring, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (8:ℤ)) fun x hx => ?_).trans (by rw [sum_const, nsmul_eq_mul, mul_comm]))
      rw [abs_sub_comm]
      exact (hord x (hF i x hx).1 (by show ¬ sh (u x); rw [(hF i x hx).2]; exact hi)).1)
  refine ⟨p, q, s, φ, hw φ f1, fun i => ?_, hends⟩
  have hnet : ∀ j ≤ H, net W shu du φ s H j = net W shu du 0 s H j + 2*φ j := fun j hj => by
    by_cases h0 : j = 0
    · subst h0; rw [net_zero, net_zero, f2 0 (by omega)]; rfl
    by_cases h1 : j = H
    · subst h1; rw [net_top, net_top, f2 _ (by omega)]; rfl
    by_cases h2 : shu j
    · rw [net_short h0 h1 h2, net_short h0 h1 h2, f2 j (fun h3 => h3.2.2.2 h2)]; ring
    by_cases h3 : shu (j-1)
    · rw [net_after h0 h1 h2 h3, net_after h0 h1 h2 h3, f2 j (fun h4 => h4.2.2.1 h3)]; ring
    · rw [net_ord h0 h1 h2 h3, net_ord h0 h1 h2 h3]; simp
  have h1 : ∑ x ∈ F i, (2*wdt W e x + 1 + net W shu du φ s H x - net W shu du φ s H (x+1)) = ∑ x ∈ F i, n0 x + 2*∑ x ∈ F i, (φ x - φ (x+1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hx := (hF i x hx).1
    show _ = 2*wdt W e x + 1 + net W shu du 0 s H x - net W shu du 0 s H (x+1) + 2*(φ x - φ (x+1))
    rw [hnet x (by omega), hnet (x+1) (by omega)]; ring
  refine h1.trans ?_
  by_cases hi : sh i
  · rw [hSs i hi, sum_eq_zero fun x hx => ?_]; · ring
    have h2 : shu x := by show sh (u x); rw [(hF i x hx).2]; exact hi
    rw [f2 x (fun h3 => h3.2.2.2 h2), f2 (x+1) (fun h3 => h3.2.2.1 (by rw [Nat.add_sub_cancel]; exact h2)), sub_zero]
  · have h2 := hdm i; rw [f3 i hi]; omega

end Units

end LargeTrees.LongChains
