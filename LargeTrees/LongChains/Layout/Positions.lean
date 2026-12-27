import LargeTrees.LongChains.Tree.UnitPacketForest

/-!
# Classes 3/4: roles by position

A long unit of a row starts with `Zb` blocks of 8 packets (`Bk`: plain, greedy, reserved edge in places 3, 4, sides of a gadget in places `1+ε, 5+ε`), then possibly a zone string – hole (6 packets) – string; all other packets are plain. Units outside the rows have a free status `sp`.
`Lay.sa x k`: status of packet `k` of the unit `x`. **`Lay.adj`**: which statuses can be neighbours inside a unit; `Lay.end0`, `Lay.endl`: first and last packets are plain. `svn`: order of the packets of a string.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-! ### Order of a string -/
section sv
variable {q L : ℕ}

/-- Place of a packet in its string; `0`: the end at the hole. -/
def svn : SV q L → ℕ
  | .inl k => k.1
  | .inr (i, k) => (q+14) + 14*i.1 + k.1

theorem svn_lt (w : SV q L) : svn w < q+14+14*L := by
  rcases w with k | ⟨i, k⟩
  · show k.1 < _; omega
  · show (q+14) + 14*i.1 + k.1 < _; omega

theorem svn_inj : Function.Injective (svn : SV q L → ℕ) := by
  rintro (k | ⟨i, k⟩) (k' | ⟨i', k'⟩) h
  · exact congrArg _ (Fin.ext h)
  · have h : k.1 = (q+14) + 14*i'.1 + k'.1 := h; omega
  · have h : (q+14) + 14*i.1 + k.1 = k'.1 := h; omega
  · have h : (q+14) + 14*i.1 + k.1 = (q+14) + 14*i'.1 + k'.1 := h
    have h1 : i = i' := Fin.ext (by omega)
    subst h1
    have h2 : k = k' := Fin.ext (by omega)
    rw [h2]

theorem svn_sur {j : ℕ} (hj : j < q+14+14*L) : ∃ w : SV q L, svn w = j := by
  by_cases h : j < q+14
  · exact ⟨.inl ⟨j, h⟩, rfl⟩
  · exact ⟨.inr (⟨(j-(q+14))/14, by omega⟩, ⟨(j-(q+14))%14, by omega⟩), by show (q+14) + 14*((j-(q+14))/14) + (j-(q+14))%14 = j; omega⟩

theorem lo_zero (h : 0 < L) : lo (.inr ⟨0, h⟩ : SL q L) = .inl (Fin.last _) := by unfold lo; exact dif_pos rfl
theorem lo_succ {i : ℕ} (h : i + 1 < L) : lo (.inr ⟨i+1, h⟩ : SL q L) = .inr (⟨i, by omega⟩, Fin.last _) := by unfold lo; exact dif_neg (Nat.succ_ne_zero i)

theorem svn_hi (r : SL q L) : svn (hi r) = svn (lo r) + 1 := by
  rcases r with (k | ⟨i, k⟩) | i
  · rfl
  · rfl
  · show (q+14) + 14*i.1 + 0 = svn (if h : i.1 = 0 then .inl (Fin.last _) else .inr (⟨i.1-1, by omega⟩, Fin.last _)) + 1
    split_ifs with h
    · show _ = (q+13) + 1; omega
    · show _ = (q+14) + 14*(i.1-1) + 13 + 1; omega

theorem svn_succ {w w' : SV q L} (h : svn w' = svn w + 1) : ∃ r, lo r = w ∧ hi r = w' := by
  have key : ∀ r : SL q L, lo r = w → ∃ r, lo r = w ∧ hi r = w' := fun r h1 => ⟨r, h1, svn_inj (by rw [svn_hi, h1, h])⟩
  have h2 := svn_lt w'
  rcases w with k | ⟨i, k⟩
  · by_cases h1 : k.1 < q+13
    · exact key (.inl (.inl ⟨k.1, h1⟩)) rfl
    · have h : svn w' = k.1 + 1 := h
      have hL : 0 < L := by omega
      exact key (.inr ⟨0, hL⟩) ((lo_zero hL).trans (congrArg _ (Fin.ext (by show q+13 = k.1; omega))))
  · by_cases h1 : k.1 < 13
    · exact key (.inl (.inr (i, ⟨k.1, by omega⟩))) rfl
    · have h : svn w' = (q+14) + 14*i.1 + k.1 + 1 := h
      have hL : i.1 + 1 < L := by omega
      refine key (.inr ⟨i.1+1, hL⟩) ((lo_succ hL).trans ?_)
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by show i.1+1-1 = i.1; omega)) (Fin.ext (by show 0+13 = k.1; omega)))

theorem svn_lst (hL : 0 < L) : svn (lstV hL : SV q L) = q+14+14*L - 1 := by
  show (q+14) + 14*(L-1) + (0+13) = _; omega
theorem svn_zero {w : SV q L} : svn w = 0 ↔ w = .inl 0 := ⟨fun h => svn_inj (h.trans rfl), fun h => by rw [h]; rfl⟩
end sv

/-! ### Status of a packet -/

/-- Greedy, forced, inside a hole, reserved edge, main packet, side of a main gadget, string packet (hole, side, place), bundle packet. -/
inductive Sts (R Γ Ix 𝔹 J : Type)
  | g : Sts R Γ Ix 𝔹 J
  | z : Sts R Γ Ix 𝔹 J
  | i : Sts R Γ Ix 𝔹 J
  | r (k : ℕ) : Sts R Γ Ix 𝔹 J
  | m (c : R) : Sts R Γ Ix 𝔹 J
  | s (γ : Γ) (σ : Bool) (c : R) : Sts R Γ Ix 𝔹 J
  | t (c : R) (h : Ix) (e : Bool) (w : ℕ) : Sts R Γ Ix 𝔹 J
  | b (r : 𝔹) (j : J) (σ : Option Bool) : Sts R Γ Ix 𝔹 J

/-- Kinds of blocks. -/
inductive Bk (Γ : Type)
  | pl : Bk Γ
  | gr : Bk Γ
  | re (k : ℕ) : Bk Γ
  | sd (γ : Γ) : Bk Γ

/-- Layout: `Zb` blocks, strings of `n₁` packets, row `base x` and half `hf x` of a unit, blocks `bk x z`, parity `ep γ` of the side block of `γ`, hole `zk x`, status `sp` outside the rows. -/
structure Lay (X R Γ Ix 𝔹 J : Type) where
  Zb : ℕ
  n₁ : ℕ
  base : X → Option R
  hf : X → Bool
  bk : X → ℕ → Bk Γ
  ep : Γ → ℕ
  zk : X → Option Ix
  sp : X → ℕ → Sts R Γ Ix 𝔹 J

variable {X R Γ Ix 𝔹 J : Type}
namespace Lay
variable (Y : Lay X R Γ Ix 𝔹 J)

/-- Status in place `p` of a block. -/
def bs (c : R) : Bk Γ → ℕ → Sts R Γ Ix 𝔹 J
  | .pl, _ => .m c
  | .gr, _ => .g
  | .re j, p => if p = 3 ∨ p = 4 then .r j else .g
  | .sd γ, p => if p = 1 + Y.ep γ then .s γ false c else if p = 5 + Y.ep γ then .s γ true c else .m c

/-- Status in place `k` behind the blocks. -/
def zs (c : R) : Option Ix → ℕ → Sts R Γ Ix 𝔹 J
  | none, _ => .m c
  | some i, k => if k < Y.n₁ then .t c i false (Y.n₁-1-k) else if k < Y.n₁+6 then .i else if k < 2*Y.n₁+6 then .t c i true (k-Y.n₁-6) else .m c

/-- Status of packet `k` of the unit `x`. -/
def sa (x : X) (k : ℕ) : Sts R Γ Ix 𝔹 J := match Y.base x with
  | none => Y.sp x k
  | some c => if k < 8*Y.Zb then Y.bs c (Y.bk x (k/8)) (k%8) else Y.zs c (Y.zk x) (k-8*Y.Zb)

/-- Status of a packet. -/
def st {F : UF X} (v : F.P) : Sts R Γ Ix 𝔹 J := Y.sa v.1 v.2.1

variable {Y}

theorem sa_none {x : X} (h : Y.base x = none) (k : ℕ) : Y.sa x k = Y.sp x k := by unfold sa; rw [h]
theorem sa_blk {x : X} {c : R} (h : Y.base x = some c) {k : ℕ} (hk : k < 8*Y.Zb) : Y.sa x k = Y.bs c (Y.bk x (k/8)) (k%8) := by unfold sa; rw [h]; exact if_pos hk
theorem sa_zone {x : X} {c : R} (h : Y.base x = some c) (k : ℕ) : Y.sa x (8*Y.Zb+k) = Y.zs c (Y.zk x) k := by
  unfold sa; rw [h]; exact (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
theorem st_pk {F : UF X} {x : X} {k : ℕ} (h : k < F.len x) : Y.st (F.pk x k) = Y.sa x k := by unfold st; rw [UF.pk_snd h]; rfl

/-- Neighbours inside a unit of a row. -/
inductive Nb (n₁ : ℕ) (c : R) : Sts R Γ Ix 𝔹 J → Sts R Γ Ix 𝔹 J → Prop
  | gl (a) : Nb n₁ c .g a
  | gr (a) : Nb n₁ c a .g
  | il (a) : Nb n₁ c .i a
  | ir (a) : Nb n₁ c a .i
  | re (j) : Nb n₁ c (.r j) (.r j)
  | mm : Nb n₁ c (.m c) (.m c)
  | ms (γ σ) : Nb n₁ c (.m c) (.s γ σ c)
  | sm (γ σ) : Nb n₁ c (.s γ σ c) (.m c)
  | td (i w) (h : w + 1 < n₁) : Nb n₁ c (.t c i false (w+1)) (.t c i false w)
  | tu (i w) (h : w + 1 < n₁) : Nb n₁ c (.t c i true w) (.t c i true (w+1))
  | mt (i) : Nb n₁ c (.m c) (.t c i false (n₁-1))
  | tm (i) : Nb n₁ c (.t c i true (n₁-1)) (.m c)

theorem bs_nb {c : R} (B : Bk Γ) (he : ∀ γ, Y.ep γ ≤ 1) {p : ℕ} : Nb Y.n₁ c (Y.bs c B p) (Y.bs c B (p+1)) := by
  rcases B with _ | _ | j | γ
  · exact .mm
  · exact .gl _
  · show Nb _ _ (if p = 3 ∨ p = 4 then .r j else .g) (if p + 1 = 3 ∨ p + 1 = 4 then .r j else .g)
    by_cases h : p = 3
    · rw [if_pos (.inl h), if_pos (by omega)]; exact .re j
    · by_cases h1 : p = 4
      · rw [if_neg (show ¬ (p + 1 = 3 ∨ p + 1 = 4) by omega)]; exact .gr _
      · rw [if_neg (show ¬ (p = 3 ∨ p = 4) by omega)]; exact .gl _
  · have h0 := he γ
    show Nb _ _ (if p = 1 + Y.ep γ then .s γ false c else if p = 5 + Y.ep γ then .s γ true c else .m c) (if p + 1 = 1 + Y.ep γ then .s γ false c else if p + 1 = 5 + Y.ep γ then .s γ true c else .m c)
    by_cases h1 : p = 1 + Y.ep γ
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]; exact .sm _ _
    rw [if_neg h1]
    by_cases h2 : p = 5 + Y.ep γ
    · rw [if_pos h2, if_neg (by omega), if_neg (by omega)]; exact .sm _ _
    rw [if_neg h2]
    split_ifs
    exacts [.ms _ _, .ms _ _, .mm]

theorem bs_end {c : R} (B : Bk Γ) (he : ∀ γ, Y.ep γ ≤ 1) {p : ℕ} (hp : p = 0 ∨ p = 7) : Y.bs c B p = .m c ∨ Y.bs c B p = .g := by
  rcases B with _ | _ | j | γ
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr (if_neg (by omega))
  · have := he γ; exact .inl ((if_neg (by omega)).trans (if_neg (by omega)))

theorem zs_nb {c : R} (hn : 0 < Y.n₁) (o : Option Ix) (k : ℕ) : Nb Y.n₁ c (Y.zs c o k) (Y.zs c o (k+1)) := by
  rcases o with _ | i
  · exact .mm
  show Nb _ _ (if k < Y.n₁ then .t c i false (Y.n₁-1-k) else if k < Y.n₁+6 then .i else if k < 2*Y.n₁+6 then .t c i true (k-Y.n₁-6) else .m c)
    (if k+1 < Y.n₁ then .t c i false (Y.n₁-1-(k+1)) else if k+1 < Y.n₁+6 then .i else if k+1 < 2*Y.n₁+6 then .t c i true (k+1-Y.n₁-6) else .m c)
  by_cases h1 : k + 1 < Y.n₁
  · rw [if_pos (by omega), if_pos h1, show Y.n₁-1-k = (Y.n₁-1-(k+1)) + 1 by omega]; exact .td _ _ (by omega)
  rw [if_neg h1]
  by_cases h2 : k + 1 < Y.n₁ + 6
  · rw [if_pos h2]; exact .ir _
  rw [if_neg h2, if_neg (show ¬ k < Y.n₁ by omega)]
  by_cases h3 : k < Y.n₁ + 6
  · rw [if_pos h3]; exact .il _
  rw [if_neg h3]
  by_cases h4 : k + 1 < 2*Y.n₁ + 6
  · rw [if_pos (by omega), if_pos h4, show k+1-Y.n₁-6 = (k-Y.n₁-6) + 1 by omega]; exact .tu _ _ (by omega)
  rw [if_neg h4]
  by_cases h5 : k < 2*Y.n₁ + 6
  · rw [if_pos h5, show k-Y.n₁-6 = Y.n₁-1 by omega]; exact .tm _
  · rw [if_neg h5]; exact .mm

theorem zs_zero {c : R} (hn : 0 < Y.n₁) (o : Option Ix) : Y.zs c o 0 = .m c ∨ ∃ i, o = some i ∧ Y.zs c o 0 = .t c i false (Y.n₁-1) := by
  rcases o with _ | i
  exacts [.inl rfl, .inr ⟨i, rfl, if_pos hn⟩]

/-- **Local rule.** -/
theorem adj {x : X} {c : R} (h : Y.base x = some c) (hn : 0 < Y.n₁) (he : ∀ γ, Y.ep γ ≤ 1) (hl : Y.bk x (Y.Zb-1) = .pl) (k : ℕ) : Nb Y.n₁ c (Y.sa x k) (Y.sa x (k+1)) := by
  by_cases h1 : k + 1 < 8*Y.Zb
  · rw [sa_blk h h1, sa_blk h (by omega)]
    by_cases h2 : k % 8 < 7
    · rw [show (k+1)/8 = k/8 by omega, show (k+1)%8 = k%8 + 1 by omega]; exact bs_nb _ he
    · rcases bs_end (Y := Y) (c := c) (Y.bk x (k/8)) he (p := k%8) (by omega) with h3 | h3
      · rcases bs_end (Y := Y) (c := c) (Y.bk x ((k+1)/8)) he (p := (k+1)%8) (by omega) with h4 | h4
        · rw [h3, h4]; exact .mm
        · rw [h4]; exact .gr _
      · rw [h3]; exact .gl _
  · by_cases h2 : k < 8*Y.Zb
    · have h3 : k + 1 = 8*Y.Zb + 0 := by omega
      rw [sa_blk h h2, h3, sa_zone h, show k/8 = Y.Zb-1 by omega, hl]
      show Nb _ _ (.m c) _
      rcases zs_zero (c := c) hn (Y.zk x) with h4 | ⟨i, -, h4⟩ <;> rw [h4]
      exacts [.mm, .mt _]
    · obtain ⟨j, rfl⟩ : ∃ j, k = 8*Y.Zb + j := ⟨k - 8*Y.Zb, by omega⟩
      rw [sa_zone h, add_assoc, sa_zone h]; exact zs_nb hn _ _

theorem end0 {x : X} {c : R} (h : Y.base x = some c) (hZ : 0 < Y.Zb) (h0 : Y.bk x 0 = .pl) {k : ℕ} (hk : k < 8) : Y.sa x k = .m c := by
  rw [sa_blk h (by omega), show k/8 = 0 by omega, h0]; rfl

/-- The last packet of a unit is plain. -/
theorem endl {x : X} {c : R} (h : Y.base x = some c) (hZ : 0 < Y.Zb) (h0 : Y.bk x 0 = .pl) {l : ℕ} (hl : (0 < l ∧ l ≤ 8) ∨ 8*Y.Zb < l ∧ (Y.zk x ≠ none → 8*Y.Zb+2*Y.n₁+6 < l)) : Y.sa x (l-1) = .m c := by
  rcases hl with hl | ⟨h1, h2⟩
  · exact end0 h hZ h0 (by omega)
  · obtain ⟨j, hj⟩ : ∃ j, l - 1 = 8*Y.Zb + j := ⟨l-1-8*Y.Zb, by omega⟩
    rw [hj, sa_zone h]
    rcases h3 : Y.zk x with _ | i
    · rfl
    · have h4 := h2 (by rw [h3]; simp)
      show (if j < Y.n₁ then _ else _) = _
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end Lay
end LargeTrees.LongChains
