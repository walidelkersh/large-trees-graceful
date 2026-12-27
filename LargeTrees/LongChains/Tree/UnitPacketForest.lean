import LargeTrees.LongChains.Greedy.Order
import LargeTrees.LongChains.Rows.FromMarks

/-!
# Classes 3/4: the packet forest of a forest of units

`UF`: units `x` with `len x` packets; `up x`: the start (contact) or the unit whose last packet carries the first packet of `x`; `x₀`: the unit at the cut tip. Packets `F.P`, links `F.Lk` (every packet except the tip has one link upwards), `F.Par u v`: `u` is the parent of `v`.
**`UF.frs`**: this is a rooted forest `Frs`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Forest of units. -/
structure UF (X : Type) where
  len : X → ℕ
  pos : ∀ x, 0 < len x
  up : X → Option (ℤ ⊕ X)
  x₀ : X
  top : ∀ x, up x = none ↔ x = x₀
  rk : X → ℕ
  dec : ∀ x y, up x = some (.inr y) → rk y < rk x

namespace UF
variable {X : Type} (F : UF X)

/-- Packets. -/
abbrev P : Type := (x : X) × Fin (F.len x)

/-- Packet `k` of the unit `x` (the last one if `k` is too large). -/
def pk (x : X) (k : ℕ) : F.P := ⟨x, ⟨min k (F.len x - 1), by have := F.pos x; omega⟩⟩
/-- Last packet of a unit. -/
def lst (x : X) : F.P := F.pk x (F.len x - 1)

variable {F}

theorem pk_fst {x : X} {k : ℕ} : (F.pk x k).1 = x := rfl
theorem pk_snd {x : X} {k : ℕ} (h : k < F.len x) : (F.pk x k).2.1 = k := by show min k (F.len x - 1) = k; omega
theorem pk_self (v : F.P) : F.pk v.1 v.2.1 = v := by
  obtain ⟨x, k, hk⟩ := v
  show (⟨x, ⟨min k (F.len x - 1), _⟩⟩ : F.P) = ⟨x, ⟨k, hk⟩⟩
  congr 2; omega
theorem pk_inj {x y : X} {k l : ℕ} (hk : k < F.len x) (hl : l < F.len y) (h : F.pk x k = F.pk y l) : x = y ∧ k = l := by
  have h1 : x = y := congrArg Sigma.fst h
  subst h1
  exact ⟨rfl, by rw [← pk_snd hk, ← pk_snd hl, h]⟩
theorem pk_ex (v : F.P) : ∃ x k, k < F.len x ∧ F.pk x k = v := ⟨v.1, v.2.1, v.2.2, pk_self v⟩
theorem lst_lt (x : X) : F.len x - 1 < F.len x := by have := F.pos x; omega

variable (F)

/-- `u` is the parent of `v`. -/
def Par (u v : F.P) : Prop := (∃ x k, k + 1 < F.len x ∧ u = F.pk x k ∧ v = F.pk x (k+1)) ∨ ∃ x y, F.up y = some (.inr x) ∧ u = F.lst x ∧ v = F.pk y 0

/-- Links: one for every packet except the tip. -/
abbrev Lk : Type := {v : F.P // v ≠ F.pk F.x₀ 0}
def la (l : F.Lk) : ℤ ⊕ F.P := if l.1.2.1 = 0 then (match F.up l.1.1 with
  | some (.inl c) => .inl c
  | some (.inr y) => .inr (F.lst y)
  | none => .inl 0) else .inr (F.pk l.1.1 (l.1.2.1 - 1))
def lb (l : F.Lk) : F.P := l.1

variable {F}

theorem lb_inj : Function.Injective F.lb := Subtype.val_injective

theorem la_inr {l : F.Lk} {u : F.P} : F.la l = .inr u ↔ F.Par u (F.lb l) := by
  obtain ⟨v, hv⟩ := l
  obtain ⟨x, k, hk, rfl⟩ := pk_ex v
  show (if (F.pk x k).2.1 = 0 then _ else _) = _ ↔ F.Par u (F.pk x k)
  rw [pk_snd hk]
  rcases k with _ | k
  · rw [if_pos rfl]
    show (match F.up x with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0 : ℤ ⊕ F.P) = .inr u ↔ _
    constructor
    · intro h
      rcases h1 : F.up x with _ | c | y
      · rw [h1] at h; cases h
      · rw [h1] at h; cases h
      · rw [h1] at h; exact .inr ⟨y, x, h1, (Sum.inr.inj h).symm, rfl⟩
    · rintro (⟨x', k', h1, -, h3⟩ | ⟨x', y, h1, rfl, h3⟩)
      · exact absurd (pk_inj hk h1 h3).2 (by omega)
      · obtain rfl := (pk_inj hk (F.pos y) h3).1
        rw [h1]
  · rw [if_neg (Nat.succ_ne_zero k)]
    show (Sum.inr (F.pk x (k+1-1)) : ℤ ⊕ F.P) = .inr u ↔ _
    rw [Nat.add_sub_cancel]
    constructor
    · intro h; exact .inl ⟨x, k, hk, (Sum.inr.inj h).symm, rfl⟩
    · rintro (⟨x', k', h1, rfl, h3⟩ | ⟨x', y, h1, -, h3⟩)
      · obtain ⟨rfl, h4⟩ := pk_inj hk h1 h3
        rw [Nat.succ.inj h4]
      · exact absurd (pk_inj hk (F.pos y) h3).2 (Nat.succ_ne_zero k)

theorem la_inl {l : F.Lk} {c : ℤ} (h : F.la l = .inl c) : ∃ y, F.up y = some (.inl c) ∧ F.lb l = F.pk y 0 := by
  obtain ⟨v, hv⟩ := l
  obtain ⟨x, k, hk, rfl⟩ := pk_ex v
  have h : (if (F.pk x k).2.1 = 0 then (match F.up x with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0) else .inr (F.pk x ((F.pk x k).2.1 - 1)) : ℤ ⊕ F.P) = .inl c := h
  rw [pk_snd hk] at h
  rcases k with _ | k
  · rw [if_pos rfl] at h
    rcases h1 : F.up x with _ | c' | y
    · exact absurd (by rw [(F.top x).1 h1]) hv
    · rw [h1] at h; exact ⟨x, by rw [h1, Sum.inl.inj h], rfl⟩
    · rw [h1] at h; cases h
  · rw [if_neg (Nat.succ_ne_zero k)] at h; cases h

/-- Rank of a packet: strictly larger than the rank of its parent. -/
theorem par_rk [Fintype X] {u v : F.P} (h : F.Par u v) : F.rk u.1 * (∑ x, F.len x) + u.2.1 < F.rk v.1 * (∑ x, F.len x) + v.2.1 := by
  rcases h with ⟨x, k, h1, rfl, rfl⟩ | ⟨x, y, h1, rfl, rfl⟩
  · rw [pk_snd h1, pk_snd (by omega), pk_fst, pk_fst]; omega
  · have h2 := F.dec _ _ h1
    have h3 : F.len x ≤ ∑ x, F.len x := single_le_sum (f := F.len) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have h4 := F.pos x
    have h5 : (F.lst x).2.1 = F.len x - 1 := pk_snd (lst_lt x)
    rw [h5, pk_snd (F.pos y)]
    show F.rk x * _ + _ < F.rk y * _ + 0
    have h6 : (F.rk x + 1) * (∑ x, F.len x) ≤ F.rk y * (∑ x, F.len x) := Nat.mul_le_mul_right _ h2
    rw [add_mul, one_mul] at h6; omega

theorem par_ne_tip {u v : F.P} (h : F.Par u v) : v ≠ F.pk F.x₀ 0 := by
  rintro rfl
  rcases h with ⟨x, k, h1, -, h3⟩ | ⟨x, y, h1, -, h3⟩
  · exact absurd (pk_inj (F.pos _) h1 h3).2 (by omega)
  · obtain rfl := (pk_inj (F.pos _) (F.pos _) h3).1
    rw [(F.top _).2 rfl] at h1; cases h1

/-- The link of a parent and its child. -/
theorem lk_of {u v : F.P} (h : F.Par u v) : ∃ l, F.la l = .inr u ∧ F.lb l = v := ⟨⟨v, par_ne_tip h⟩, la_inr.2 h, rfl⟩

theorem par_uniq {u u' v : F.P} (h : F.Par u v) (h' : F.Par u' v) : u = u' := by
  obtain ⟨l, h1, h2⟩ := lk_of h
  subst h2
  exact Sum.inr.inj (h1.symm.trans (la_inr.2 h'))

theorem par_asymm [Fintype X] {u v : F.P} (h : F.Par u v) : ¬ F.Par v u := fun h' => absurd (par_rk h) (not_lt.2 (par_rk h').le)

theorem jn_iff {l : F.Lk} {u v : F.P} : Jn F.la F.lb l u v ↔ (F.Par u v ∧ F.lb l = v) ∨ (F.Par v u ∧ F.lb l = u) := by
  unfold Jn
  constructor
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    exacts [.inl ⟨la_inr.1 h1, rfl⟩, .inr ⟨la_inr.1 h1, rfl⟩]
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    exacts [.inl ⟨la_inr.2 h1, rfl⟩, .inr ⟨la_inr.2 h1, rfl⟩]

theorem jn_uq [Fintype X] {l l' : F.Lk} {u v : F.P} (h : Jn F.la F.lb l u v) (h' : Jn F.la F.lb l' u v) : l = l' := by
  rcases jn_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases jn_iff.1 h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact lb_inj (h2.trans h4.symm)
  · exact absurd h3 (par_asymm h1)
  · exact absurd h3 (par_asymm h1)
  · exact lb_inj (h2.trans h4.symm)

/-- A packet that is not the last of its unit has one child: the next one. -/
theorem par_in {x : X} {k : ℕ} (hk : k + 1 < F.len x) {v : F.P} : F.Par (F.pk x k) v ↔ v = F.pk x (k+1) := by
  constructor
  · rintro (⟨x', k', h1, h2, rfl⟩ | ⟨x', y, -, h2, -⟩)
    · obtain ⟨rfl, rfl⟩ := pk_inj (by omega) (by omega) h2; rfl
    · obtain ⟨rfl, h3⟩ := pk_inj (by omega) (lst_lt x') h2; omega
  · rintro rfl; exact .inl ⟨x, k, hk, rfl, rfl⟩

theorem par_lst {x : X} {v : F.P} : F.Par (F.lst x) v ↔ ∃ y, F.up y = some (.inr x) ∧ v = F.pk y 0 := by
  constructor
  · rintro (⟨x', k', h1, h2, rfl⟩ | ⟨x', y, h1, h2, rfl⟩)
    · obtain ⟨rfl, h3⟩ := pk_inj (lst_lt x) (by omega) h2; omega
    · obtain ⟨rfl, -⟩ := pk_inj (lst_lt x) (lst_lt x') h2; exact ⟨y, h1, rfl⟩
  · rintro ⟨y, h1, rfl⟩; exact .inr ⟨x, y, h1, rfl, rfl⟩

/-- **The packets form a rooted forest.** -/
theorem frs [Fintype X] {H N : ℕ} (hc : ∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N) :
    Frs H N F.la F.lb (F.pk F.x₀ 0) fun v => F.rk v.1 * (∑ x, F.len x) + v.2.1 where
  inj := lb_inj
  up := fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨l, h⟩ => h ▸ l.2⟩
  rk := fun l p h => par_rk (la_inr.1 h)
  con := fun l c h => by obtain ⟨y, h1, -⟩ := la_inl h; exact hc y c h1

theorem card_lk [Fintype X] : Fintype.card F.Lk + 1 = Fintype.card F.P := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card F.P := Fintype.card_pos_iff.2 ⟨F.pk F.x₀ 0⟩
  omega

end UF
end LargeTrees.LongChains
