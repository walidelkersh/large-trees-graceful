import LargeTrees.LongChains.Hubs.ColouringDefs

/-!
# Class 4: collisions of slots, the geometry

A slot that `z` touches (`Tch`) has a depth that is `a + 2v` or `a - 2v` up to a constant, where `v` is the label or the length of `z` and `a` is one of the few constants `aX` made of the hub labels. Near one end the sign is known.
**`rep_lab`**: from a label, **`rep_dist`**: from a length.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

variable {H K_hub W T σ : ℕ} {eHub : Fin K_hub → ℤ}

/-- Shifts between the slots that a hub pair touches. -/
def Off1 (eHub : Fin K_hub → ℤ) : Finset ℤ :=
  ({0} ∪ (univ.image eHub ∪ univ.image fun a => -eHub a)) ∪
  ((univ : Finset (Fin K_hub × Fin K_hub)).image (fun ab => eHub ab.1 + eHub ab.2) ∪ (univ : Finset (Fin K_hub × Fin K_hub)).image fun ab => eHub ab.1 - eHub ab.2)

theorem Off1_card (eHub : Fin K_hub → ℤ) : (Off1 eHub).card ≤ 2*(K_hub+1)^2 := by
  have c0 : (univ.image eHub).card ≤ K_hub := card_image_le.trans (by simp)
  have c1 : (univ.image fun a => -eHub a).card ≤ K_hub := card_image_le.trans (by simp)
  have c2 : ((univ : Finset (Fin K_hub × Fin K_hub)).image fun ab => eHub ab.1 + eHub ab.2).card ≤ K_hub*K_hub := card_image_le.trans (by simp)
  have c3 : ((univ : Finset (Fin K_hub × Fin K_hub)).image fun ab => eHub ab.1 - eHub ab.2).card ≤ K_hub*K_hub := card_image_le.trans (by simp)
  refine ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le ((card_union_le _ _).trans (Nat.add_le_add c0 c1)))) ((card_union_le _ _).trans (Nat.add_le_add c2 c3)))).trans ?_
  nlinarith

theorem off_zero : (0 : ℤ) ∈ Off1 eHub := mem_union_left _ (mem_union_left _ (mem_singleton_self _))
theorem off_pos (a) : eHub a ∈ Off1 eHub := mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
theorem off_add (a b) : eHub a + eHub b ∈ Off1 eHub := mem_union_right _ (mem_union_left _ (mem_image.2 ⟨(a, b), mem_univ _, rfl⟩))
theorem off_sub (a b) : eHub a - eHub b ∈ Off1 eHub := mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(a, b), mem_univ _, rfl⟩))

/-- Constant parts of the depths. -/
def aX (H : ℕ) (eHub : Fin K_hub → ℤ) : Finset ℤ := (Off1 eHub ×ˢ (({-1, 0, 1, 2} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ))).image fun p => p.2.2*(2*p.1) + p.2.1*(2*(H:ℤ)-1)

theorem aX_card (H : ℕ) (eHub : Fin K_hub → ℤ) : (aX H eHub).card ≤ 16*(K_hub+1)^2 := by
  refine card_image_le.trans ?_
  rw [card_product, card_product]
  have h1 : ({-1, 0, 1, 2} : Finset ℤ).card = 4 := by decide
  have h2 : ({1, -1} : Finset ℤ).card = 2 := by decide
  rw [h1, h2]; have := Off1_card eHub; omega

theorem mem_aX {α a : ℤ} (hα : α ∈ Off1 eHub) (h : (a = 2*α - (2*(H:ℤ)-1) ∨ a = 2*α ∨ a = 2*α + (2*(H:ℤ)-1) ∨ a = 2*α + 2*(2*(H:ℤ)-1)) ∨ (a = -(2*α) - (2*(H:ℤ)-1) ∨ a = -(2*α) ∨ a = -(2*α) + (2*(H:ℤ)-1) ∨ a = -(2*α) + 2*(2*(H:ℤ)-1))) :
    a ∈ aX H eHub := by
  unfold aX
  rcases h with (h | h | h | h) | (h | h | h | h)
  · exact mem_image.2 ⟨(α, -1, 1), by simp [hα], by rw [h]; ring⟩
  · exact mem_image.2 ⟨(α, 0, 1), by simp [hα], by rw [h]; ring⟩
  · exact mem_image.2 ⟨(α, 1, 1), by simp [hα], by rw [h]; ring⟩
  · exact mem_image.2 ⟨(α, 2, 1), by simp [hα], by rw [h]; ring⟩
  · exact mem_image.2 ⟨(α, -1, -1), by simp [hα], by rw [h]; ring⟩
  · exact mem_image.2 ⟨(α, 0, -1), by simp [hα], by rw [h]; ring⟩
  · exact mem_image.2 ⟨(α, 1, -1), by simp [hα], by rw [h]; ring⟩
  · exact mem_image.2 ⟨(α, 2, -1), by simp [hα], by rw [h]; ring⟩

/-- The depth `L` is `a + 2v` up to `M`. -/
def Rp (H : ℕ) (eHub : Fin K_hub → ℤ) (M : ℕ) (L v : ℕ) : Prop := ∃ a ∈ aX H eHub, (L:ℤ) ≤ a + 2*v + M ∧ a + 2*v ≤ (L:ℤ) + M
/-- The depth `L` is `a - 2v` up to `M`. -/
def Rm (H : ℕ) (eHub : Fin K_hub → ℤ) (M : ℕ) (L v : ℕ) : Prop := ∃ a ∈ aX H eHub, (L:ℤ) ≤ a - 2*v + M ∧ a - 2*v ≤ (L:ℤ) + M
/-- One of the two, with the sign known near the ends. -/
def Rs (H : ℕ) (eHub : Fin K_hub → ℤ) (σ M L v : ℕ) : Prop := (Rp H eHub M L v ∧ v + σ < H) ∨ (Rm H eHub M L v ∧ σ < v)

theorem Rs.lo {M L v : ℕ} (h : Rs H eHub σ M L v) (hv : v ≤ σ) : Rp H eHub M L v := h.elim And.left fun h => absurd h.2 (by omega)
theorem Rs.hi {M L v : ℕ} (h : Rs H eHub σ M L v) (hv : H ≤ v + σ) : Rm H eHub M L v := h.elim (fun h => absurd h.2 (by omega)) And.left

theorem Rp.of {α : ℤ} {M L v : ℕ} (hα : α ∈ Off1 eHub) (a : ℤ) (h : ((a = 2*α - (2*(H:ℤ)-1) ∨ a = 2*α ∨ a = 2*α + (2*(H:ℤ)-1) ∨ a = 2*α + 2*(2*(H:ℤ)-1)) ∨ (a = -(2*α) - (2*(H:ℤ)-1) ∨ a = -(2*α) ∨ a = -(2*α) + (2*(H:ℤ)-1) ∨ a = -(2*α) + 2*(2*(H:ℤ)-1))))
    (h' : (L:ℤ) ≤ a + 2*v + M ∧ a + 2*v ≤ (L:ℤ) + M) : Rp H eHub M L v := ⟨a, mem_aX hα h, h'⟩
theorem Rm.of {α : ℤ} {M L v : ℕ} (hα : α ∈ Off1 eHub) (a : ℤ) (h : ((a = 2*α - (2*(H:ℤ)-1) ∨ a = 2*α ∨ a = 2*α + (2*(H:ℤ)-1) ∨ a = 2*α + 2*(2*(H:ℤ)-1)) ∨ (a = -(2*α) - (2*(H:ℤ)-1) ∨ a = -(2*α) ∨ a = -(2*α) + (2*(H:ℤ)-1) ∨ a = -(2*α) + 2*(2*(H:ℤ)-1))))
    (h' : (L:ℤ) ≤ a - 2*v + M ∧ a - 2*v ≤ (L:ℤ) + M) : Rm H eHub M L v := ⟨a, mem_aX hα h, h'⟩

/-- Both halves of `ldep`. -/
theorem ldep_or (x : ℕ) (hx : x < H) : ((ldep H x : ℤ) = 2*x ∧ 2*x < H) ∨ ((ldep H x : ℤ) = 2*(H:ℤ)-1-2*x ∧ H ≤ 2*x) := by
  unfold ldep; split_ifs <;> omega

/-- Slots near `v` itself. -/
theorem rs_near (hσ : 2*σ + 4*T + 10 ≤ H) {M L v : ℕ} (hv : v < H) (h : L ≤ ldep H v + M ∧ ldep H v ≤ L + M) : Rs H eHub σ M L v := by
  rcases ldep_or v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨Rp.of off_zero 0 (.inl (.inr (.inl (by ring)))) (by omega), by omega⟩
  · exact .inr ⟨Rm.of off_zero (2*(H:ℤ)-1) (.inl (.inr (.inr (.inl (by ring))))) (by omega), by omega⟩

/-- Hub labels lie outside the window; a hub in the start may have a negative label. -/
abbrev Out (H T W : ℕ) (e : ℤ) : Prop := (T + W ≤ e ∧ e < H) ∨ (-(T:ℤ) < e ∧ e < T)

/-- Length from a hub to a label near `v`. -/
theorem rs_len (hH : W + 2*T = H) (hσ : 2*σ + 4*T + 10 ≤ H) {a : Fin K_hub} (ha : Out H T W (eHub a)) {v q w : ℕ} (hv : v < H) (hq : T ≤ q ∧ q < T + W) (hw : (w:ℤ) = ((q:ℤ) - eHub a).natAbs)
    (h : ldep H q ≤ ldep H v + 4 ∧ ldep H v ≤ ldep H q + 4) : Rs H eHub σ 6 (ldep H w) v := by
  have hwH : w < H := by omega
  have cv := ldep_or v hv
  have cq := ldep_or q (by omega : q < H)
  have cw := ldep_or w hwH
  rcases ha with ha | ha
  · have e1 : (w:ℤ) = eHub a - q := by omega
    clear hw
    rcases cv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases cq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cw with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact .inr ⟨Rm.of (off_pos a) (2*eHub a) (.inl (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (-(2*eHub a) + (2*(H:ℤ)-1)) (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (2*eHub a - (2*(H:ℤ)-1)) (.inl (.inl rfl)) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (-(2*eHub a) + 2*(2*(H:ℤ)-1)) (.inr (.inr (.inr (.inr rfl)))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (2*eHub a - (2*(H:ℤ)-1)) (.inl (.inl rfl)) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (-(2*eHub a) + 2*(2*(H:ℤ)-1)) (.inr (.inr (.inr (.inr rfl)))) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (2*eHub a) (.inl (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (-(2*eHub a) + (2*(H:ℤ)-1)) (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
  · have e1 : (w:ℤ) = q - eHub a := by omega
    clear hw
    rcases cv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases cq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cw with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact .inl ⟨Rp.of (off_pos a) (-(2*eHub a)) (.inr (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (2*eHub a + (2*(H:ℤ)-1)) (.inl (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (-(2*eHub a) + (2*(H:ℤ)-1)) (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (2*eHub a) (.inl (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (-(2*eHub a) + (2*(H:ℤ)-1)) (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (2*eHub a) (.inl (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (-(2*eHub a)) (.inr (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (2*eHub a + (2*(H:ℤ)-1)) (.inl (.inr (.inr (.inl rfl)))) (by omega), by omega⟩

/-- Label with a given length to a hub. -/
theorem rs_end (hH : W + 2*T = H) (hσ : 2*σ + 4*T + 10 ≤ H) {a : Fin K_hub} (ha : Out H T W (eHub a)) {d p L : ℕ} (hp : T ≤ p ∧ p < T + W) (hd : (d:ℤ) = ((p:ℤ) - eHub a).natAbs)
    (h : L ≤ ldep H p + 3 ∧ ldep H p ≤ L + 3) : Rs H eHub σ 6 L d := by
  have cp := ldep_or p (by omega : p < H)
  rcases ha with ha | ha
  · have e1 : (d:ℤ) = eHub a - p := by omega
    clear hd
    rcases cp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨Rm.of (off_pos a) (2*eHub a) (.inl (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inl ⟨Rp.of (off_pos a) (-(2*eHub a) + (2*(H:ℤ)-1)) (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
  · have e1 : (d:ℤ) = p - eHub a := by omega
    clear hd
    rcases cp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨Rp.of (off_pos a) (2*eHub a) (.inl (.inr (.inl rfl))) (by omega), by omega⟩
    · exact .inr ⟨Rm.of (off_pos a) (-(2*eHub a) + (2*(H:ℤ)-1)) (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩

macro "end2" α:term : tactic => `(tactic| first
  | exact .inl ⟨Rp.of $α _ (.inl (.inr (.inl rfl))) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inl (.inr (.inl rfl))) (by omega), by omega⟩
  | exact .inl ⟨Rp.of $α _ (.inl (.inl rfl)) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inl (.inl rfl)) (by omega), by omega⟩
  | exact .inl ⟨Rp.of $α _ (.inl (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inl (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
  | exact .inl ⟨Rp.of $α _ (.inl (.inr (.inr (.inr rfl)))) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inl (.inr (.inr (.inr rfl)))) (by omega), by omega⟩
  | exact .inl ⟨Rp.of $α _ (.inr (.inr (.inl rfl))) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inr (.inr (.inl rfl))) (by omega), by omega⟩
  | exact .inl ⟨Rp.of $α _ (.inr (.inl rfl)) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inr (.inl rfl)) (by omega), by omega⟩
  | exact .inl ⟨Rp.of $α _ (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inr (.inr (.inr (.inl rfl)))) (by omega), by omega⟩
  | exact .inl ⟨Rp.of $α _ (.inr (.inr (.inr (.inr rfl)))) (by omega), by omega⟩
  | exact .inr ⟨Rm.of $α _ (.inr (.inr (.inr (.inr rfl)))) (by omega), by omega⟩)

/-- Rival with the same length, from a label near `v`. -/
theorem rs_riv (hH : W + 2*T = H) (hσ : 2*σ + 4*T + 10 ≤ H) {a b : Fin K_hub} (ha : Out H T W (eHub a)) (hb : Out H T W (eHub b)) {v p q L : ℕ} (hv : v < H) (hp : T ≤ p ∧ p < T + W) (hq : T ≤ q ∧ q < T + W)
    (h : ldep H p ≤ ldep H v + 2 ∧ ldep H v ≤ ldep H p + 2) (he : ((q:ℤ) - eHub b).natAbs = ((p:ℤ) - eHub a).natAbs) (hL : L ≤ ldep H q + 1 ∧ ldep H q ≤ L + 1) : Rs H eHub σ 6 L v := by
  have key : (q:ℤ) = p + (eHub b - eHub a) ∨ (q:ℤ) = eHub b + eHub a - p := by omega
  have cs := ldep_or v hv
  have cp := ldep_or p (by omega : p < H)
  have cq := ldep_or q (by omega : q < H)
  clear he
  rcases key with e | e
  · rcases cs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases cp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cq with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;> first | (exfalso; omega) | end2 (off_sub b a)
  · rcases cs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases cp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cq with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;> first | (exfalso; omega) | end2 (off_add b a)

set_option maxHeartbeats 1000000 in
/-- Length from a hub to a rival that touches, from a length. -/
theorem rs_far (hH : W + 2*T = H) (hσ : 2*σ + 4*T + 10 ≤ H) {a b : Fin K_hub} (ha : Out H T W (eHub a)) (hb : Out H T W (eHub b)) {d p q w : ℕ} (hp : T ≤ p ∧ p < T + W) (hq : T ≤ q ∧ q < T + W)
    (hd : (d:ℤ) = ((p:ℤ) - eHub a).natAbs) (h : ldep H q ≤ ldep H p + 2 ∧ ldep H p ≤ ldep H q + 2) (hw : (w:ℤ) = ((q:ℤ) - eHub b).natAbs) : Rs H eHub σ 6 (ldep H w) d := by
  have cp := ldep_or p (by omega : p < H)
  have cq := ldep_or q (by omega : q < H)
  have cw := ldep_or w (by omega : w < H)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have e1 : (d:ℤ) = eHub a - p := by omega
    have e2 : (w:ℤ) = eHub b - q := by omega
    clear hd hw
    rcases cp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cq with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases cw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | (exfalso; omega) | end2 (off_sub a b) | end2 (off_add a b)
  · have e1 : (d:ℤ) = eHub a - p := by omega
    have e2 : (w:ℤ) = q - eHub b := by omega
    clear hd hw
    rcases cp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cq with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases cw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | end2 (off_sub a b) | end2 (off_add a b)
  · have e1 : (d:ℤ) = p - eHub a := by omega
    have e2 : (w:ℤ) = eHub b - q := by omega
    clear hd hw
    rcases cp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cq with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases cw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | (exfalso; omega) | end2 (off_sub a b) | end2 (off_add a b)
  · have e1 : (d:ℤ) = p - eHub a := by omega
    have e2 : (w:ℤ) = q - eHub b := by omega
    clear hd hw
    rcases cp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases cq with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases cw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | end2 (off_sub a b) | end2 (off_add a b)

variable (eHub) in
/-- Slots of a rival `q` of `p` (or of `p`): gadget labels or the length. -/
def Riv (p q : Fin K_hub × Fin H) (w : ℕ) : Prop :=
  ((ldep H q.2 ≤ ldep H p.2 + 2 ∧ ldep H p.2 ≤ ldep H q.2 + 2) ∨ hubDist (eHub q.1) q.2 = hubDist (eHub p.1) p.2) ∧ ((ldep H w ≤ ldep H q.2 + 1 ∧ ldep H q.2 ≤ ldep H w + 1) ∨ w = hubDist (eHub q.1) q.2)

/-- **From a label.** -/
theorem rep_lab (hH : W + 2*T = H) (hσ : 2*σ + 4*T + 10 ≤ H) (hHub : ∀ a, Out H T W (eHub a)) {p q : Fin K_hub × Fin H} (hp : T ≤ p.2.1 ∧ p.2.1 < T + W) (hq : T ≤ q.2.1 ∧ q.2.1 < T + W) {v w : ℕ} (hv : v < H)
    (h : ldep H p.2 ≤ ldep H v + 2 ∧ ldep H v ≤ ldep H p.2 + 2) (hr : Riv eHub p q w) : Rs H eHub σ 6 (ldep H w) v := by
  obtain ⟨h1, h2⟩ := hr
  unfold hubDist at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact rs_near hσ hv (by omega)
  · exact rs_len hH hσ (hHub q.1) hv hq (by omega) (by omega)
  · exact rs_riv hH hσ (hHub p.1) (hHub q.1) hv hp hq h h1 h2
  · exact rs_len hH hσ (hHub p.1) hv hp (by omega) (by omega)

/-- **From a length.** -/
theorem rep_dist (hH : W + 2*T = H) (hσ : 2*σ + 4*T + 10 ≤ H) (hHub : ∀ a, Out H T W (eHub a)) {p q : Fin K_hub × Fin H} (hp : T ≤ p.2.1 ∧ p.2.1 < T + W) (hq : T ≤ q.2.1 ∧ q.2.1 < T + W) {d w : ℕ}
    (hd : hubDist (eHub p.1) p.2 = d) (hr : Riv eHub p q w) : Rs H eHub σ 6 (ldep H w) d := by
  obtain ⟨h1, h2⟩ := hr
  unfold hubDist at h1 h2 hd
  have hdH : d < H := by have := hHub p.1; unfold Out at this; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact rs_end hH hσ (hHub p.1) hp (by omega) (by omega)
  · exact rs_far hH hσ (hHub p.1) (hHub q.1) hp hq (by omega) h1 (by omega)
  · exact rs_end hH hσ (hHub q.1) hq (by omega) (by omega)
  · rw [h2, h1, hd]; exact rs_near hσ hdH (by omega)

/-! ### Finite sets of solutions -/

/-- `m` with `|a₁ - a₂ + k m + c| ≤ N` for some `a₁, a₂`. -/
def solS (H : ℕ) (eHub : Fin K_hub → ℤ) (S : ℤ → Finset ℤ) : Finset ℤ := (aX H eHub ×ˢ aX H eHub).biUnion fun p => S (p.1 - p.2)

theorem solS_card (S : ℤ → Finset ℤ) (n : ℕ) (hS : ∀ m, (S m).card ≤ n) : (solS H eHub S).card ≤ 256*(K_hub+1)^4*n := by
  refine (card_biUnion_le_card_mul _ _ n fun p _ => hS _).trans (Nat.mul_le_mul_right n ?_)
  rw [card_product]
  calc _ ≤ (16*(K_hub+1)^2) * (16*(K_hub+1)^2) := Nat.mul_le_mul (aX_card H eHub) (aX_card H eHub)
    _ = _ := by ring

theorem mem_solS {S : ℤ → Finset ℤ} {a₁ a₂ m : ℤ} (h1 : a₁ ∈ aX H eHub) (h2 : a₂ ∈ aX H eHub) (h : m ∈ S (a₁ - a₂)) : m ∈ solS H eHub S :=
  mem_biUnion.2 ⟨(a₁, a₂), mem_product.2 ⟨h1, h2⟩, h⟩

/-- Labels `e` for which equal signs collide. -/
def badE (H : ℕ) (eHub : Fin K_hub → ℤ) (N : ℕ) : Finset ℤ := solS H eHub fun m => Icc ((-m-N)/2) ((-m+N)/2)

theorem badE_card (H : ℕ) (eHub : Fin K_hub → ℤ) (N : ℕ) : (badE H eHub N).card ≤ 256*(K_hub+1)^4*(N+1) :=
  solS_card _ (N+1) fun m => by rw [Int.card_Icc]; omega

theorem tz1_near {w₁ w₂ : Fin 4 × Fin H} (h : ¬ Disjoint (tz1 w₁) (tz1 w₂)) : ldep H w₁.2.1 ≤ ldep H w₂.2.1 + 6 ∧ ldep H w₂.2.1 ≤ ldep H w₁.2.1 + 6 := by
  obtain ⟨i, h1, h2⟩ := not_disjoint_iff.1 h
  have a1 := (mem_filter.1 (fi_an h1).2).2
  have a2 := (mem_filter.1 (fi_an h2).2).2
  omega

end LargeTrees.LongChains
