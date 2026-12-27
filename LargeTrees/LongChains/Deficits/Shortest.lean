import LargeTrees.LongChains.Labelling.Partial

/-!
# Classes 3/4: the shortest deficits, with free labels for the repairs

A path alone needs all labels of depth `≤ K/2` for the deficits `1, …, K`, and nothing stays free for the repairs just above `K`. **`odd_part`**: the path pays the odd deficits and `2c`, `2c+2`, spikes (packets with a contact, and gadget sides) pay the other
even deficits up to `2s`. The spike labels are then at least 2 apart. The path uses only even low depths, except `c` or `c+1`.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Packets of the forced part: tip, path, spikes with their sides. -/
inductive Fx
  | t : Fx
  | z (k : ℕ) : Fx
  | g (i : ℕ) (σ : Option Bool) : Fx

/-- Depth of the path packet `k`: the depths `c` and `c+1` are used at both ends. -/
def pdp (c k : ℕ) : ℕ := if k ≤ c then k else if k ≤ c+2 then k-1 else k-2

/-- Labels of the forced part. `y`: tip; `x i`: spike `i`. -/
def flb (H c y : ℕ) (x : ℕ → ℕ) : Fx → ℕ
  | .t => y
  | .z k => if k % 2 = 0 then pdp c k else H - pdp c k
  | .g i none => x i
  | .g i (some true) => H - x i
  | .g i (some false) => H - 1 - x i

/-- Packets that are used. Spike `i` pays the deficit `2i+2`. -/
def fok (s c : ℕ) : Fx → Prop
  | .t => True
  | .z k => k ≤ s+2
  | .g i _ => i < s ∧ i+1 ≠ c ∧ i ≠ c

/-- Deficit of the link between the path packets `k` and `k+1`. -/
def pdf (c k : ℕ) : ℕ := if k < c then 2*k+1 else if k = c then 2*c else if k = c+1 then 2*c+1 else if k = c+2 then 2*c+2 else 2*k-3

theorem pdp_add {c : ℕ} (hc : 1 ≤ c) (k : ℕ) : pdp c k + pdp c (k+1) = pdf c k := by
  unfold pdp pdf; split_ifs <;> omega

theorem pdp_le {s c k : ℕ} (hc : c+1 ≤ s) (hk : k ≤ s+2) : pdp c k ≤ s := by
  unfold pdp; split_ifs <;> omega

theorem pdf_dist {H s c k : ℕ} (hc : 1 ≤ c ∧ c+1 ≤ s) (hH : 4*s + 8 ≤ H) (hk : k < s+2) :
    (((if k % 2 = 0 then pdp c k else H - pdp c k : ℕ) : ℤ) - (if (k+1) % 2 = 0 then pdp c (k+1) else H - pdp c (k+1) : ℕ)).natAbs + pdf c k = H := by
  have h1 := pdp_add hc.1 k; have h2 := pdp_le hc.2 hk.le; have h3 := pdp_le hc.2 (show k+1 ≤ s+2 by omega)
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_pos h, if_neg (by omega)]; omega
  · rw [if_neg (by omega), if_pos (by omega)]; omega

theorem pdf_inj {c k k' : ℕ} (hc : 1 ≤ c) (h : pdf c k = pdf c k') : k = k' := by
  unfold pdf at h; split_ifs at h <;> omega

theorem pdf_ne {c k j : ℕ} (h : pdf c k = 2*j+2) : j+1 = c ∨ j = c := by
  unfold pdf at h; split_ifs at h <;> omega

theorem pdf_bd {s c k : ℕ} (hc : 1 ≤ c ∧ c+1 ≤ s) (hk : k < s+2) : 0 < pdf c k ∧ pdf c k ≤ 2*s := by
  unfold pdf; split_ifs <;> omega

theorem pdf_sur {s c h : ℕ} (hc : 1 ≤ c ∧ c+1 ≤ s) (h1 : h ≤ 2*s) (g : h % 2 = 1 ∨ h = 2*c ∨ h = 2*c+2) : ∃ k < s+2, pdf c k = h := by
  unfold pdf
  by_cases g1 : h = 2*c
  · exact ⟨c, by omega, by rw [if_neg (by omega), if_pos rfl, g1]⟩
  by_cases g2 : h = 2*c+2
  · exact ⟨c+2, by omega, by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, g2]⟩
  by_cases g3 : h < 2*c
  · exact ⟨h/2, by omega, by rw [if_pos (by omega)]; omega⟩
  by_cases g4 : h = 2*c+1
  · exact ⟨c+1, by omega, by rw [if_neg (by omega), if_neg (by omega), if_pos rfl, g4]⟩
  · exact ⟨(h+3)/2, by omega, by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega⟩

set_option maxHeartbeats 1000000 in
/-- **The shortest deficits.** -/
theorem odd_part {V 𝓛 : Type} {H s c y : ℕ} {x : ℕ → ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V} {W : Fx → V} (hS : ∀ v, v ∈ S ↔ ∃ p, fok s c p ∧ W p = v) (hW : ∀ p p', fok s c p → fok s c p' → W p = W p' → p = p') (hc : 1 ≤ c ∧ c+1 ≤ s) (hH : 4*s + 8 ≤ H)
    {ed : ℕ → 𝓛} (he : ∀ k < s+2, (a (ed k) = .inr (W (.z k)) ∧ b (ed k) = W (.z (k+1))) ∨ (a (ed k) = .inr (W (.z (k+1))) ∧ b (ed k) = W (.z k)))
    {sl : ℕ → 𝓛} {ct : ℕ → ℤ} (hs : ∀ i, fok s c (.g i none) → a (sl i) = .inl (ct i) ∧ b (sl i) = W (.g i none) ∧ (ct i - x i).natAbs + (2*i+2) = H)
    (hl : ∀ l, Ins a b S l → (∃ k < s+2, l = ed k) ∨ ∃ i, fok s c (.g i none) ∧ l = sl i) (hx : ∀ i < s, s < x i ∧ x i + s + 1 < H) (gap : ∀ i < s, ∀ j < s, i < j → x i + 2 ≤ x j ∨ x j + 2 ≤ x i)
    (half : (∀ i < s, 2*x i + 2 ≤ H) ∨ ∀ i < s, H + 2 ≤ 2*x i) (hy : s < y ∧ y + s < H) (hy' : ∀ i, fok s c (.g i none) → y ≠ x i ∧ y ≠ H - x i ∧ y ≠ H - 1 - x i) :
    ∃ q, Part H a b S q ∧ (∀ p, fok s c p → q (W p) = flb H c y x p) ∧ (∀ h, 0 < h → h ≤ 2*s → ∃ l, Ins a b S l ∧ llen a b q l + h = H) ∧ ∀ l, Ins a b S l → H ≤ llen a b q l + 2*s := by
  obtain ⟨q, hq⟩ : ∃ q : V → ℕ, q = fun v => if h : ∃ p, fok s c p ∧ W p = v then flb H c y x h.choose else 0 := ⟨_, rfl⟩
  have e1 : ∀ p, fok s c p → q (W p) = flb H c y x p := fun p hp => by
    have h : ∃ p', fok s c p' ∧ W p' = W p := ⟨p, hp, rfl⟩
    rw [hq]; dsimp only; rw [dif_pos h, hW _ _ h.choose_spec.1 hp h.choose_spec.2]
  have lt : ∀ p, fok s c p → flb H c y x p < H := fun p hp => by
    rcases p with _ | k | ⟨i, _ | _ | _⟩
    · show y < H; omega
    · have hp : k ≤ s+2 := hp
      show (if k % 2 = 0 then pdp c k else H - pdp c k) < H
      unfold pdp; split_ifs <;> omega
    all_goals have := hx i hp.1
    · show x i < H; omega
    · show H - 1 - x i < H; omega
    · show H - x i < H; omega
  -- different labels
  have zz : ∀ k ≤ s+2, ∀ k' ≤ s+2, flb H c y x (.z k) = flb H c y x (.z k') → k = k' := fun k hk k' hk' e => by
    have e : (if k % 2 = 0 then pdp c k else H - pdp c k) = if k' % 2 = 0 then pdp c k' else H - pdp c k' := e
    unfold pdp at e; split_ifs at e <;> omega
  have zd : ∀ k ≤ s+2, flb H c y x (.z k) ≤ s ∨ H ≤ flb H c y x (.z k) + s := fun k hk => by
    show (if k % 2 = 0 then pdp c k else H - pdp c k) ≤ s ∨ H ≤ (if k % 2 = 0 then pdp c k else H - pdp c k) + s
    unfold pdp; split_ifs <;> omega
  have gd : ∀ i < s, ∀ σ, s < flb H c y x (.g i σ) ∧ flb H c y x (.g i σ) + s < H := fun i hi σ => by
    have := hx i hi
    rcases σ with _ | _ | _
    · show s < x i ∧ x i + s < H; omega
    · show s < H - 1 - x i ∧ H - 1 - x i + s < H; omega
    · show s < H - x i ∧ H - x i + s < H; omega
  have gg : ∀ i < s, ∀ j < s, ∀ σ τ, flb H c y x (.g i σ) = flb H c y x (.g j τ) → i = j ∧ σ = τ := fun i hi j hj σ τ e => by
    have h1 := hx i hi; have h2 := hx j hj
    have h3 : i = j ∨ (x i + 2 ≤ x j ∨ x j + 2 ≤ x i) := by
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact .inr (gap i hi j hj h)
      · exact .inl h
      · exact .inr (gap j hj i hi h).symm
    have h4 : (2*x i + 2 ≤ H ∧ 2*x j + 2 ≤ H) ∨ (H + 2 ≤ 2*x i ∧ H + 2 ≤ 2*x j) := half.imp (fun h => ⟨h i hi, h j hj⟩) fun h => ⟨h i hi, h j hj⟩
    rcases h3 with rfl | h3
    · refine ⟨rfl, ?_⟩
      rcases σ with _ | _ | _ <;> rcases τ with _ | _ | _ <;> first | rfl | (exfalso; simp only [flb] at e; omega)
    · exfalso
      rcases σ with _ | _ | _ <;> rcases τ with _ | _ | _ <;> simp only [flb] at e <;> omega
  have tg : ∀ i σ, fok s c (.g i σ) → y ≠ flb H c y x (.g i σ) := fun i σ hi => by
    obtain ⟨h1, h2, h3⟩ := hy' i hi
    rcases σ with _ | _ | _; exacts [h1, h3, h2]
  have inj : ∀ p p', fok s c p → fok s c p' → flb H c y x p = flb H c y x p' → p = p' := fun p p' hp hp' e => by
    rcases p with _ | k | ⟨i, σ⟩ <;> rcases p' with _ | k' | ⟨j, τ⟩
    · rfl
    · have := zd k' hp'; have e : y = _ := e; omega
    · exact absurd e (tg j τ hp')
    · have := zd k hp; have e : _ = y := e; omega
    · rw [zz k hp k' hp' e]
    · have := zd k hp; have := gd j hp'.1 τ; omega
    · exact absurd e.symm (tg i σ hp)
    · have := zd k' hp'; have := gd i hp.1 σ; omega
    · obtain ⟨rfl, rfl⟩ := gg i hp.1 j hp'.1 σ τ e; rfl
  -- lengths
  have e3 : ∀ k < s+2, llen a b q (ed k) + pdf c k = H := fun k hk => by
    have h1 := e1 (.z k) (show k ≤ s+2 by omega); have h2 := e1 (.z (k+1)) (show k+1 ≤ s+2 by omega)
    have h1 : q (W (.z k)) = if k % 2 = 0 then pdp c k else H - pdp c k := h1
    have h2 : q (W (.z (k+1))) = if (k+1) % 2 = 0 then pdp c (k+1) else H - pdp c (k+1) := h2
    have key : ((q (W (.z k)) : ℤ) - q (W (.z (k+1)))).natAbs + pdf c k = H := by
      rw [h1, h2]; exact pdf_dist hc hH hk
    unfold llen
    rcases he k hk with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1, g2]
    · exact key
    · show ((q (W (.z (k+1))) : ℤ) - q (W (.z k))).natAbs + pdf c k = H; omega
  have e4 : ∀ i, fok s c (.g i none) → llen a b q (sl i) + (2*i+2) = H := fun i hi => by
    obtain ⟨g1, g2, g3⟩ := hs i hi
    unfold llen; rw [g1, g2]
    show (ct i - (q (W (.g i none)) : ℤ)).natAbs + _ = H
    rw [e1 _ hi]; exact g3
  have mz : ∀ k ≤ s+2, W (.z k) ∈ S := fun k hk => (hS _).2 ⟨.z k, hk, rfl⟩
  have i3 : ∀ k < s+2, Ins a b S (ed k) := fun k hk => by
    rcases he k hk with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact ⟨fun v hv => Sum.inr.inj (g1.symm.trans hv) ▸ mz k hk.le, g2 ▸ mz (k+1) hk⟩
    · exact ⟨fun v hv => Sum.inr.inj (g1.symm.trans hv) ▸ mz (k+1) hk, g2 ▸ mz k hk.le⟩
  have i4 : ∀ i, fok s c (.g i none) → Ins a b S (sl i) := fun i hi => by
    obtain ⟨g1, g2, -⟩ := hs i hi
    exact ⟨fun v hv => (by rw [g1] at hv; cases hv), g2 ▸ (hS _).2 ⟨_, hi, rfl⟩⟩
  have d0 : ∀ k < s+2, 0 < pdf c k ∧ pdf c k ≤ 2*s := fun k hk => pdf_bd hc hk
  refine ⟨q, ⟨fun v => ?_, fun v hv w hw e => ?_, fun l h => ?_, fun l h l' h' e => ?_⟩, e1, fun h h0 h1 => ?_, fun l h => ?_⟩
  · by_cases h : ∃ p, fok s c p ∧ W p = v
    · obtain ⟨p, hp, rfl⟩ := h; rw [e1 p hp]; exact lt p hp
    · rw [hq]; dsimp only; rw [dif_neg h]; omega
  · obtain ⟨p, hp, rfl⟩ := (hS v).1 hv; obtain ⟨p', hp', rfl⟩ := (hS w).1 hw
    rw [e1 p hp, e1 p' hp'] at e; rw [inj p p' hp hp' e]
  · rcases hl l h with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
    · have := e3 k hk; have := d0 k hk; omega
    · have := e4 i hi; have := hi.1; omega
  · have e : llen a b q l = llen a b q l' := e
    rcases hl l h with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hl l' h' with ⟨k', hk', rfl⟩ | ⟨j, hj, rfl⟩
    · have g1 := e3 k hk; have g2 := e3 k' hk'
      have g3 : pdf c k = pdf c k' := by omega
      rw [pdf_inj hc.1 g3]
    · exfalso
      have g1 := e3 k hk; have g2 := e4 j hj; obtain ⟨g4, g5, g6⟩ := hj
      have g3 : pdf c k = 2*j+2 := by omega
      exact (pdf_ne g3).elim g5 g6
    · exfalso
      have g1 := e3 k' hk'; have g2 := e4 i hi; obtain ⟨g4, g5, g6⟩ := hi
      have g3 : pdf c k' = 2*i+2 := by omega
      exact (pdf_ne g3).elim g5 g6
    · have g1 := e4 i hi; have g2 := e4 j hj
      rw [show i = j by omega]
  · by_cases g : h % 2 = 1 ∨ h = 2*c ∨ h = 2*c+2
    · obtain ⟨k, hk, h2⟩ := pdf_sur hc h1 g
      exact ⟨ed k, i3 k hk, h2 ▸ e3 k hk⟩
    · push_neg at g
      have hi : fok s c (.g (h/2-1) none) := ⟨by omega, by omega, by omega⟩
      exact ⟨sl (h/2-1), i4 _ hi, by have := e4 _ hi; omega⟩
  · rcases hl l h with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
    · have := e3 k hk; have := d0 k hk; omega
    · have := e4 i hi; have := hi.1; omega

end LargeTrees.LongChains
