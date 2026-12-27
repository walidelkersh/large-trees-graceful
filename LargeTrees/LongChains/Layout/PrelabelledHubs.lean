import LargeTrees.LongChains.Hubs.PrelabelledHubs
import LargeTrees.LongChains.Layout.ForcedPart
import LargeTrees.LongChains.Layout.Roles

/-!
# Classes 3/4: hubs labelled in advance in a layout

`Lay.Fr`: the forced packets are the part of the start (`Zs`, see `Lay.Fz`) and hubs `W (i, none)` with their sides `W (i, some σ)`; the links between hubs form a forest `up` whose ends alternate (`lw`).
**`Lay.Fr.fst`**: labels of all forced packets (`Fst`), from `Lay.Fz.fst` and `Fst.add`. **`Lay.Fr.cts`**: the links from main packets to hubs satisfy `Cts`, if they are few altogether and few at every hub.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

section
variable {V 𝓛 R J₀ St : Type} [Fintype V] [Fintype R] [Fintype J₀] {q L : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {mk : V → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)} {S₀ : Finset V} {q₀ : V → ℕ}

omit [Fintype V] [Fintype R] [Fintype J₀] in
theorem conF_some (hi : ∀ l c, a l = .inl c → mk (b l) = none) {ρ : R} {i : J₀} {e : ℤ} (h : conF a b mk S₀ q₀ ρ i = some e) : ∃ l w v, w ∈ S₀ ∧ Jn a b l w v ∧ mk v = some (ρ, .inl i, none) ∧ (q₀ w : ℤ) = e := by
  unfold conF at h
  split_ifs at h with h1
  obtain ⟨v, h3, ⟨h4, h5, h6⟩ | ⟨z, h2, h5, h4⟩⟩ := h1.choose_spec
  · obtain ⟨c, h6⟩ := Sum.isLeft_iff.1 h6
    have h7 := hi _ c (h4.trans h6)
    rw [h5, h3] at h7; cases h7
  · exact ⟨_, z, v, h2, h4, h3, by rw [h5] at h; exact Option.some.inj h⟩

omit [Fintype V] in
/-- `Fst.add` for a set `S` given by its members. -/
theorem Fst.add' {Θ : Type} [Fintype Θ] {H s X X₂ y o : ℕ} {Y : Finset ℕ} {S₁ S : Finset V} {q₁ : V → ℕ} (f : Fst H s X X₂ y o Y ∅ ∅ a b S₁ q₁) {W : Θ × Option Bool → V} (hS : ∀ v, v ∈ S ↔ v ∈ S₁ ∨ ∃ x, W x = v) (wi : Function.Injective W) (wS : ∀ x, W x ∉ S₁) (rk : Θ → ℕ) (up : Θ → ℤ ⊕ Θ) (lw : Θ → Bool)
    (hr : ∀ i j, up i = .inr j → rk j < rk i ∧ lw i = !lw j) {N : ℕ} (hN : ∀ i c, up i = .inl c → -(N:ℤ) ≤ c ∧ c ≤ N) (hb : ∀ l l', b l = b l' → l = l')
    (hl : ∀ l, Ins a b S l → Ins a b S₁ l ∨ ∃ i, b l = W (i, none) ∧ ((∃ j, a l = .inr (W (j, none)) ∧ up i = .inr j) ∨ ∃ c : ℤ, (a l = .inl c ∨ ∃ u ∈ S₁, a l = .inr u ∧ c = q₁ u) ∧ up i = .inl (if lw i then c - H else -c)))
    {L M : ℕ} (hM : 4*S₁.card + 4*Fintype.card Θ < M) (hL : X₂ + N + 2*s + 1 ≤ L) (hLM : 10*(L+M) < H) (hL3 : L + M ≤ 3*X₂) :
    ∃ q₀, ∃ Y₂ Z₂ : Finset ℕ, Fst H s X X₂ y o Y Y₂ Z₂ a b S q₀ ∧ Y₂.card + 2*Z₂.card ≤ 5*Fintype.card Θ ∧ (∀ v ∈ S₁, q₀ v = q₁ v) ∧
      (∀ i, q₀ (W (i, some true)) + q₀ (W (i, none)) = H ∧ q₀ (W (i, some false)) + q₀ (W (i, none)) + 1 = H) ∧
      ∀ i, (L ≤ q₀ (W (i, none)) ∧ q₀ (W (i, none)) < L+M) ∨ (H < q₀ (W (i, none)) + (L+M) ∧ q₀ (W (i, none)) + L ≤ H) := by
  obtain rfl : S = S₁ ∪ univ.image W := by ext v; rw [hS, mem_union, mem_image]; simp only [mem_univ, true_and]
  exact f.add wi wS rk up lw hr hN hb hl hM hL hLM hL3

/-- **Links to labels fixed in advance.** `nL`: links altogether, `dm`: links of one packet. -/
theorem cts_of (hi : ∀ l c, a l = .inl c → mk (b l) = none) {u b' T H : ℕ} {g : Fin H → Option (Fin H)} {p₀ c z : ℝ} {nL dm : ℕ} (hb : 0 < b') (inj : ∀ v ∈ S₀, ∀ w ∈ S₀, q₀ v = q₀ w → v = w)
    (rg : ∀ l w v, w ∈ S₀ → Jn a b l w v → mk v ≠ none → (4 ≤ q₀ w ∧ q₀ w < T) ∨ (T + 20*(u*b') ≤ q₀ w ∧ q₀ w + 4 ≤ H))
    (n1 : ∀ Q : Finset V, (∀ v ∈ Q, mk v ≠ none ∧ ∃ w ∈ S₀, ∃ l, Jn a b l w v) → Q.card ≤ nL) (n2 : ∀ w ∈ S₀, ∀ Q : Finset V, (∀ v ∈ Q, mk v ≠ none ∧ ∃ l, Jn a b l w v) → Q.card ≤ dm) (h1 : 2*nL ≤ p₀*b') (h2 : 4*c^2*dm ≤ z*b')
    (tie : ∀ w ∈ S₀, (univ.filter fun x : Fin H => ∃ d y : Fin H, ((x.1:ℤ) - (q₀ w : ℤ)).natAbs = d.1 ∧ g d = some y ∧ ¬ Disjoint (tzN ((0 : Fin 4), x)) (tzN ((0 : Fin 4), y))).card ≤ 1000) :
    Cts u b' T H (conF a b mk S₀ q₀) g p₀ c z := by
  have bR : (0:ℝ) < b' := by exact_mod_cast hb
  have cnt : ∀ (p : R × J₀ → Prop) [DecidablePred p] (T' : Finset V), (∀ x, p x → ∃ v ∈ T', mk v = some (x.1, .inl x.2, none)) → (univ.filter p).card ≤ T'.card := fun p _ T' h =>
    card_le_card_of_forall_subsingleton (fun x v => mk v = some (x.1, .inl x.2, none)) (fun x hx => h x (mem_filter.1 hx).2) fun v _ x hx y hy => by
      have h3 := hx.2.symm.trans hy.2
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq, and_true] at h3
      exact Prod.ext h3.1 h3.2
  refine ⟨fun ρ i e h => ?_, ?_, fun e => ?_, fun ρ i e h => ?_⟩
  · obtain ⟨l, w, v, h3, h4, h5, rfl⟩ := conF_some hi h
    have := rg l w v h3 h4 (by rw [h5]; simp)
    omega
  · have h3 := (cnt (fun p => ∃ e, conF a b mk S₀ q₀ p.1 p.2 = some e) _ fun x ⟨e, h⟩ => by
      obtain ⟨l, w, v, h3, h4, h5, -⟩ := conF_some hi h
      exact ⟨v, mem_filter.2 ⟨mem_univ _, by rw [h5]; simp, w, h3, l, h4⟩, h5⟩).trans (n1 (univ.filter fun v => mk v ≠ none ∧ ∃ w ∈ S₀, ∃ l, Jn a b l w v) fun v hv => (mem_filter.1 hv).2)
    have h4 : ((univ.filter fun p : R × J₀ => ∃ e, conF a b mk S₀ q₀ p.1 p.2 = some e).card : ℝ) ≤ nL := by exact_mod_cast h3
    rw [show 2*(1/(b':ℝ)) * ((univ.filter fun p : R × J₀ => ∃ e, conF a b mk S₀ q₀ p.1 p.2 = some e).card : ℝ) = 2*((univ.filter fun p : R × J₀ => ∃ e, conF a b mk S₀ q₀ p.1 p.2 = some e).card : ℝ)/b' by ring, div_le_iff₀ bR]
    linarith only [h4, h1]
  · have h3 : (univ.filter fun p : R × J₀ => conF a b mk S₀ q₀ p.1 p.2 = some e).card ≤ dm := by
      by_cases hw : ∃ w ∈ S₀, (q₀ w : ℤ) = e
      · obtain ⟨w, w1, rfl⟩ := hw
        refine (cnt _ (univ.filter fun v => mk v ≠ none ∧ ∃ l, Jn a b l w v) fun x h => ?_).trans (n2 w w1 _ fun v hv => (mem_filter.1 hv).2)
        obtain ⟨l, w', v, h3, h4, h5, h6⟩ := conF_some hi h
        obtain rfl := inj _ h3 _ w1 (by exact_mod_cast h6)
        exact ⟨v, mem_filter.2 ⟨mem_univ _, by rw [h5]; simp, l, h4⟩, h5⟩
      · rw [filter_eq_empty_iff.2 fun x _ h => hw (by obtain ⟨l, w, v, h3, -, -, h6⟩ := conF_some hi h; exact ⟨w, h3, h6⟩)]
        exact Nat.zero_le _
    have h4 : ((univ.filter fun p : R × J₀ => conF a b mk S₀ q₀ p.1 p.2 = some e).card : ℝ) ≤ dm := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4*c^2)
    rw [show 2*(((univ.filter fun p : R × J₀ => conF a b mk S₀ q₀ p.1 p.2 = some e).card : ℝ) * (c*(2*(c/b')))) = 4*c^2*((univ.filter fun p : R × J₀ => conF a b mk S₀ q₀ p.1 p.2 = some e).card : ℝ)/b' by ring, div_le_iff₀ bR]
    linarith only [h5, h2]
  · obtain ⟨l, w, v, h3, -, -, rfl⟩ := conF_some hi h
    exact tie w h3
end

variable {X R Γ Ix 𝔹 J : Type} {F : UF X} {Θ : Type}

/-- **Hubs labelled in advance.** `H`: number of packets, `N`: bound for the contacts, `su k`: spikes of the start, `x₁ k` their labels; a hub may hang below a spike. -/
structure Lay.Fr (Y : Lay X R Γ Ix 𝔹 J) (F : UF X) (ctr : Γ → F.P) (sd : Γ → Bool → F.P) (H N s c₀ : ℕ) (su : ℕ → X) (x₁ : ℕ → ℕ) (Zs : F.P → Prop) (W : Θ × Option Bool → F.P) (rk : Θ → ℕ) (up : Θ → ℤ ⊕ Θ) (lw : Θ → Bool) : Prop where
  st : ∀ v, Y.st v = .z ↔ Zs v ∨ ∃ x, W x = v
  dj : ∀ x, ¬ Zs (W x)
  inj : Function.Injective W
  hr : ∀ i j, up i = .inr j → rk j < rk i ∧ lw i = !lw j
  hN : ∀ i c, up i = .inl c → -(N:ℤ) ≤ c ∧ c ≤ N
  par : ∀ u v, F.Par u v → Y.st u = .z → Y.st v = .z → (Zs u ∧ Zs v) ∨ (∃ i j, v = W (i, none) ∧ u = W (j, none) ∧ up i = .inr j) ∨ ∃ i k, fok s c₀ (.g k none) ∧ v = W (i, none) ∧ u = F.pk (su k) 0 ∧ up i = .inl (if lw i then (x₁ k : ℤ) - H else -(x₁ k : ℤ))
  con : ∀ y c, F.up y = some (.inl c) → Y.st (F.pk y 0) = .z → Zs (F.pk y 0) ∨ ∃ i, F.pk y 0 = W (i, none) ∧ up i = .inl (if lw i then c - H else -c)
  gd : ∀ γ, Y.st (ctr γ) = .z → Zs (ctr γ) ∨ ∃ i τ, ctr γ = W (i, none) ∧ sd γ τ = W (i, some true) ∧ sd γ (!τ) = W (i, some false)
  ml : ∀ u v c, F.Nbr u v → Y.st u = .z → Y.st v = .m c → ∃ i, u = W (i, none)

namespace Lay.Fr
variable [Fintype X] [Fintype Θ] {Y : Lay X R Γ Ix 𝔹 J} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {H N : ℕ} {Zs : F.P → Prop} {W : Θ × Option Bool → F.P} {rk : Θ → ℕ} {up : Θ → ℤ ⊕ Θ} {lw : Θ → Bool} {s c zo : ℕ} {so : ℕ → Bool → ℕ} {su : ℕ → X} {ct : ℕ → ℤ} {x : ℕ → ℕ}

omit [Fintype Θ] in
theorem mS (fr : Y.Fr F ctr sd H N s c su x Zs W rk up lw) (v : F.P) : v ∈ (univ.filter fun v : F.P => Y.st v = .z) ↔ v ∈ (univ.filter fun v : F.P => Zs v) ∨ ∃ x, W x = v := by
  rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]; exact fr.st v

/-- Position of a hub: depth between `L` and `L+M`. -/
def Pos (H L M : ℕ) (W : Θ × Option Bool → F.P) (q₀ : F.P → ℕ) : Prop := ∀ i, (L ≤ q₀ (W (i, none)) ∧ q₀ (W (i, none)) < L+M) ∨ (H < q₀ (W (i, none)) + (L+M) ∧ q₀ (W (i, none)) + L ≤ H)

/-- **Labels of all forced packets.** -/
theorem fst (fr : Y.Fr F ctr sd H N s c su x Zs W rk up lw) (fz : Lay.Fz F Zs ctr sd s c zo so su ct) {X₀ X₂ y : ℕ} (hc : 1 ≤ c ∧ c+1 ≤ s) (hH : 4*s + 8 ≤ H)
    (hct : ∀ i < s, (ct i - x i).natAbs + (2*i+2) = H) (hx : ∀ i < s, X₀ ≤ x i ∧ x i + X₀ + 1 ≤ H) (hX : s < X₀) (gap : ∀ i < s, ∀ j < s, i < j → x i + 2 ≤ x j ∨ x j + 2 ≤ x i) (half : (∀ i < s, 2*x i + 2 ≤ H) ∨ ∀ i < s, H + 2 ≤ 2*x i)
    (hy : s < y ∧ y + s < H) (hy' : ∀ i, fok s c (.g i none) → y ≠ x i ∧ y ≠ H - x i ∧ y ≠ H - 1 - x i) {L M : ℕ} (hM : 4*(4*s+4) + 4*Fintype.card Θ < M) (hL : X₂ + N + 2*s + 1 ≤ L) (hLM : L + M ≤ 3*X₂) (hX₂ : 30*X₂ < H) :
    ∃ q₀ o, ∃ Y₁ Y₂ Z₂ : Finset ℕ, Fst H s X₀ X₂ y o Y₁ Y₂ Z₂ F.la F.lb (univ.filter fun v => Y.st v = .z) q₀ ∧ Y₁.card ≤ 3*s ∧ Y₂.card + 2*Z₂.card ≤ 5*Fintype.card Θ ∧ q₀ (F.pk F.x₀ 0) = y ∧
      (∀ γ, ctr γ ∈ (univ.filter fun v : F.P => Y.st v = .z) → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) ∧ Pos H L M W q₀ := by
  obtain ⟨q₁, o, Y₁, f0, hY, ht, mz, sq⟩ := fz.fst (X₂ := X₂) hc hH hct hx hX gap half hy hy'
  have con : ∀ l, Ins F.la F.lb (univ.filter fun v : F.P => Y.st v = .z) l → Ins F.la F.lb (univ.filter fun v : F.P => Zs v) l ∨ ∃ i, F.lb l = W (i, none) ∧ ((∃ j, F.la l = .inr (W (j, none)) ∧ up i = .inr j) ∨ ∃ c : ℤ, (F.la l = .inl c ∨ ∃ u ∈ (univ.filter fun v : F.P => Zs v), F.la l = .inr u ∧ c = q₁ u) ∧ up i = .inl (if lw i then c - H else -c)) := fun l hl => by
    have hB := (mem_filter.1 hl.2).2
    rcases e : F.la l with a | u
    · obtain ⟨y', h4, h5⟩ := UF.la_inl e
      rcases fr.con y' a h4 (h5 ▸ hB) with h6 | ⟨i, h6, h7⟩
      · exact .inl ⟨fun u hu => (by rw [e] at hu; cases hu), mem_filter.2 ⟨mem_univ _, h5 ▸ h6⟩⟩
      · exact .inr ⟨i, h5.trans h6, .inr ⟨a, .inl rfl, h7⟩⟩
    · have hu := (mem_filter.1 (hl.1 u e)).2
      rcases fr.par u (F.lb l) (UF.la_inr.1 e) hu hB with ⟨h6, h7⟩ | ⟨i, j, h6, h7, h8⟩ | ⟨i, k, hk, h6, h7, h8⟩
      · exact .inl ⟨fun u' hu' => (by rw [e] at hu'; cases hu'; exact mem_filter.2 ⟨mem_univ _, h6⟩), mem_filter.2 ⟨mem_univ _, h7⟩⟩
      · exact .inr ⟨i, h6, .inl ⟨j, by rw [h7], h8⟩⟩
      · exact .inr ⟨i, h6, .inr ⟨x k, .inr ⟨u, mem_filter.2 ⟨mem_univ _, by rw [h7]; exact (fz.st1 (su k) 0 (fz.ne0 hk.1) (F.pos _)).2 ⟨k, hk, rfl⟩⟩, rfl, by rw [h7, sq k hk]⟩, h8⟩⟩
  obtain ⟨q₀, Y₂, Z₂, f, c2, old, mir, pos⟩ := f0.add' (W := W) fr.mS fr.inj (fun x h => fr.dj x (mem_filter.1 h).2) rk up lw fr.hr fr.hN (fun l l' h => UF.lb_inj h) con (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 4 fz.card) _) hM) hL (by omega) hLM
  refine ⟨q₀, o, Y₁, Y₂, Z₂, f, hY, c2, ?_, fun γ hγ => ?_, pos⟩
  · rw [old _ (mem_filter.2 ⟨mem_univ _, (fz.st0 0 (F.pos _)).2 (.inl rfl)⟩)]; exact ht
  · rcases fr.gd γ (mem_filter.1 hγ).2 with h | ⟨i, τ, h1, h2, h3⟩
    · obtain ⟨σ, h1, h2⟩ := mz γ (mem_filter.2 ⟨mem_univ _, h⟩)
      have k1 : ∀ σ, q₀ (sd γ σ) = q₁ (sd γ σ) := fun σ => old _ (mem_filter.2 ⟨mem_univ _, fz.gz γ h σ⟩)
      exact ⟨σ, by rw [k1, old _ (mem_filter.2 ⟨mem_univ _, h⟩)]; exact h1, by rw [k1, old _ (mem_filter.2 ⟨mem_univ _, h⟩)]; exact h2⟩
    · exact ⟨τ, by rw [h1, h2]; exact (mir i).1, by rw [h1, h3]; exact (mir i).2⟩

/-- **Links from main packets to hubs.** `nL`: links altogether, `dm`: links of one hub. -/
theorem cts [Fintype R] {J₀ St : Type} [Fintype J₀] {q L' : ℕ} {jv : F.P → J₀} {sn : Ix → Bool → St} (fr : Y.Fr F ctr sd H N s c su x Zs W rk up lw) {q₀ : F.P → ℕ} {X₀ X₂ y o : ℕ} {Y₁ Y₂ Z₂ : Finset ℕ} (f : Fst H s X₀ X₂ y o Y₁ Y₂ Z₂ F.la F.lb (univ.filter fun v => Y.st v = .z) q₀)
    (hi : ∀ l c, F.la l = .inl c → (Y.mrk ctr jv sn (F.lb l) : Option (R × (J₀ ⊕ (St × SV q L')) × Option Bool)) = none) {L M : ℕ} (pos : Pos H L M W q₀) (hL : 4 ≤ L) {u b' T : ℕ} (hT : L + M ≤ T) (hH : 20*(u*b') + 2*T = H) (hb : 0 < b') (zm : ∀ u v, F.Nbr u v → Y.st u = .z → (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L')) × Option Bool)) ≠ none → ∃ c, Y.st v = .m c)
    {nL dm : ℕ} (n1 : (univ.filter fun v => (∃ c, Y.st v = .m c) ∧ ∃ i, F.Nbr (W (i, none)) v).card ≤ nL) (n2 : ∀ i, (univ.filter fun v => (∃ c, Y.st v = .m c) ∧ F.Nbr (W (i, none)) v).card ≤ dm) {p₀ c' z : ℝ} (h1 : 2*nL ≤ p₀*b') (h2 : 4*c'^2*dm ≤ z*b') :
    Cts u b' T H (conF F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L')) × Option Bool)) (univ.filter fun v => Y.st v = .z) q₀) (fun _ => none) p₀ c' z := by
  have nbr : ∀ {l u v}, Jn F.la F.lb l u v → F.Nbr u v := fun h => (UF.jn_iff.1 h).imp And.left And.left
  have key : ∀ {l w v}, w ∈ (univ.filter fun v => Y.st v = .z) → Jn F.la F.lb l w v → (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L')) × Option Bool)) ≠ none → (∃ c, Y.st v = .m c) ∧ (∃ i, w = W (i, none)) ∧ F.Nbr w v := fun {l w v} hw h hv => by
    obtain ⟨c, h3⟩ := zm w v (nbr h) (mem_filter.1 hw).2 hv
    exact ⟨⟨c, h3⟩, fr.ml w v c (nbr h) (mem_filter.1 hw).2 h3, nbr h⟩
  have i1 : ∀ v ∈ (univ.filter fun v : F.P => Y.st v = .z), ∀ w ∈ (univ.filter fun v : F.P => Y.st v = .z), q₀ v = q₀ w → v = w := fun v hv w hw h => f.part.inj (mem_coe.2 hv) (mem_coe.2 hw) h
  have i2 : ∀ l w v, w ∈ (univ.filter fun v : F.P => Y.st v = .z) → Jn F.la F.lb l w v → (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L')) × Option Bool)) ≠ none → (4 ≤ q₀ w ∧ q₀ w < T) ∨ (T + 20*(u*b') ≤ q₀ w ∧ q₀ w + 4 ≤ H) := fun l w v hw h hv => by
    obtain ⟨-, ⟨i, rfl⟩, -⟩ := key hw h hv
    have := pos i; omega
  refine cts_of hi hb i1 i2 (fun Q hQ => (card_le_card fun v hv => ?_).trans n1) (fun w hw Q hQ => ?_) h1 h2 fun w _ => ?_
  · obtain ⟨h3, w, hw, l, h4⟩ := hQ v hv
    obtain ⟨h5, ⟨i, rfl⟩, h6⟩ := key hw h4 h3
    exact mem_filter.2 ⟨mem_univ _, h5, i, h6⟩
  · by_cases hi : ∃ i, w = W (i, none)
    · obtain ⟨i, rfl⟩ := hi
      refine le_trans (card_le_card fun v hv => ?_) (n2 i)
      obtain ⟨h3, l, h4⟩ := hQ v hv
      obtain ⟨h5, -, h6⟩ := key hw h4 h3
      exact mem_filter.2 ⟨mem_univ _, h5, h6⟩
    · have e : Q = ∅ := eq_empty_of_forall_not_mem fun v hv => by obtain ⟨h3, l, h4⟩ := hQ v hv; exact hi (key hw h4 h3).2.1
      rw [e]; exact Nat.zero_le _
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => ?_)).le.trans (Nat.zero_le _)
    obtain ⟨_, _, _, h, _⟩ := h; cases h
end Lay.Fr
end LargeTrees.LongChains
