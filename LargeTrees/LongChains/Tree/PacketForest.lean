import LargeTrees.LongChains.Finish.ForestLabelling
import LargeTrees.LongChains.Tree.Units

/-!
# Classes 3/4: the packet forest of a tree cut into units

`USplit.uf`: the forest `UF` with `ln x` packets in the unit `x`; `x₀` is the unit at the cut tip, `ct x` the value of the contact of a unit at the start.
**`USplit.graceful`**: a unit split, a start, a full labelling of the packets and the routing conditions of `Plan` give a graceful tree. `StartT.values`: the contact values exist and lie outside `[0, H)`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X Γ : Type} [Fintype X] [Fintype Γ]

namespace USplit

/-- Packets of a unit split. -/
def uf (U : USplit G A X) (ln : X → ℕ) (h0 : ∀ x, 0 < ln x) (x₀ : X) (ct : X → ℤ) : UF X where
  len := ln
  pos := h0
  up := fun x => if x = x₀ then none else some (match U.up x with
    | .inl _ => .inl (ct x)
    | .inr y => .inr y)
  x₀ := x₀
  top := fun x => by split_ifs with h <;> simp [h]
  rk := U.rk
  dec := fun x y h => by
    split_ifs at h with h1
    rcases h2 : U.up x with v | y' <;> rw [h2] at h
    · cases h
    · cases h; exact U.dec _ _ h2

variable (U : USplit G A X) {ln : X → ℕ} {h0 : ∀ x, 0 < ln x} {x₀ : X} {ct : X → ℤ}

theorem uf_inr {x y : X} : (U.uf ln h0 x₀ ct).up x = some (.inr y) ↔ x ≠ x₀ ∧ U.up x = .inr y := by
  show (if x = x₀ then none else some (match U.up x with | .inl _ => .inl (ct x) | .inr y => .inr y) : Option (ℤ ⊕ X)) = _ ↔ _
  split_ifs with h
  · simp [h]
  · rcases h2 : U.up x with v | y' <;> simp [h]

theorem uf_inl {x : X} {c : ℤ} : (U.uf ln h0 x₀ ct).up x = some (.inl c) ↔ x ≠ x₀ ∧ c = ct x ∧ ∃ v, U.up x = .inl v := by
  show (if x = x₀ then none else some (match U.up x with | .inl _ => .inl (ct x) | .inr y => .inr y) : Option (ℤ ⊕ X)) = _ ↔ _
  split_ifs with h
  · simp [h]
  · rcases h2 : U.up x with v | y' <;> simp [h, eq_comm]

theorem first_mem (x : X) : U.e x false ∈ U.C x := by obtain ⟨m, h⟩ := U.xf x; rw [h]; simp
theorem last_mem (x : X) : U.e x true ∈ U.C x := by obtain ⟨m, h⟩ := U.xl x; rw [h]; simp

/-- Units lie outside the start. -/
theorem out {x : X} {v : Fin n} (h : v ∈ U.C x) : v ∉ A := fun hA => by
  have h1 : (∑ x, (U.C x : Multiset (Fin n)) + A.val).Nodup := U.verts ▸ univ.nodup
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 h1).2.2 ((Finset.mem_sum _ _).2 ⟨x, mem_univ _, Multiset.mem_coe.2 h⟩) (mem_def.1 hA)

/-- The vertex of the start that carries the unit. -/
def av (x : X) : Fin n := match U.up x with
  | .inl v => v
  | .inr _ => U.e x false

theorem total {H N q : ℕ} {W e b l : ℤ} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {a₀ : Fin n} (S : StartT G H N q W e b l A g EA a₀) :
    ∑ x, ((U.C x).length : ℤ) = H*(2*W+1) + 2*e := by
  have h1 := congrArg Multiset.card U.verts
  rw [Multiset.card_add, Multiset.card_sum] at h1
  have h2 := congrArg Multiset.card S.lab
  simp only [Multiset.card_map, Multiset.card_add, card_val, Int.card_Ico] at h2
  have h3 : Multiset.card (univ : Finset (Fin n)).val = n := by rw [card_val, card_univ, Fintype.card_fin]
  rw [h3] at h1
  have h4 := S.l0; have h5 := S.l1
  have h6 : ((∑ x, (U.C x).length : ℕ) : ℤ) + (A.card : ℤ) = n := by exact_mod_cast h1
  push_cast at h6
  rw [h2] at h6; push_cast at h6
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h6
  linarith

/-- **Units, start and labelled packets give a graceful tree.** -/
theorem graceful (hG : G.IsTree) {H N q : ℕ} {W e b l : ℤ} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {a₀ : Fin n} (S : StartT G H N q W e b l A g EA a₀) (hs : Shifts W e b)
    (hx₀ : U.up x₀ = .inl a₀) (hct : ∀ x v, x ≠ x₀ → U.up x = .inl v → g v = l + ((2*W+1)*ct x + e + W/2 + b)) {sh : X → Prop} {d : X → ℤ}
    (short : ∀ x, sh x → (d x = 0 ∧ ln x = 1 ∧ ((U.C x).length : ℤ) = 1) ∨ (12 ≤ d x ∧ 64*d x ≤ W ∧ d x % 8 = 4 ∧ ln x = 2 ∧ ((U.C x).length : ℤ) = 2*(2*d x+1)))
    (group : ∀ x, ¬ sh x → 2 ≤ ln x ∧ (((U.C x).length : ℤ) - ln x) % 2 = 0) {ctr : Γ → (U.uf ln h0 x₀ ct).P} {sd : Γ → Bool → (U.uf ln h0 x₀ ct).P} (ga : Gads ctr sd)
    (ctrs : ∀ v : (U.uf ln h0 x₀ ct).P, sh v.1 → ∃ γ, ctr γ = v) (sides : ∀ γ, sh (ctr γ).1 → ∀ σ, ¬ sh (sd γ σ).1) (twin : ∀ γ, sh (ctr γ).1 → (sd γ true).1 = (sd γ false).1)
    {Λ₁ Λ₂ : Finset Γ} (wd₁ : Wide (fun v : (U.uf ln h0 x₀ ct).P => v.1) sh ctr sd Λ₁) (wd₂ : Wide (fun v : (U.uf ln h0 x₀ ct).P => v.1) sh ctr sd Λ₂) (lkd : Disjoint Λ₁ Λ₂) {cap : ℕ}
    (cut : ∀ T : Finset X, (∀ i ∈ T, ¬ sh i) → ∑ i ∈ T, (need W (fun v : (U.uf ln h0 x₀ ct).P => v.1) (fun i => ((U.C i).length : ℤ)) sh d ctr sd i + (2*e + 8*(ln i : ℤ))) ≤ 2*cap*crG (fun v : (U.uf ln h0 x₀ ct).P => v.1) ctr sd Λ₁ T ∨
      ∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T), (-need W (fun v : (U.uf ln h0 x₀ ct).P => v.1) (fun i => ((U.C i).length : ℤ)) sh d ctr sd i + (2*e + 8*(ln i : ℤ))) ≤ 2*cap*crG (fun v : (U.uf ln h0 x₀ ct).P => v.1) ctr sd Λ₁ T)
    (hcap : 100*((cap:ℤ) + 8*(4*(e+12+2*b)+8)) ≤ W) (hH : ∑ x, ln x = H) (q1 : 1 ≤ q) (q2 : 2*q ≤ H) {lb : (U.uf ln h0 x₀ ct).P → ℕ} (full : Full H (U.uf ln h0 x₀ ct).la (U.uf ln h0 x₀ ct).lb lb)
    (mir : ∀ γ, ∃ σ, lb (sd γ σ) + lb (ctr γ) = H ∧ lb (sd γ !σ) + lb (ctr γ) + 1 = H) (tip : lb ((U.uf ln h0 x₀ ct).pk x₀ 0) = H - q) : Graceful G := by
  have hW := hs.hW; have he := hs.he
  have hH0 : 0 ≤ (H:ℤ)*(2*W+1) := mul_nonneg (by omega) (by omega)
  have hlen : ∀ x, (U.uf ln h0 x₀ ct).len x = ln x := fun _ => rfl
  have hcard : ∀ i : X, (univ.filter fun v : (U.uf ln h0 x₀ ct).P => v.1 = i).card = ln i := fun i => by
    have h1 : (univ.filter fun v : (U.uf ln h0 x₀ ct).P => v.1 = i) = ((U.uf ln h0 x₀ ct).K i).toFinset := by ext v; rw [mem_filter, List.mem_toFinset, UF.mem_K]; simp
    rw [h1, List.toFinset_card_of_nodup (UF.K_nodup i), UF.K_len]; rfl
  have good := UF.good U.av full (hH ▸ sum_congr rfl fun x _ => hlen x) mir
  have plan : Plan G H W e b l (fun v : (U.uf ln h0 x₀ ct).P => v.1) (U.uf ln h0 x₀ ct).K U.C U.e (U.uf ln h0 x₀ ct).yy sh d A g EA (U.uf ln h0 x₀ ct).XL ((U.uf ln h0 x₀ ct).YL U.av) a₀ (x₀, false) (2*q-1) ctr sd Λ₁ Λ₂ cap :=
    { shift := hs
      H1 := by omega
      mem := fun v => UF.mem_K.2 rfl
      own' := fun i v hv => UF.mem_K.1 hv
      nodup := UF.K_nodup
      short := fun i hi => by rw [UF.K_len]; exact short i hi
      group := fun i hi => by rw [UF.K_len]; exact group i hi
      total := U.total S
      gads := ga
      ctrs := ctrs
      sides := sides
      twin := twin
      path := U.path
      xf := U.xf
      xl := U.xl
      yf := UF.K_first
      yl := UF.K_last
      verts := U.verts
      l0 := S.l0
      l1 := S.l1
      lab := S.lab
      start := S.start
      startL := S.startL
      linkX := fun y hy => by
        unfold UF.XL at hy
        obtain ⟨x, -, h1⟩ := (Finset.mem_sum _ _).1 hy
        rcases h2 : (U.uf ln h0 x₀ ct).up x with _ | c | x' <;> rw [h2] at h1
        · cases h1
        · cases h1
        · rw [Multiset.mem_singleton] at h1; subst h1
          exact U.lkX _ _ (U.uf_inr.1 h2).2
      linkY := fun y hy => by
        unfold UF.YL at hy
        obtain ⟨x, -, h1⟩ := (Finset.mem_sum _ _).1 hy
        rcases h2 : (U.uf ln h0 x₀ ct).up x with _ | c | x' <;> rw [h2] at h1
        · cases h1
        · rw [Multiset.mem_singleton] at h1; subst h1
          obtain ⟨h3, rfl, v, h4⟩ := U.uf_inl.1 h2
          have h5 : U.av x = v := by unfold av; rw [h4]
          show U.av x ∈ A ∧ G.Adj (U.av x) (U.e x false) ∧ _
          rw [h5]
          exact ⟨(U.lkA _ _ h4).1, (U.lkA _ _ h4).2, hct x v h3 h4⟩
        · cases h1
      tip := ⟨S.tipA, (U.lkA _ _ hx₀).2, S.tip q2⟩
      wd₁ := wd₁
      wd₂ := wd₂
      lkd := lkd
      cut := fun T hT => by simp only [hcard]; exact cut T hT
      cap := hcap }
  refine plan.of_good hG good (by omega) ?_
  show lb ((U.uf ln h0 x₀ ct).pk x₀ 0) = _
  rw [tip]; unfold LongChains.rk; rw [if_neg (by omega)]; omega

end USplit

/-- Contact values of the units at the start. -/
theorem StartT.values {H N q : ℕ} {W e b l : ℤ} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {a₀ : Fin n} (S : StartT G H N q W e b l A g EA a₀) (U : USplit G A X) {x₀ : X} (hx : ∀ x, U.up x = .inl a₀ → x = x₀) :
    ∃ ct : X → ℤ, (∀ x v, x ≠ x₀ → U.up x = .inl v → g v = l + ((2*W+1)*ct x + e + W/2 + b)) ∧
      ∀ ln h0 x c, (U.uf ln h0 x₀ ct).up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N := by
  have h : ∀ x, ∃ c : ℤ, ∀ v, x ≠ x₀ → U.up x = .inl v → g v = l + ((2*W+1)*c + e + W/2 + b) ∧ (-N ≤ c ∧ c ≤ -1 ∨ H ≤ c ∧ c < H + N) := fun x => by
    by_cases h1 : ∃ v, x ≠ x₀ ∧ U.up x = .inl v
    · obtain ⟨v, h2, h3⟩ := h1
      obtain ⟨c, h4⟩ := S.contact v (U.lkA _ _ h3).1 (fun h => h2 (hx x (h ▸ h3))) _ (U.out (U.first_mem x)) (U.lkA _ _ h3).2
      exact ⟨c, fun v' _ h5 => by rw [h3] at h5; cases h5; exact h4⟩
    · exact ⟨0, fun v h2 h3 => absurd ⟨v, h2, h3⟩ h1⟩
  choose ct hct using h
  refine ⟨ct, fun x v h1 h2 => (hct x v h1 h2).1, fun ln h0 x c h1 => ?_⟩
  obtain ⟨h2, rfl, v, h3⟩ := U.uf_inl.1 h1
  have h4 := (hct x v h2 h3).2
  omega

end LargeTrees.LongChains
