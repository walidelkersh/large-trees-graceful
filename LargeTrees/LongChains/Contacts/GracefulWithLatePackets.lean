import LargeTrees.LongChains.Contacts.LatePackets
import LargeTrees.LongChains.Tree.PacketForest

/-!
# Class 4: graceful trees from units with late packets

**`USplit.graceful_late`**: like `USplit.graceful`, but short units in `Lt` need no gadget: it is enough that after the labelling the packets with the neighbouring labels `H - x`, `H - 1 - x` are packets of `Str` in long units; the cut condition has the allowance `2(W+2b)` for every packet of `Str`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree LargeTrees.BoundedSkeleton
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {X Γ : Type} [Fintype X] [Fintype Γ]

namespace USplit
variable (U : USplit G A X) {ln : X → ℕ} {h0 : ∀ x, 0 < ln x} {x₀ : X} {ct : X → ℤ}

/-- **`USplit.graceful` with late packets.** `Lt`: short units without a gadget; the packets that get the labels next to them are long and in `Str`. -/
theorem graceful_late (hG : G.IsTree) {H N q : ℕ} {W e b l : ℤ} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {a₀ : Fin n} (S : StartT G H N q W e b l A g EA a₀) (hs : Shifts W e b)
    (hx₀ : U.up x₀ = .inl a₀) (hct : ∀ x v, x ≠ x₀ → U.up x = .inl v → g v = l + ((2*W+1)*ct x + e + W/2 + b)) {sh Lt : X → Prop} {Str : (U.uf ln h0 x₀ ct).P → Prop} {d : X → ℤ} (lts : ∀ x, Lt x → sh x)
    (short : ∀ x, sh x → (d x = 0 ∧ ln x = 1 ∧ ((U.C x).length : ℤ) = 1) ∨ (12 ≤ d x ∧ 64*d x ≤ W ∧ d x % 8 = 4 ∧ ln x = 2 ∧ ((U.C x).length : ℤ) = 2*(2*d x+1)))
    (group : ∀ x, ¬ sh x → 2 ≤ ln x ∧ (((U.C x).length : ℤ) - ln x) % 2 = 0) {ctr : Γ → (U.uf ln h0 x₀ ct).P} {sd : Γ → Bool → (U.uf ln h0 x₀ ct).P} (ga : Gads ctr sd)
    (ctrs : ∀ v : (U.uf ln h0 x₀ ct).P, sh v.1 → ¬ Lt v.1 → ∃ γ, ctr γ = v) (ltc : ∀ γ, ¬ Lt (ctr γ).1) (sides : ∀ γ, sh (ctr γ).1 → ∀ σ, ¬ sh (sd γ σ).1) (twin : ∀ γ, sh (ctr γ).1 → (sd γ true).1 = (sd γ false).1)
    {Λ₁ Λ₂ : Finset Γ} (wd₁ : Wide (fun v : (U.uf ln h0 x₀ ct).P => v.1) sh ctr sd Λ₁) (wd₂ : Wide (fun v : (U.uf ln h0 x₀ ct).P => v.1) sh ctr sd Λ₂) (lkd : Disjoint Λ₁ Λ₂) {cap : ℕ}
    (cut : ∀ T : Finset X, (∀ i ∈ T, ¬ sh i) → ∑ i ∈ T, (need W (fun v : (U.uf ln h0 x₀ ct).P => v.1) (fun i => ((U.C i).length : ℤ)) sh d ctr sd i + 2*(W + 2*b)*((univ.filter fun v : (U.uf ln h0 x₀ ct).P => v.1 = i ∧ Str v).card : ℤ) + (2*e + 8*(ln i : ℤ))) ≤ 2*cap*crG (fun v : (U.uf ln h0 x₀ ct).P => v.1) ctr sd Λ₁ T ∨
      ∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T), (-need W (fun v : (U.uf ln h0 x₀ ct).P => v.1) (fun i => ((U.C i).length : ℤ)) sh d ctr sd i + 2*(W + 2*b)*((univ.filter fun v : (U.uf ln h0 x₀ ct).P => v.1 = i ∧ Str v).card : ℤ) + (2*e + 8*(ln i : ℤ))) ≤ 2*cap*crG (fun v : (U.uf ln h0 x₀ ct).P => v.1) ctr sd Λ₁ T)
    (hcap : 100*((cap:ℤ) + 8*(4*(e+12+2*b)+8)) ≤ W) (hH : ∑ x, ln x = H) (q1 : 1 ≤ q) (q2 : 2*q ≤ H) {lb : (U.uf ln h0 x₀ ct).P → ℕ} (full : Full H (U.uf ln h0 x₀ ct).la (U.uf ln h0 x₀ ct).lb lb)
    (mir : ∀ γ, ∃ σ, lb (sd γ σ) + lb (ctr γ) = H ∧ lb (sd γ !σ) + lb (ctr γ) + 1 = H) (tip : lb ((U.uf ln h0 x₀ ct).pk x₀ 0) = H - q)
    (late0 : ∀ v : (U.uf ln h0 x₀ ct).P, Lt v.1 → 0 < lb v) (late : ∀ v w : (U.uf ln h0 x₀ ct).P, Lt v.1 → (lb w + lb v = H ∨ lb w + lb v + 1 = H) → ¬ sh w.1 ∧ Str w) : Graceful G := by
  have hW := hs.hW; have he := hs.he
  have hH0 : 0 ≤ (H:ℤ)*(2*W+1) := mul_nonneg (by omega) (by omega)
  have hlen : ∀ x, (U.uf ln h0 x₀ ct).len x = ln x := fun _ => rfl
  have hcard : ∀ i : X, (univ.filter fun v : (U.uf ln h0 x₀ ct).P => v.1 = i).card = ln i := fun i => by
    have h1 : (univ.filter fun v : (U.uf ln h0 x₀ ct).P => v.1 = i) = ((U.uf ln h0 x₀ ct).K i).toFinset := by ext v; rw [mem_filter, List.mem_toFinset, UF.mem_K]; simp
    rw [h1, List.toFinset_card_of_nodup (UF.K_nodup i), UF.K_len]; rfl
  have good := UF.good U.av full (hH ▸ sum_congr rfl fun x _ => hlen x) mir
  have plan : PlanL G H W e b l (fun v : (U.uf ln h0 x₀ ct).P => v.1) (U.uf ln h0 x₀ ct).K U.C U.e (U.uf ln h0 x₀ ct).yy sh Lt Str d A g EA (U.uf ln h0 x₀ ct).XL ((U.uf ln h0 x₀ ct).YL U.av) a₀ (x₀, false) (2*q-1) ctr sd Λ₁ Λ₂ cap :=
    { shift := hs
      H1 := by omega
      mem := fun v => UF.mem_K.2 rfl
      own' := fun i v hv => UF.mem_K.1 hv
      nodup := UF.K_nodup
      short := fun i hi => by rw [UF.K_len]; exact short i hi
      group := fun i hi => by rw [UF.K_len]; exact group i hi
      total := U.total S
      gads := ga
      lts := lts
      ltc := ltc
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
      cut := fun T hT => by simp only [exL, hcard]; exact cut T hT
      cap := hcap }
  refine plan.of_good hG good late0 late (by omega) ?_
  show lb ((U.uf ln h0 x₀ ct).pk x₀ 0) = _
  rw [tip]; unfold LongChains.rk; rw [if_neg (by omega)]; omega

end USplit
end LargeTrees.LongChains
