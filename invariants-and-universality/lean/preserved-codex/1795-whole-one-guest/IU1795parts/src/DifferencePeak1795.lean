import RationalPeak1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Parts
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ π ρ : S.{u}} {D₁ : DomainsOn V O Θ K}

/-- For the actual difference edge and distance edge recover the finite block
carrier, both partition spaces, an attained rational maximum and every
strict dyadic test. -/
theorem difference_peak_17_9_5 {F : Type} [Fintype F] [AddCommGroup F] [DecidableEq F] [One F]
    (L : Rules c W N) (prices : Prices V N Q)
    (ht : Θ ∈ V) (b : TableBank H C N Θ J I Z R₀ bank) (idx : Cells D₁ I W)
    (space : CodeSpace V W N F U₀ E₀ P₀ A₀ D₀ I₀)
    (metric : Distance L F U₀ P₀ Y δ)
    (diff : pairSet (pairSet a t) v ∈ D₀) (edge : pairSet (pairSet a t) r ∈ δ) :
    Cut N r ∧ ∃ s ∈ V, FiniteIn V O s ∧ (∀ x, x ∈ s ↔ ∃ y ∈ V, pairSet x y ∈ v) ∧
      (∃ B₀ ∈ V, FiniteIn V O B₀ ∧ Active I O s B₀ ∧
        ∀ n w, pairSet n w ∈ B₀ → ∃ T₀, pairSet n T₀ ∈ bank ∧
          ∃ S₀ F₀, Slice V n Θ S₀ F₀ ∧ ∃ d ∈ V, FiniteIn V O d ∧
            (∀ i, i ∈ d ↔ cell n i w ∈ s) ∧ Both V n Θ S₀ T₀ w F₀ d) ∧
      ∃ k, ∃ p : Fin k → ℕ × ℕ, sheet N p ∈ V ∧ Record L v (sheet N p) ∧
        (∀ j (f : Fin j → ℕ × ℕ), Record L v (sheet N f) → rationalCost f ≤ rationalCost p) ∧
        ∀ i j, rad N i j ∈ r ↔ (rationalCost p : ℝ) < dyad i j ^ 4 := by
  obtain ⟨_,h,_,_,_,_,_,_,sq,_,_,_,graph,_⟩ := space
  obtain ⟨hab,hv⟩ := typed graph.1 diff
  obtain ⟨ha,hb⟩ := (prodPair sq).mp hab
  obtain ⟨x,rx⟩ := readSparse L.down ((h _).mp ha).2
  obtain ⟨y,ry⟩ := readSparse L.down ((h _).mp hb).2
  have z := (onPair (W := W) N (fun x y : F => x-y) ha hb).mp ((graph.2 _ hab _ hv).mp diff)
  have q := ((h _).mp hv).2
  obtain ⟨k,p,hp,l,e,w⟩ := attained L prices q (applyRead z rx ry (x-y) (fun _ => rfl))
  obtain ⟨s,hs,sub,fin,fn,_⟩ := q
  refine ⟨metric.cuts _ _ _ edge,_,hs,fin,?_,actualPartitions c L.down ht b idx sub fin,
    _,p,hp,l,w,fun i j => ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨u,hu,r⟩ := (fn.2 _ hx).1
      exact ⟨_,c.down (c.down L.omega (N.mem _)) hu,r⟩
    rintro ⟨_,_,u⟩
    exact (typed fn u).1
  rw [(metric.read _ ha _ hb _ edge x y rx ry).test,e]
  exact (pow_lt_pow_iff_left₀ (mass_nonneg L _) (by unfold dyad; positivity) (by decide)).symm

end IU1795.Ordinary.Parts
end
