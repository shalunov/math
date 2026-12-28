import IU13BHullTransitivity

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}


variable (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
    (c : CopyName B₀ A f b π v μ R₁ S₁ D₁ K₁ σ)
    (h₂ : Next B₀ A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

include w c h₂ in
theorem simultaneous (i : V.mem S₁ A₁) (k : V.mem K₁ A₁)
    (g : Generic Ω G) (g₀ : ∀ p ∈ G₀, V.mem p B₀.carrier)
    (l : LocalFilter V M.carrier M.edges A (Inner V A S₁ f₁ (Collected V A₁ f₁ G₀)))
    (a₀ : ∀ x ∈ Inner V A S₁ f₁ (Collected V A₁ f₁ G₀), ∀ q ∈ G,
      Bank13B2.common V M.carrier M.edges x q) :
    Reading.Trace V A G = Inner V A S₁ f₁ (Collected V A₁ f₁ G₀) ∧
    (p ∈ G ↔ p ∈ Inner V A S₁ f₁ (Collected V A₁ f₁ G₀)) ∧
    ∀ n, V.mem n V.omega → (g.mem (check M g n) (g.name τ) ↔
      Bank13B2.read V (Collected V A₁ f₁ G₀) (V.app f₁ K₁) n) := by
  obtain ⟨e,_,b₀⟩ := identify w.main g l a₀
  refine ⟨e,?_,fun n m => (b₀ n m).trans (transitivity w c h₂ i k g₀ m).symm⟩
  rw [←e]
  exact ⟨fun t => ⟨w.cond,t⟩,fun t => t.2⟩

include w c h₂ in
theorem realizes (i : V.mem S₁ A₁) (k : V.mem K₁ A₁)
    (g : Generic Ω G) (g₀ : ∀ p ∈ G₀, V.mem p B₀.carrier)
    (l : LocalFilter V M.carrier M.edges A (Inner V A S₁ f₁ (Collected V A₁ f₁ G₀)))
    (a₀ : ∀ x ∈ Inner V A S₁ f₁ (Collected V A₁ f₁ G₀), ∀ q ∈ G,
      Bank13B2.common V M.carrier M.edges x q)
    (real₀ : real (extension M g) (g.name τ))
    {y : (extension M g).obj} (v₀ : Visible (checkInclusion M g) y (Collected V A₁ f₁ G₀)) :
    let E := extension M g
    let e := checkInclusion M g
    ∀ z, E.mem z (g.name τ) ↔ E.mem z E.omega ∧
      ∃ p, E.mem p y ∧ E.atPair (e.j (V.app f₁ K₁)) z p := by
  intro E e z
  have u := (simultaneous w c h₂ i k g g₀ l a₀).2.2
  constructor
  · intro d₀
    have m := (E.laws.power_spec _ _).mp real₀ _ d₀
    obtain ⟨n,t,rfl⟩ := (Reading.digit e z).mp m
    obtain ⟨p,h,r⟩ := (u _ t).mp d₀
    exact ⟨m,_,(v₀ _).mpr ⟨p,h,rfl⟩,(e.graph _ _ _).mpr r⟩
  rintro ⟨m,x,r,h⟩
  obtain ⟨n,t,rfl⟩ := (Reading.digit e z).mp m
  obtain ⟨u₀,b₀,rfl⟩ := (v₀ _).mp r
  exact (u _ t).mpr ⟨u₀,b₀,(e.graph _ _ _).mp h⟩

end IU13B1.Hulls
