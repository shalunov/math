import WeftOutputTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}
variable {T₁ π₀ Z J : V.obj} {forms : List Formula}

variable {X₁ Y₁ : V.obj} {M : Presentation O}

theorem actual_output (sys : System V P L T D₀ φ ψ) (v₀ : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (m : Network V ζ Γ P b X₁ Y₁ T₁ S)
    (a : Rise.Ready V P L A) (l : BitGuard V ζ P L Γ A)
    (M : Presentation (internalOrder sys.iter.orderOn)) (w : Setup M H A U f J b π₀ τ d r v X Y Z forms)
    (n₀ : V.mem n V.omega) (p₂ : V.app b n = p)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {s t K u : (extension M g).obj} (s₀ : (extension M g).Map s ((checkInclusion M g).j V.omegaTwo) (C (extension M g)))
    (p₀ : TapeOf (extension M g) ((checkInclusion M g).j π) ((checkInclusion M g).j b) s t)
    (q : Induces V (checkInclusion M g) ζ π Γ P A (fun a =>
      (extension M g).app s ((checkInclusion M g).j a)) G)
    (t₀ : (extension M g).mem t (C (extension M g)))
    (test : let e := checkInclusion M g
            OutputTest (extension M g) (e.j π) (e.j X₁) (e.j Y₁) (e.j T₁) (e.j S)
              (e.j π₀) (e.j d) (e.j r) (e.j X) (e.j Y) (e.j v) (e.j n) K u) :
    let E := extension M g
    (E.mem t K ↔ p ∈ G ∧ Hits V P L A G) ∧
      (E.mem t K → E.mem (g.name τ) (C E) → g.name τ = E.app u t) := by
  intro E
  let j := checkInclusion M g
  obtain ⟨_,B,_,o,R⟩ := test
  obtain ⟨k₀,s'⟩ := R _ t₀
  obtain ⟨h,e⟩ := generic_output sys v₀ c m a l M w g s₀ p₀ q (o.2 _ t₀)
  have y : n ∈ Stream V b G ↔ p ∈ G := ⟨fun x => p₂ ▸ x.2,fun x => ⟨n₀,p₂.symm ▸ x⟩⟩
  have eq : E.mem t K ↔ p ∈ G ∧ Hits V P L A G := by
    refine k₀.trans ⟨fun x => ⟨y.mp (((e x.2).member _).mp x.1),h.mp x.2⟩,?_⟩
    intro x
    exact ⟨((e (h.mpr x.2)).member _).mpr (y.mpr x.1),h.mpr x.2⟩
  refine ⟨eq,?_⟩
  intro x a₀
  have i := e (k₀.mp x).2
  have c₀ := w.read.digit g ((w.read.test _).mpr ((hits_graph sys.iter.orderOn M).mpr (eq.mp x).2))
  apply E.laws.ext
  intro b₀
  by_cases r₀ : E.mem b₀ E.omega
  · obtain ⟨_,k₁,rfl⟩ := (digit j _).mp r₀
    exact (c₀ _ k₁).trans ((i.scan _).symm.trans (s' _ r₀).symm)
  exact iff_of_false (fun z₀ => r₀ ((E.laws.power_spec _ _).mp a₀ _ z₀))
    (fun z₀ => r₀ ((E.laws.power_spec _ _).mp (B.1.2 _ t₀).1 _ z₀))

end IU13B2.Dyadic.InternalTree.Loom
