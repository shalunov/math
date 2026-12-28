import LoomPullFilter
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

theorem generic_output (sys : System V P L T D₀ φ ψ) (v₀ : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (m : Network V ζ Γ P b X₁ Y₁ T₁ S)
    (a : Rise.Ready V P L A) (l : BitGuard V ζ P L Γ A)
    (M : Presentation (internalOrder sys.iter.orderOn)) (w : Setup M H A U f J b π₀ τ d r v X Y Z forms)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    {s t u : (extension M g).obj} (s₀ : (extension M g).Map s ((checkInclusion M g).j V.omegaTwo) (C (extension M g)))
    (p : TapeOf (extension M g) ((checkInclusion M g).j π) ((checkInclusion M g).j b) s t)
    (q : Induces V (checkInclusion M g) ζ π Γ P A (fun a =>
      (extension M g).app s ((checkInclusion M g).j a)) G)
    (z : Computed (extension M g) (extension M g).omega (extension M g).empty (extension M g).one
      ((checkInclusion M g).j π) ((checkInclusion M g).j X₁) ((checkInclusion M g).j Y₁)
      ((checkInclusion M g).j T₁) ((checkInclusion M g).j S) t (extension M g).omega u) :
    let E := extension M g
    let e := checkInclusion M g
    let hit := Reading.Pass E (e.j π₀) (e.j d) (e.j r) (e.j X) (e.j Y) (SetOf E u)
    (hit ↔ Hits V P L A G) ∧ (hit → Transport e (Stream V b G) (SetOf E u)) := by
  intro E e hit
  have j := a.2.2.1
  have pull (d₀ : hit) : Transport e (Stream V b G) (SetOf E u) := by
    obtain ⟨I,h,o,k⟩ := pass_inside M w e ((E.laws.power_spec _ _).mpr z.1) d₀
    have r₀ := local_graph sys.iter.orderOn M o
    have d' := (equation_filter sys.iter m w.read.domain w.read.full j r₀.inside s₀ p k).mp z.2.2
    have y : InternalTrace e A G := ⟨_,fun _ _ => in_filter M g _⟩
    obtain rfl := same_filter sys v₀ c a l g y h r₀ q d'
    rwa [stream_sub w.read.domain] at k
  refine ⟨⟨fun i => (hits_graph sys.iter.orderOn M).mp ((true_test w.read w.masks w.old w.tests g).mp
    ((pull i).pass.mp i)),?_⟩,pull⟩
  intro h
  obtain ⟨F,b₀,x⟩ := real_stream (M := M) g w.read.domain
  have i := trace_induces sys v₀ c a l g h q
  have k : Transport e (Stream V b (Trace V A G)) (SetOf E F) := by
    rw [stream_sub w.read.domain]
    exact x
  have r := (equation_filter sys.iter m w.read.domain w.read.full j
    (fun _ v => ⟨v.1,g.valid _ v.2⟩) s₀ p k).mpr i
  have eq : u = F := by
    apply E.laws.ext
    intro y
    by_cases v : E.mem y E.omega
    · exact consistent (narrow_up (network_narrow sys v₀ c m) e)
        (network_rank sys.iter w.read.domain m e) z
        ⟨(E.laws.power_spec _ _).mp b₀,⟨refl _,fun _ _ _ i _ => i⟩,r⟩ v v
    exact iff_of_false (fun l => v (z.1 _ l)) (fun l => v ((E.laws.power_spec _ _).mp b₀ _ l))
  subst u
  exact x.pass.mpr ((true_test w.read w.masks w.old w.tests g).mpr ((hits_graph sys.iter.orderOn M).mpr h))

end IU13B2.Dyadic.InternalTree.Loom
