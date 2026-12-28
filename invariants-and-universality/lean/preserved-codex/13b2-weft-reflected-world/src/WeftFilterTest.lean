import WeftReadFilter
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}
theorem cut_output (it : Iteration V P L T D₀) (sig : PriorSignals V ζ Γ P L)
    (m : Network V ζ Γ P b X₁ Y₁ T₁ S)
    (j : ClosedDomains V P A) (closed : Lifts V P L A) (l : BitGuard V ζ P L Γ A)
    (M : Presentation (internalOrder it.orderOn)) (w : Setup M H A U f J b π₀ τ d r v X Y Z forms)
    (g : Generic (internalOrder it.orderOn) G)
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
  have pull (d₀ : hit) : Transport e (Stream V b G) (SetOf E u) := by
    obtain ⟨I,h,o,k⟩ := pass_inside M w e ((E.laws.power_spec _ _).mpr z.1) d₀
    have r₀ := local_graph it.orderOn M o
    have d' := (equation_filter it m w.read.domain w.read.full j r₀.inside s₀ p k).mp z.2.2
    have y : InternalTrace e A G := ⟨_,fun _ _ => in_filter M g _⟩
    obtain rfl := cut_filter it sig j closed l g y h r₀ q d'
    rwa [stream_sub w.read.domain] at k
  refine ⟨⟨fun i => (hits_graph it.orderOn M).mp ((true_test w.read w.masks w.old w.tests g).mp
    ((pull i).pass.mp i)),?_⟩,pull⟩
  intro h
  obtain ⟨F,b₀,x⟩ := real_stream (M := M) g w.read.domain
  have good := (true_test w.read w.masks w.old w.tests g).mpr ((hits_graph it.orderOn M).mpr h)
  have ok : LocalFilter V M.carrier M.edges A (Trace V A G) := by
    apply (Reading.pass_iff w.read w.masks (fun _ x => x.1)).mp
    rwa [stream_sub w.read.domain]
  have i := cut_trace it sig j closed l g (local_graph it.orderOn M ok) q
  have k : Transport e (Stream V b (Trace V A G)) (SetOf E F) := by
    rw [stream_sub w.read.domain]
    exact x
  have r := (equation_filter it m w.read.domain w.read.full j
    (fun _ v => ⟨v.1,g.valid _ v.2⟩) s₀ p k).mpr i
  have eq : u = F := by
    apply E.laws.ext
    intro y
    by_cases v : E.mem y E.omega
    · exact consistent (narrow_up (cut_narrow sig m) e)
        (network_rank it w.read.domain m e) z
        ⟨(E.laws.power_spec _ _).mp b₀,⟨refl _,fun _ _ _ i _ => i⟩,r⟩ v v
    exact iff_of_false (fun l => v (z.1 _ l)) (fun l => v ((E.laws.power_spec _ _).mp b₀ _ l))
  subst u
  exact x.pass.mpr ((true_test w.read w.masks w.old w.tests g).mpr ((hits_graph it.orderOn M).mpr h))

theorem cut_readback (it : Iteration V P L T D₀) (sig : PriorSignals V ζ Γ P L)
    (m : Network V ζ Γ P b X₁ Y₁ T₁ S)
    (j : ClosedDomains V P A) (closed : Lifts V P L A) (l : BitGuard V ζ P L Γ A)
    (M : Presentation (internalOrder it.orderOn)) (w : Setup M H A U f J b π₀ τ d r v X Y Z forms)
    (n₀ : V.mem n V.omega) (p₂ : V.app b n = p)
    (g : Generic (internalOrder it.orderOn) G)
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
  let inc := checkInclusion M g
  obtain ⟨_,B,_,o,R⟩ := test
  obtain ⟨k₀,s'⟩ := R _ t₀
  obtain ⟨h,e⟩ := cut_output it sig m j closed l M w g s₀ p₀ q (o.2 _ t₀)
  have y : n ∈ Stream V b G ↔ p ∈ G := ⟨fun x => p₂ ▸ x.2,fun x => ⟨n₀,p₂.symm ▸ x⟩⟩
  have eq : E.mem t K ↔ p ∈ G ∧ Hits V P L A G := by
    refine k₀.trans ⟨fun x => ⟨y.mp (((e x.2).member _).mp x.1),h.mp x.2⟩,?_⟩
    intro x
    exact ⟨((e (h.mpr x.2)).member _).mpr (y.mpr x.1),h.mpr x.2⟩
  refine ⟨eq,?_⟩
  intro x a₀
  have i := e (k₀.mp x).2
  have c₀ := w.read.digit g ((w.read.test _).mpr ((hits_graph it.orderOn M).mpr (eq.mp x).2))
  apply E.laws.ext
  intro b₀
  by_cases r₀ : E.mem b₀ E.omega
  · obtain ⟨_,k₁,rfl⟩ := (digit inc _).mp r₀
    exact (c₀ _ k₁).trans ((i.scan _).symm.trans (s' _ r₀).symm)
  exact iff_of_false (fun z₀ => r₀ ((E.laws.power_spec _ _).mp a₀ _ z₀))
    (fun z₀ => r₀ ((E.laws.power_spec _ _).mp (B.1.2 _ t₀).1 _ z₀))

end IU13B2.Dyadic.InternalTree.Loom
