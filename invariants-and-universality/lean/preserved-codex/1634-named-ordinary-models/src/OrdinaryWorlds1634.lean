import PlainIteration1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M) {a b c t O H τ r : ZFSet.{u}}
    (v : Levels M l a b c t)

/-- Every ordinal and every witness is read in one and the same model. -/
structure OrdinaryWorld (M N : ZFSet.{u}) : Prop extends TransitiveZFC N where
  includeGround : M ⊆ N
  ordinals : SameOrdinals M N
  naturals : Infinite N omega

include B in
theorem infinite_naturals (N : ZFSet.{u}) : Infinite N omega := by
  refine ⟨⟨B.natInfinite.1.1,?_⟩,B.natInfinite.2⟩
  rintro i m ⟨f,n,e⟩
  have d := finite_domain (M := N) (d := omega) ⟨i,m,f,n,e⟩
  have u : (Set.univ : Set ℕ).Finite := (d.preimage
    (Set.injOn_of_injective number_injective.{u})).subset (fun j _ => number_mem j)
  exact Set.infinite_univ u

include B W in
theorem ordinary_world {P : InternalForcing M} {G : Set P.Conditions} (g : Generic P G) :
    OrdinaryWorld M (extension P G) :=
  ⟨ordinary_zfc B W g,stock_in_extension P g B.axioms.basic,
    same_ordinals B g W.collection,infinite_naturals B _⟩

structure FirstModels (B : Ground M l) (D : FirstStages M a c t) (b : ZFSet.{u})
    (G : Set D.full.Conditions) : Prop extends FirstOutcome D b G where
  generic : Generic D.full G
  m2 : OrdinaryWorld M (extension D.prep (D.m3.left G))
  m3 : OrdinaryWorld M (extension D.full G)
  includes : extension D.prep (D.m3.left G) ⊆ extension D.full G
  sequences : NoNewOrdinalSequences M (extension D.prep (D.m3.left G))
  last : CohenAfter B D.prep D.reals (D.m3.left G) (D.m3.right G) c (extension D.full G)

include W v in
theorem first_models (D : FirstStages M a c t) {G} (g : Generic D.full G) :
    FirstModels B D b G := by
  have f := first_outcome B v D g
  exact ⟨f,g,ordinary_world B W f.inputs.1,ordinary_world B W g,D.m3.left_models B W g,
    m2_ordinals B W.collection v D g,⟨_,D.m3.cohen_ending B W g (v.steps B).2.2 D.add⟩⟩

variable {P : Plain M a b c} {C : Comparison P O H} {A : Continuation C τ r}

structure ComparisonModels (B : Ground M l) (A : Continuation C τ r)
    (G : Set A.full.Conditions) (I : Set C.full.Conditions) (K : Set P.full.Conditions) :
    Prop extends Synchronized A G I K where
  locked : OrdinaryWorld M (extension P.locked (P.last.right K))
  middle : OrdinaryWorld M (extension C.graph (restrictFilter C.graph G))
  lower : extension P.locked (P.last.right K) ⊆ extension C.graph (restrictFilter C.graph G)
  upper : extension C.graph (restrictFilter C.graph G) ⊆ extension A.full G
  intermediate : GraphUniversal (extension C.graph (restrictFilter C.graph G)) b
    (val C.graph (restrictFilter C.graph G) C.host)
  table : UniversalSquare (extension C.graph (restrictFilter C.graph G)) b
    (val C.graph (restrictFilter C.graph G) τ)
  overGraph : CohenAfter B C.graph P.add (restrictFilter C.graph G) (C.ending.right I)
    b (extension C.full I)
  overLock : CohenAfter B P.locked P.add (P.last.right K) (C.ending.right I)
    b (extension P.full K)
  positiveModel : OrdinaryWorld M (extension A.full G) ∧ SigmaModel (extension A.full G) a b c
  cohenModel : OrdinaryWorld M (extension C.full I) ∧ CohenModel (extension C.full I) a b c
  plainModel : OrdinaryWorld M (extension P.full K) ∧ PlainOutcome (extension P.full K) a b c

include W v in
theorem comparison_models (h : PrintedEndings A) {G I K} (j : Synchronized A G I K) :
    ComparisonModels B A G I K := by
  have m := A.above.generic B.space j.positive
  have d := graph_projection B h.signs C
  have f := (h.intermediate _ m).2
  refine ⟨j,?_,ordinary_world B W m,?_,A.above.models B W j.positive,f.1,f.2,?_,?_,
    ⟨ordinary_world B W j.positive,h.sigmaModel G j.positive⟩,
    ⟨ordinary_world B W j.cohen,h.cohenModel I j.cohen⟩,
    ⟨ordinary_world B W j.plain,h.plain K j.plain⟩⟩
  · rw [j.lock]
    exact ordinary_world B W (d.generic B.space m)
  · rw [j.lock]
    exact d.models B W m
  · rw [j.graph,C.ending.project_eq j.cohen]
    exact ⟨_,C.ending.cohen_ending B W j.cohen (v.steps B).2.1 P.reals⟩
  rw [← j.reals]
  exact plain_iteration B W v j.plain

end IU1634.Internal
