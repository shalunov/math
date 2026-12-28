import ModelSeparation1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M)

include W in
/-- The two forcing clauses on the original posets. The model assertions hold
    for every simultaneous realization of the displayed projections. -/
theorem uni_lmsw56_zfc_forcing :
    ∃ a b c t, Levels M l a b c t ∧
      (∃ D : FirstStages M a c t, ∀ G, Generic D.full G → FirstModels B D b G) ∧
      ∃ P : Plain M a b c, ∃ O H X F J, ∃ C : Comparison P O H, SignedStage C X F J ∧
        ∃ τ r, ∃ A : Continuation C τ r, PrintedEndings A ∧
          (∀ G, Generic A.full G → OrdinaryWorld M (extension A.full G) ∧
            PositiveModel (extension A.full G) a b c) ∧
          (∀ I, Generic C.full I → OrdinaryWorld M (extension C.full I) ∧
            CohenModel (extension C.full I) a b c) ∧
          (∀ K, Generic P.full K → OrdinaryWorld M (extension P.full K) ∧
            PlainOutcome (extension P.full K) a b c) ∧
          ∀ G I K, Synchronized A G I K → ComparisonModels B A G I K := by
  obtain ⟨_,_,_,_,v,⟨D,_⟩,_,_,_,_,_,_,C,s,_,_,A,h⟩ := uni_lmsw56_forcing B
  refine ⟨_,_,_,_,v,⟨D,fun _ g => first_models B W v D g⟩,_,_,_,_,_,_,C,s,_,_,A,h,
    fun G g => ⟨ordinary_world B W g,positive_model B (ordinary_world B W g) (h.sigmaModel G g)⟩,
    fun I i => ⟨ordinary_world B W i,h.cohenModel I i⟩,
    fun K k => ⟨ordinary_world B W k,h.plain K k⟩,fun _ _ _ j => comparison_models B W v h j⟩

include W in
/-- The printed corollary on ordinary transitive ZFC models. Both graph
    continuations use the same intermediate valuation. Both Cohen endings
    use the same realized reals. The first model uses its own Cohen family. -/
theorem uni_lmsw56_models [Countable ↥M] :
    ∃ a b c t, Levels M l a b c t ∧
      ∃ D : FirstStages M a c t, ∃ J, FirstModels B D b J ∧
      ∃ P : Plain M a b c, ∃ O H X F L, ∃ C : Comparison P O H, SignedStage C X F L ∧
        ∃ τ r, ∃ A : Continuation C τ r, PrintedEndings A ∧
          ∃ G I K, ComparisonModels B A G I K ∧
            FourWorlds M (extension D.full J) (extension A.full G) (extension C.full I)
              (extension P.full K) a b c := by
  obtain ⟨_,_,_,_,v,⟨D,d⟩,_,_,_,_,_,_,C,s,_,_,A,h,_,_,_,z⟩ := uni_lmsw56_zfc_forcing B W
  obtain ⟨J,j⟩ := m3_sample B v D
  obtain ⟨G,I,K,e⟩ := simultaneous B v s A
  have k := z G I K e
  exact ⟨_,_,_,_,v,D,J,d J j,_,_,_,_,_,_,C,s,_,_,A,h,G,I,K,k,four_worlds B (d J j) k⟩

/-- The input is the transitive GCH ground with its internal cardinal scale.
    This theorem makes no assertion about extracting a well-founded model
    from syntactic consistency. -/
def HasGCHGround : Prop :=
  ∃ M l : ZFSet.{u}, Countable ↥M ∧ Ground M l ∧ TransitiveZFC M

theorem uni_lmsw56_relative (h : HasGCHGround.{u}) :
    ∃ M l a b c t M₃ N L T : ZFSet.{u},
      Ground M l ∧ TransitiveZFC M ∧ Levels M l a b c t ∧ FourWorlds M M₃ N L T a b c := by
  obtain ⟨M,l,m,B,W⟩ := h
  let _ : Countable ↥M := m
  obtain ⟨_,_,_,_,v,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := uni_lmsw56_models B W
  exact ⟨M,l,_,_,_,_,_,_,_,_,B,W,v,h⟩

end IU1634.Internal
