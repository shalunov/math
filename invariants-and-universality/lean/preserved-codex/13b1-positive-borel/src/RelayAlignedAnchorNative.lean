import RelayAlignedOldFactorNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Data before factoring. The restriction refers only to the incoming
chart and a pre-existing map on the predecessor's ambient rank. -/
def NominalOldStep (e : Inclusion V M) (A T f : V.obj) (Q c : M.obj) :=
  ∃ δ W H κ ℓ θ R Y j I K Z V₀ E₁ E₂ G W₀ q,
    NominalIssuer V δ W H κ ℓ θ A R Y j ∧
    NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f ∧
    ∃ X Y' p r, Elementary M X Y' p ∧ M.isTrans X ∧ M.isTrans Y' ∧
      M.sub (e.j (V.app W δ)) X ∧ M.atPair p (e.j A) Q ∧ M.sub c p ∧
      NominalOldReading e ℓ I K E₁ p r Y'

/-- Compute the literal anchor at the incoming graph, without
specifying any chart on the successor or a factorization of c. -/
theorem actual_aligned_anchor {A T f : V.obj} {Q c : M.obj}
    (e : Inclusion V M) (ta : V.isTrans A) (tt : V.isTrans T)
    (fm : V.Map f A T) (cm : M.Map c (e.j A) Q) (step : NominalOldStep e A T f Q c) :
    ∃ k, Elementary M (e.j T) Q k ∧ ∀ x, M.mem x (e.j A) →
      M.app k (M.app (e.j f) x) = M.app c x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,a,_,_,p,_,el,tx,ty,inc,aq,sub,read⟩ := step
  obtain ⟨k,ke,ev⟩ := actual_aligned_old_factor e w ta tt fm a el tx ty inc read
  rw [map_at el.1 aq] at ke
  refine ⟨k,ke,?_⟩
  intro x xa
  have cx : M.atPair p x (M.app c x) := sub _ (cm.2 _ xa).2
  obtain ⟨u,ua,rfl⟩ := (e.members _ _).mp xa
  rw [lift_app e fm ua,ev _ ua,map_at el.1 cx]

/-- A nominal play uses the tree's own stages and a graph selected by
its arrow relation. I retains indices. No successor chart is specified. -/
def NominalOldPlay (e : Inclusion V M) (L O J I : V.obj) (π Q : M.obj) :=
  ∀ i, V.mem i I → ∀ c, CopyPosition M (e.j L) (e.j O) (e.j J) π Q (e.j i) c →
    ∃ j f, V.mem j I ∧ V.atPair O i j ∧ StageArrow V J i j f ∧
      NominalOldStep e (V.app L i) (V.app L j) f Q c

end IU13B2.Dyadic.InternalTree.Loom.RankSets
