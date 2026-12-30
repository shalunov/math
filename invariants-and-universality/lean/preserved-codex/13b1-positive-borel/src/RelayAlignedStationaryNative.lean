import RelayAlignedCanonicalNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The bare original edge, with no reference to the receiving chart. -/
def NominalEdgeAt (M : ZFCModel.{0}) (A T f : M.obj) :=
  ∃ δ W H κ ℓ θ R Y j I K Z V E₁ E₂ G W₀ q,
    NominalIssuer M δ W H κ ℓ θ A R Y j ∧
    NominalShortEdge M κ ℓ A j I K Z V E₁ E₂ G W₀ q T f

/-- On an internally countable predecessor, no full same-model
selected edge can move any point or enlarge the successor. -/
theorem actual_aligned_stationary {A T f u : M.obj}
    (ta : M.isTrans A) (tt : M.isTrans T) (fm : M.Map f A T)
    (nom : NominalEdgeAt M A T f) (um : M.Map u M.omega A) (uo : M.Onto u M.omega A) :
    T = A ∧ ∀ x, M.mem x A → M.app f x = x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,a⟩ := nom
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen w ta tt fm a
  exact actual_aligned_countable w.h w.v w.θo w.δθ w.ax ta o um uo

/-- When the issuer, full table and onto enumerations are all in the
same model, a serial set of original nominal edges alone suffices. The
root chart works unchanged on the retained compatible positions. -/
theorem actual_aligned_stationary_no_rank {L O J F I π Q : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (root : Elementary M (M.app L M.empty) Q π)
    (start : M.mem M.empty I) (sub : M.sub I M.omega)
    (count : ∀ i, M.mem i I → ∃ u, M.Map u M.omega (M.app L i) ∧ M.Onto u M.omega (M.app L i))
    (edge : ∀ i, M.mem i I → ∃ j f, M.mem j I ∧ M.atPair O i j ∧ StageArrow M J i j f ∧
      NominalEdgeAt M (M.app L i) (M.app L j) f) :
    ¬ CopyPositionRank M L O J π Q := by
  obtain ⟨D,prod⟩ := M.cartesian I (M.singleton π)
  have pp : M.mem π (M.singleton π) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  apply actual_copy_stock_excludes_position_rank (W := D) orig root trans
  refine ⟨(prod _).mpr ⟨_,_,start,pp,rfl⟩,?_⟩
  intro i c ic pos
  obtain ⟨a,b,ii,cp,eq⟩ := (prod _).mp ic
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  have eq : c = π := ((M.laws.pair_spec _ _ _).mp cp).elim id id
  subst c
  obtain ⟨j,f,ji,ij,ff,nom⟩ := edge _ ii
  obtain ⟨u,um,uo⟩ := count _ ii
  have jw := sub _ ji
  have fe := orig.admissible _ _ _ pos.1 jw (.inr ij) ff
  obtain ⟨same,fixed⟩ := actual_aligned_stationary (orig.ranks _ pos.1) (orig.ranks _ jw)
    fe.1 nom um uo
  refine ⟨_,π,f,(prod _).mpr ⟨j,_,ji,pp,rfl⟩,jw,ij,ff,?_,?_⟩
  · rw [same]
    exact pos.2.2.1
  · intro x xa
    rw [fixed _ xa]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
