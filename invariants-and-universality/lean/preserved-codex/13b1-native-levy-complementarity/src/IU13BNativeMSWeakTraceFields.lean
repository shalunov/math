import IU13BNativeMSGlobalRankStock

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem exact_weak_candidate_stage_projection {π H l r S I F : M.obj}
    (fm : M.Map F I S)
    (shape : ∀ t, M.mem t S → ∃ j n z a, WeakStageKey M t j n z a ∧
      WeakCandidateStage M π H l r M.omega j n z a) :
    ∃ J L Z A, M.Map J I M.omega ∧ M.Map L I M.omega ∧
      M.Map Z I (M.power M.omega) ∧ M.Map A I (M.power M.omega) ∧
      ∀ i, M.mem i I →
        WeakStageKey M (M.app F i) (M.app J i) (M.app L i) (M.app Z i) (M.app A i) ∧
        WeakCandidateStage M π H l r M.omega (M.app J i) (M.app L i) (M.app Z i) (M.app A i) := by
  obtain ⟨P,p⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Q,q⟩ := M.cartesian M.omega P
  obtain ⟨K,k⟩ := M.cartesian M.omega Q
  have fk : M.Map F I K := ⟨fm.1,fun i ii => by
    obtain ⟨j,n,z,a,⟨v,u,rfl,rfl,e⟩,h⟩ := shape _ (fm.2 _ ii).1
    have zr : real M z := (M.laws.power_spec _ _).mpr
      (fun u uz => M.omega_ord.1 _ h.2.1 _ (h.2.2.2.2.1 _ uz))
    have ar : real M a := (M.laws.power_spec _ _).mpr
      (fun u ua => M.omega_ord.1 _ h.2.1 _ (h.2.2.2.2.2.1 _ ua))
    exact ⟨(k _).mpr ⟨_,_,h.1,(q _).mpr ⟨_,_,h.2.1,(p _).mpr ⟨_,_,zr,ar,rfl⟩,rfl⟩,e⟩,(fm.2 _ ii).2⟩⟩
  obtain ⟨J,jm,jR⟩ := actual_pair_component_map .left k fk
  obtain ⟨F₁,f₁,fR⟩ := actual_pair_component_map .right k fk
  obtain ⟨L,lm,lR⟩ := actual_pair_component_map .left q f₁
  obtain ⟨F₂,f₂,gR⟩ := actual_pair_component_map .right q f₁
  obtain ⟨Z,zm,zR⟩ := actual_pair_component_map .left p f₂
  obtain ⟨A,am,aR⟩ := actual_pair_component_map .right p f₂
  refine ⟨J,L,Z,A,jm,lm,zm,am,fun i ii => ?_⟩
  obtain ⟨j,n,z,a,⟨v,u,rfl,rfl,e⟩,h⟩ := shape _ (fm.2 _ ii).1
  have fj := jR _ _ _ ii e
  have dn := fR _ _ _ ii e
  have fl := lR _ _ _ ii dn
  have de := gR _ _ _ ii dn
  have fz := zR _ _ _ ii de
  have fa := aR _ _ _ ii de
  rw [show M.app J i = j from fj,show M.app L i = n from fl,
    show M.app Z i = z from fz,show M.app A i = a from fa]
  exact ⟨⟨_,_,rfl,rfl,e⟩,h⟩

end IU13B1.NativeProjection
