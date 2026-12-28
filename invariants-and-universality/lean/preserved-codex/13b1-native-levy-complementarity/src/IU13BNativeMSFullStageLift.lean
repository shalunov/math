import IU13BNativeMSStageCarrierLift
import IU13BNativeMSLiftPushforward

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_sorted_label_stage_lifts (e : Inclusion M E)
    {κ J i A B X Y p ν : M.obj} {J' : E.obj}
    (iw : M.mem i M.omega)
    (s : SortedLabelStage M κ J i A B X Y p ν)
    (fil : PowerFilter M X (M.app J i))
    (scope : ∀ b, M.mem b (M.app J i) → M.sub b X)
    (src : NativeSupportLift e X (M.app J i) (E.app J' (e.j i))) :
    ∃ ν', NativeSupportLift e Y ν ν' ∧
      SortedLabelStage E (e.j κ) J' (e.j i) (e.j A) (e.j B) (e.j X) (e.j Y) (e.j p) ν' := by
  obtain ⟨words,labels,graph,f,sort,inj,onto,lt,read⟩ := exact_sorted_stage_carrier_and_graph_lift e iw s
  obtain ⟨ν',h,m⟩ := native_lifted_label_measure_actual e s.labelMap s.mass fil scope src
  exact ⟨ν',h,⟨⟨f,sort,inj,onto,lt,read⟩,words,labels,graph,m⟩⟩

end IU13B1.NativeProjection
