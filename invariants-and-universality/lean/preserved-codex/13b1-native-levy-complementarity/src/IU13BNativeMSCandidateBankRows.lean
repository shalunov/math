import IU13BNativeMSCandidateBankIngress
import IU13BNativeMSIndexedStageFields

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_candidate_tower_rows {κ J H I P K Stock G A B : M.obj}
    (prod : M.Product I M.omega P) (keys : M.Product M.omega (M.power M.omega) K)
    (hm : M.Map H M.omega M.omega) (gm : M.Map G K Stock)
    (shape : ∀ x, M.mem x I → ∃ z a, x = M.ordered z a)
    (packed : ∀ x, M.mem x K → PackStage M κ M.omega J (M.app A x) (M.app B x) (M.app G x))
    (f : StageField) :
    ∃ V S C, M.Map C I S ∧ (∀ x, M.mem x I → M.Map (M.app C x) M.omega V) ∧
      ∀ z a j, M.mem (M.ordered z a) I → M.mem j M.omega →
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        StageFieldRead M f (M.app G (M.ordered j u)) (M.app (M.app C (M.ordered z a)) j) := by
  obtain ⟨F,fm,fRead⟩ := actual_candidate_prefix_key_map prod keys hm shape
  obtain ⟨V,Y,ym,yRead⟩ := packed_stage_field_at f gm (fun x xk => ⟨_,_,packed _ xk⟩)
  obtain ⟨D,dm,dRead⟩ := internal_map_compose fm ym
  obtain ⟨S,C,cm,cRead⟩ := actual_model_curry prod dm
  refine ⟨V,S,C,cm,fun x xi => (cRead _ xi).1,fun z a j xi jw => ?_⟩
  obtain ⟨u,pu,t⟩ := fRead _ _ _ xi jw
  have xp := (prod _).mpr ⟨_,_,xi,jw,rfl⟩
  have uK := (fm.2 _ xp).1
  rw [t] at uK
  refine ⟨u,pu,?_⟩
  rw [(cRead _ xi).2 _ jw,dRead _ xp,t]
  exact yRead _ uK

end IU13B1.NativeProjection
