import SharpMarkedBounded
import SharpMarkedElementaryClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par : V.obj}

theorem sharp_marked_internal_power {x : V.obj} (hx : sharpLiteralConstructible V Par x) :
    ∃ P, sharpLiteralConstructible V Par P ∧ ∀ y, V.mem y P ↔
      sharpLiteralConstructible V Par y ∧ V.sub y x := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have classEq (x : V.obj) : sharpPackedConstructible V p x ↔ sharpLiteralConstructible V Par x := by
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [same]
  obtain ⟨T,rt⟩ := V.cut (V.power x) (V.env p)
    (fun s => sharpPackedConstructible V (s 1) (s 0)) (sharp_packed_constructible_definable V 1 0)
  change ∀ y, V.mem y T ↔ V.mem y (V.power x) ∧ sharpPackedConstructible V p y at rt
  have rt' (y : V.obj) : V.mem y T ↔ sharpLiteralConstructible V Par y ∧ V.sub y x := by
    rw [rt,V.laws.power_spec,classEq,and_comm]
  obtain ⟨a,A,oa,ha,sA⟩ := sharp_marked_bounded_collection (fun y h => ((rt' y).mp h).1)
  have Ac := sharp_marked_stage_is_member oa ha
  obtain ⟨b,B,ob,hb,xB,AB⟩ := sharp_marked_two_members hx Ac
  have tb := sharp_marked_stage_transitive ob hb
  have sB (y : V.obj) (yt : V.mem y T) : V.mem y B := tb _ AB _ (sA _ yt)
  obtain ⟨W,w,step⟩ := sharp_marked_next ob hb
  refine ⟨T,⟨_,W,sharp_succ_ordinal ob,w,?_⟩,rt'⟩
  rcases step with ⟨nil,_⟩|⟨_,st⟩
  · rw [nil] at xB
    exact (V.laws.empty_spec _ xB).elim
  · obtain ⟨g,gm,gx⟩ := sharp_constant_assignment V xB
    obtain ⟨Q,q,rq⟩ := sharp_ordinary_def_row st (.all (.imp (.mem 0 1) (.mem 0 2))) gm
    have eq : Q = T := V.laws.ext _ _ fun y => by
      rw [rq,rt']
      simp only [sharpClassSat,push,sharpExternalEnv,map_at gm (gx _ (sharp_tag_natural V 0))]
      exact ⟨fun ⟨yB,h⟩ => ⟨⟨b,B,ob,hb,yB⟩,fun z zy => h _ (tb _ yB _ zy) zy⟩,
        fun ⟨yc,sub⟩ => ⟨sB _ ((rt' _).mpr ⟨yc,sub⟩),fun z _ zy => sub _ zy⟩⟩
    exact eq ▸ q

end IU13B2.Dyadic.InternalTree.Loom
