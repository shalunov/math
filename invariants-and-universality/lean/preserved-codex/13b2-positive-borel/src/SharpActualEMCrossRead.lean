import SharpActualEMCrossHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
set_option maxHeartbeats 60000000
variable {V : ZFCModel.{0}} {A U W X Z z x c a b t r N P : V.obj}
  {w : Nat → V.obj} {J : SharpTruthFrame V X A}

/-- The bounded frame reader instantiated at membership of the input pair. -/
def sharpEMCrossTruth : Formula :=
  sharpFEx (sharpFEx (sharpFAnd sharpBNewStock
    (sharpFAnd sharpBNewSupport.compile (sharpFAnd sharpBNewEquations.compile (.mem 2 0)))))

def sharpEMCrossTest : Formula :=
  sharpFAnd (sharpBOrdered 0 4 1).compile (sharpFAnd (sharpBMap 1 7 3).compile
    (sharpFAnd (sharpBAssignmentPush 3 7 8 5 1 2).compile
      (sharpRename (push 0 (push 3 (fun n => n+6))) sharpEMCrossTruth)))

theorem sharp_actual_em_cross_bit (d : SharpEMNameDomain V A w U)
    (xu : V.mem X U) (j : SharpEMFrameAt V (fun z => V.mem z U) w X A J)
    (eu : V.mem J.E U) (su : V.mem J.S U) (tu : V.mem t U) :
    sharpClassSat V.mem (fun z => V.mem z U) (push t (push X w)) sharpEMCrossTruth ↔
      V.mem t J.S := by
  let I := fun z => V.mem z U
  have tr (a b) (au : I a) (ba : V.mem b a) := d.tr _ au _ ba
  have valid : ∀ k, I (sharpNewDefParameters J t k) := by
    rw [j.params]
    exact sharp_inner_env_push (sharp_inner_env_push (I := I) d.slots xu) tu
  rw [← j.params]
  exact (sharp_actual_em_frame_read tr J j.root t valid j.full (.mem 2 0)).trans
    ⟨fun h => h.2.2,fun h => ⟨eu,su,h⟩⟩

theorem sharp_actual_em_cross_test (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U)
    (xu : V.mem X U) (j : SharpEMFrameAt V (fun z => V.mem z U) w X A J)
    (eu : V.mem J.E U) (su : V.mem J.S U) (cu : V.mem c U)
    (ae : V.mem a J.E) (zu : V.mem z U) (bu : V.mem b U) (tu : V.mem t U) :
    sharpClassSat V.mem (fun z => V.mem z U)
      (push t (push b (push z (push X (push c (push a w)))))) sharpEMCrossTest ↔
      t = V.ordered c b ∧ V.mem b J.E ∧ sharpAssignmentPush V a b z ∧ V.mem t J.S := by
  let I := fun z => V.mem z U
  let s := push t (push b (push z (push X (push c (push a w)))))
  have tr (a b) (au : I a) (ba : V.mem b a) := d.tr _ au _ ba
  have valid : ∀ k, I (s k) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push
      (sharp_inner_env_push (sharp_inner_env_push (I := I) d.slots (tr _ _ eu ae)) cu)
      xu) zu) bu) tu
  unfold sharpEMCrossTest
  rw [sharp_sat_and_class,sharp_sat_and_class,sharp_sat_and_class,
    (sharpBOrdered 0 4 1).absolute I tr _ valid,sharp_bordered_sat,
    (sharpBMap 1 7 3).absolute I tr _ valid,sharp_bmap_sat,
    (sharpBAssignmentPush 3 7 8 5 1 2).absolute I tr _ valid,
    sharp_bassignment_push_sat s 3 7 8 5 1 2 g.omega g.zero (J.env _ ae),
    sharp_actual_em_rename_sat]
  have eq : s ∘ push 0 (push 3 (fun n => n+6)) = push t (push X w) := by
    funext n
    rcases n with _|_|n <;> rfl
  refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl ?_))
  · change V.Map b (w 1) X ↔ _
    rw [g.omega,j.full]
    exact ⟨fun h => ⟨bu,h⟩,And.right⟩
  · rw [eq]
    exact sharp_actual_em_cross_bit d xu j eu su tu

end IU13B2.Dyadic.InternalTree.Loom
