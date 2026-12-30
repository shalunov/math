import SharpActualEMAtOne
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- The internal family of all subsets of I satisfying the single-coordinate
selector test in the prescribed frame. -/
def sharpEMStepStock (G : SharpEMDecoder V) (A W Q T I Z : V.obj) : Prop :=
  ∀ Y, V.mem Y Z ↔ V.sub Y I ∧ sharpEMNegativeStep G A W Q T (fun i => V.mem i Y)

theorem sharp_actual_em_step_stock (G : SharpEMDecoder V) {A γ v W Q D F T I : V.obj}
    (og : V.Ordinal γ) (ag : V.sub A γ) (h : sharpEMCutFrame V A v W Q D F T)
    (ord : ∀ i, V.mem i I → V.Ordinal i ∧ V.mem γ i) :
    ∃ Z, sharpEMStepStock G A W Q T I Z := by
  have test := sharp_actual_em_uniform_good (J := fun M _ w i => M.mem i w)
    (fun _ w i => sharpEMUniform.atom i w) 1 2 3 4 1 0 5
  obtain ⟨Z,read⟩ := V.cut (V.power I) (push A (push W (push D (push T (V.env I)))))
    (fun s => sharpEMFrameGood V (s 1) (s 2) (s 3) (s 4)
      (fun i => V.mem i (s 0) ∧ V.mem i (s 5))) (test.asDef V)
  change ∀ Y, V.mem Y Z ↔ V.mem Y (V.power I) ∧ sharpEMFrameGood V A W D T
    (fun i => V.mem i Y ∧ V.mem i I) at read
  refine ⟨Z,fun Y => ?_⟩
  rw [read,V.laws.power_spec]
  refine and_congr_right fun yi => ?_
  have same : (fun i => V.mem i Y ∧ V.mem i I) = (fun i => V.mem i Y) :=
    funext fun i => propext ⟨And.left,fun y => ⟨y,yi _ y⟩⟩
  rw [same]
  exact (sharp_actual_em_negative_step G h og ag
    (P := fun i => V.mem i Y) (fun i y => ord _ (yi _ y))).symm

theorem SharpEMStepStock.down {G : SharpEMDecoder V} {A W Q T I Z X Y : V.obj}
    (stock : sharpEMStepStock G A W Q T I Z) (yz : V.mem Y Z) (xy : V.sub X Y) :
    V.mem X Z := by
  obtain ⟨yi,step⟩ := (stock _).mp yz
  exact (stock _).mpr ⟨fun i x => yi i (xy i x),sharp_actual_em_step_subset xy step⟩

alias sharpEMStepStock.down := SharpEMStepStock.down

end IU13B2.Dyadic.InternalTree.Loom
