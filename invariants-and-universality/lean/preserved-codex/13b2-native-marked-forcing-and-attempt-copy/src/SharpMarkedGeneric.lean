import SharpMarkedForcingData
import ShuttleGeneric
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

def sharpMarkedDenseFormula : SharpBoundedFormula :=
  (SharpBoundedFormula.allMem 2 (.mem 0 1)).and
    (.allMem 0 (SharpBoundedFormula.someMem 3 (sharpBAtPair 3 0 1)))

theorem sharp_marked_dense_absolute {B P L D : V.obj}
    (pc : sharpLiteralConstructible V B P) (lc : sharpLiteralConstructible V B L)
    (dc : sharpLiteralConstructible V B D) :
    sharpClassSat V.mem (sharpLiteralConstructible V B)
      (push P (push L (V.env D))) sharpMarkedDenseFormula.compile ↔ DenseOn V P L D := by
  let e := push P (push L (V.env D))
  have ins (n : Nat) : sharpLiteralConstructible V B (e n) := by
    rcases n with _|_|n
    · exact pc
    · exact lc
    · exact dc
  refine (sharpMarkedDenseFormula.absolute _ (sharp_literal_constructible_transitive V B) e ins).trans ?_
  unfold sharpMarkedDenseFormula
  rw [SharpBoundedFormula.sat_and]
  change (V.sub D P ∧ (∀ p, V.mem p P →
    (SharpBoundedFormula.someMem 3 (sharpBAtPair 3 0 1)).sat V (push p e))) ↔ DenseOn V P L D
  refine and_congr_right fun _ => forall_congr' fun p => imp_congr_right fun _ => ?_
  rw [SharpBoundedFormula.sat_someMem]
  exact exists_congr fun q => and_congr_right fun _ => sharp_bat_pair_sat (push q (push p e)) 3 0 1

theorem sharp_original_generic_meets_marked_dense (M : Presentation O) (g : Generic O S)
    {B D : V.obj} (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) (dc : sharpLiteralConstructible V B D)
    (d : sharpClassSat V.mem (sharpLiteralConstructible V B)
      (push M.carrier (push M.edges (V.env D))) sharpMarkedDenseFormula.compile) :
    ∃ p, V.mem p D ∧ S p :=
  (to_meets M g).meets D ((sharp_marked_dense_absolute pc lc dc).mp d)

end IU13B2.Dyadic.InternalTree.Loom
