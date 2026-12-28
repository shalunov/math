import ClosedFirst1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H τ r : ZFSet.{u}} {P : Plain M a b c}
    (v : Levels M l a b c t) (C : Comparison P O H) (s : LowerSigns P.locked c b O H)

include B v C s in
theorem continuation_first (A : Continuation C τ r) {G : Set A.full.Conditions}
    (g : Generic A.full G) : NoCollapse A.full G a := by
  have d := stage_closed B v C s
  have i := (v.steps B).1
  have z := (v.steps B).2.2.square B
  have j := A.above.generic B.space g
  exact lift_preserved B A.above g (A.pair.rows B A.above d j) i z ⟨B.nat,z.omega_le B⟩
    (continuation_size B v C A) (d.first B j i z (stage_size B v C))

include B v C s in
theorem continuation_second (A : Continuation C τ r) {G : Set A.full.Conditions}
    (g : Generic A.full G) (n : NoCollapse C.graph (restrictFilter C.graph G) b) :
    NoCollapse A.full G b := by
  have d := stage_closed B v C s
  have i := (v.steps B).2.1
  have z := (v.steps B).2.2
  exact lift_preserved B A.above g (A.pair.rows B A.above d (A.above.generic B.space g))
    i (z.square B) ((i.smaller B).up B z) (continuation_size B v C A) n

include B v C s in
theorem comparison_second {G : Set C.full.Conditions}
    (g : Generic C.full G) (n : NoCollapse C.graph (restrictFilter C.graph G) b) :
    NoCollapse C.full G b := by
  have d := stage_closed B v C s
  have i := (v.steps B).2.1
  have z := (v.steps B).2.2
  exact lift_preserved B C.ending.above g
    (C.ending.rows B P.reals d (C.ending.above.generic B.space g))
    i (z.square B) ((i.smaller B).up B z) (comparison_size B v C) n

include B v C s in
theorem cohen_arithmetic {G : Set C.full.Conditions}
    (g : Generic C.full G) (n : NoCollapse C.graph (restrictFilter C.graph G) b)
    (k : Chain C.graph b) :
    let N := extension C.full G
    DisplayLow N a b c ∧ ¬ ∃ Y F, Pow N omega Y ∧ UniversalSquare N Y F ∧ BorelSquare N Y F := by
  have y := (v.steps B).2.1
  have r : AtMost M b P.add.carrier := ⟨P.add.carrier_mem,y.cohen_size B P.reals⟩
  have t := C.ending.above.small_tail B k (y.square B) r (by rw [C.ending.carrier])
  have nb := comparison_second B v C s g n
  have nc := t.preserve B v.second.1 (v.steps B).2.2 (B.idBound v.second.1) g
  obtain ⟨na,p⟩ := comparison_first B v C s g
  exact ⟨⟨(successor_iff B.axioms g v.first.2.1).mpr na,
    (successor_iff B.axioms g v.second.2.1).mpr nb,
    (successor_iff B.axioms g v.third.2.1).mpr nc,p,comparison_power B v C s t g⟩,
    cohen_borel B v C g (stage_closed B v C s) nb⟩

end IU1634.Internal
