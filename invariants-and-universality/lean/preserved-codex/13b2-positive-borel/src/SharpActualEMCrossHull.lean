import SharpActualEMCrossExtend
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U W C E S D F T R B n m a b x y c d p N P L : V.obj}

/-- Closed under simultaneous unique definitions in the two carriers.
The four parameters are common, including repetitions. -/
structure SharpEMCrossHull (V : ZFCModel.{0}) (U W N : V.obj) : Prop where
  left : V.sub N U
  right : V.sub N W
  closed : ∀ x a b c d, V.mem x U → V.mem x W →
    V.mem a N → V.mem b N → V.mem c N → V.mem d N →
    ∀ φ, sharpEMCrossUnique V U x (push a (push b (push c (V.env d)))) φ →
      sharpEMCrossUnique V W x (push a (push b (push c (V.env d)))) φ → V.mem x N

def sharpEMCrossStable (V : ZFCModel.{0}) (P C U W S T R N : V.obj) :=
  ∀ x, V.mem x N ↔ V.mem x U ∧ V.mem x W ∧
    ∀ L M, V.sub L P → V.sub R L → sharpEMCross V C U W S T L → V.sub M P →
      (∀ i j, V.mem i U → V.mem j W →
        (V.atPair M i j ↔ V.atPair L i j ∨ i = x ∧ j = x)) → sharpEMCross V C U W S T M

theorem sharpEMCrossStable.includes (st : sharpEMCrossStable V P C U W S T R N)
    (xu : V.mem x U) (xw : V.mem x W) (xr : V.atPair R x x) : V.mem x N := by
  refine (st _).mpr ⟨xu,xw,?_⟩
  intro L M _ rl valid _ eq a b am bm row
  refine valid _ _ am bm ?_
  intro h hw
  rcases (eq _ _ (am.2 _ hw).1 (bm.2 _ hw).1).mp (row h hw) with old|⟨e,g⟩
  · exact old
  rw [e,g]
  exact rl _ xr

end IU13B2.Dyadic.InternalTree.Loom
