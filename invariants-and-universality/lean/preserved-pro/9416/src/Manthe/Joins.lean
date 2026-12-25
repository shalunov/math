import Native

open Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.SmoothFiber9416 (nativeRecursiveIn_pointwise_eq)

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def physicalInterleaveTape (b x : Cantor) (n : ℕ) : Bool :=
  if n%2=0 then b (n/2) else x (n/2)

theorem physicalInterleaveTape_left_reduces (b x : Cantor) :
    physicalTapeReducesTo b (physicalInterleaveTape b x) := by
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle (physicalInterleaveTape b x)}
  have ht : ActualTotalRecursiveIn O (fun n=>(physicalInterleaveTape b x n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp ht (ActualTotalRecursiveIn.mulConst 2))
  intro n
  have hm : (2*n)%2=0 := by omega
  have hd : (2*n)/2=n := by omega
  simp [physicalTapeOracle,physicalInterleaveTape,hm,hd]

theorem physicalInterleaveTape_right_reduces (b x : Cantor) :
    physicalTapeReducesTo x (physicalInterleaveTape b x) := by
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle (physicalInterleaveTape b x)}
  have ht : ActualTotalRecursiveIn O (fun n=>(physicalInterleaveTape b x n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  have hs : ActualTotalRecursiveIn O (fun n=>2*n+1) :=
    ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.mulConst 2) (ActualTotalRecursiveIn.const 1)
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp ht hs)
  intro n
  have hd : (2*n+1)/2=n := by omega
  simp [physicalTapeOracle,physicalInterleaveTape,hd]

theorem physicalInterleaveTape_least {b x y : Cantor}
    (hb : physicalTapeReducesTo b y) (hx : physicalTapeReducesTo x y) :
    physicalTapeReducesTo (physicalInterleaveTape b x) y := by
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle y}
  have hb' : ActualTotalRecursiveIn O (fun n=>(b n).toNat) := hb
  have hx' : ActualTotalRecursiveIn O (fun n=>(x n).toNat) := hx
  have hD : ActualTotalRecursiveIn O (fun n=>n/2) := ActualTotalRecursiveIn.divideConst (by decide)
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero
    (ActualTotalRecursiveIn.modConst (show 0<2 by decide))
    (ActualTotalRecursiveIn.comp hb' hD) (ActualTotalRecursiveIn.comp hx' hD))
  intro n
  by_cases h : n%2=0 <;> simp [physicalTapeOracle,physicalInterleaveTape,h]

theorem physicalInterleaveTape_fixedBase_mono {b x y : Cantor} (h : physicalTapeReducesTo x y) :
    physicalTapeReducesTo (physicalInterleaveTape b x) (physicalInterleaveTape b y) :=
  physicalInterleaveTape_least (physicalInterleaveTape_left_reduces b y)
    (physicalTapeReducesTo_trans h (physicalInterleaveTape_right_reduces b y))

end InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416

/-- The physical bit at address ⟨i,n⟩ is the nth bit of tape i. -/
def countableTapeJoin (d : ℕ → Cantor) (k : ℕ) : Bool :=
  d k.unpair.1 k.unpair.2

theorem nativeTapeLe_countableTapeJoin (d : ℕ → Cantor) (i : ℕ) :
    nativeTapeLe (d i) (countableTapeJoin d) := by
  let O := boolTapeOracle (countableTapeJoin d)
  have h : ActualTotalRecursiveIn O (fun k => (countableTapeJoin d k).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  have ha : ActualTotalRecursiveIn O (fun n => Nat.pair i n) :=
    ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const i) ActualTotalRecursiveIn.id
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp h ha)
  intro n
  simp only [Function.comp_apply, countableTapeJoin, Nat.unpair_pair]

end InvariantsUniversality.SmoothFiber9416
