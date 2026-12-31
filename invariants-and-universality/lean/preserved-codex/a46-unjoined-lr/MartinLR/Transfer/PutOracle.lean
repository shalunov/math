import MartinLR.Transfer.ArrayOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

open Visits Visits.Chunks
variable {a c d h' k' l' n' m' p' i' r' j' : Fn M} {P : N M → N M → Prop} {V' : N M → Real M}

theorem putPC (key : Computes o (IU823FO.bit K)) (d : Property o P)
    (n : Computes o n') (m : Computes o m') (r : Computes o r') (v : Computes o g) :
    Accessible o (fun z => put K (P z) (n' z) (m' z) (r' z) (sample (g z))) := by
  let b := wordPC m (tallyPC (T:=P) d n) r
  have y := placePC key (d.pre ident.left) (n.ap ident.left) ident.right.left
  let U := fun z => range (P (lo z)) (n' (lo z)) (m' (lo z)) (hi z)
  have p : Check o U := ((d.pre ident.left).get ident.right.left).both
    ((Check.lt ident.right.left (n.ap ident.left)).both (Check.lt ident.right.right (m.ap ident.left)))
  refine (p.choose (samplePC (b.ap ident.left) (y.pair ident.right.right))
    (samplePC (v.ap ident.left) ident.right)).cong fun z => ?_
  dsimp only
  rw [put,write_bit K (d.defn _)]
  rfl

theorem readPC (p : Computes o p') (d : Computes o a) (v : Computes o g) :
    Computes o (fun z => reading (p' z) (a z) (sample (g z))) := by
  apply (atomRankPC v p d).cong
  intro z
  apply congrArg (fun t => Cubical.rank t (a z))
  apply Real.by_bit
  intro j
  rw [source_bit,Binary.tail_bit,lane_bit]

namespace Threshold

variable {F : N M → Fn M}
theorem acceptsPC (h : Computes o h') (n : Computes o n') (f : Test.PC2 o F)
    (i : Computes o i') :
    Check o (fun z => accepts (h' z) (n' z) (F z) (i' z)) := by
  let m := Test.volumePC (powerPC n) h
  let v := f.call ident.left ident.right
  let w := tallyPC (T:=fun z => Block.portion (F z) (i' z))
    ((Check.lt (kon 0) v).both (Check.le v (i.ap ident.left))) m
  let u := tallyPC (T:=fun z t => F z t=0) (Check.eq v (kon 0)) m
  let a := Check.eq i (kon 0)
  let b := Check.lt m (mulPC (kon 2) u)
  let c := (Check.le m (mulPC (kon 4) w)).both (Check.le (mulPC (kon 2) w) m)
  apply (Check.le i (MartinLR.Weighted.sigmaPC (F:=F) m v)).both
  apply (Test.orPC (a.both b) (a.neg.both c)).congr
  intro z
  unfold Mesh.Trial.Valid
  by_cases e : i' z=0
  · simp only [e,true_and,not_true_eq_false,false_and,or_false,ite_true];rfl
  simp only [e,false_and,not_false_eq_true,true_and,false_or,ite_false];rfl

theorem choosePC (h : Computes o h') (n : Computes o n') (f : Test.PC2 o F) :
    Computes o (fun z => choose (h' z) (n' z) (F z)) := by
  let m := Test.volumePC (powerPC n) h
  exact leastPC (P:=fun z => accepts (h' z) (n' z) (F z))
    (acceptsPC (h.ap ident.left) (n.ap ident.left) f.next ident.right)
    (MartinLR.Weighted.sigmaPC (F:=F) m (f.call ident.left ident.right)).succ
    (fun _ _ e => ltS.mpr e.1)

end Threshold
end Register
end MartinLR.Transfer
