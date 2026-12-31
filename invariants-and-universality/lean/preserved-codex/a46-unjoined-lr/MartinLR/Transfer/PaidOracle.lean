import MartinLR.Transfer.FiniteWitness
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


open MartinLR.Grid RR.Internal.Cubical BitOrder
open Visits Visits.Test MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk RR.Internal
namespace CDF.Kernel.Mesh
variable {a b h n k d i r j l x y z w o θ m : Fn M} {F : N M → Fn M}
variable {Y R Z : N M → Real M} {E : N M → N M → Prop} {S' : N M → Prop}

theorem headPC (b' : Computes o b) (m' : Computes o m) (i' : Computes o i) :
    Computes o (fun z => head (b z) (m z) (i z)) :=
  flattenPC (V:=fun _ j _ => j) b' m' i' ident.left.right

theorem extendPC (b' : Computes o b) (m' : Computes o m) (h' : Computes o h)
    (a' : Computes o a) (i' : Computes o i) :
    Computes o (fun z => extend (b z) (m z) (h z) (a z) (i z)) :=
  let t := mulPC b' m'
  let u := b'.ap ident.left.left
  flattenPC (V:=fun z j k => look (a z) j*b z + head (b z) (m z) k)
    (volumePC t h') t i' ((mulPC ((a'.ap ident.left.left).look ident.left.right) u).add
      (headPC u (m'.ap ident.left.left) ident.right))

theorem nextPC (b' : Computes o b) (m' : Computes o m) (h' : Computes o h) (a' : Computes o a) :
    Computes o (fun z => next (b z) (m z) (h z) (a z)) :=
  Computes.tab (r:=fun z => extend (b z) (m z) (h z) (a z)) (volumePC (mulPC b' m') h'.succ)
    (extendPC (b'.ap ident.left) (m'.ap ident.left) (h'.ap ident.left) (a'.ap ident.left) ident.right)

theorem reducedPC (n' : Computes o n) (k' : Computes o k) (h' : Computes o h) (w' : Computes o w) :
    Computes o (fun z => reduced (n z) (k z) (h z) (w z)) :=
  (loop (s:=fun z => next (pow (n z)) (pow (k z))) h' (kon (IU823FO.tab 1 (fun _ => 0)))
    (nextPC ((powerPC n').ap ident.left) ((powerPC k').ap ident.left)
      ident.right.left ident.right.right)).look w'

theorem portionPC (f : PC2 o F) (p : Computes o θ) :
    Register.Property o (fun z => Block.portion (F z) (θ z)) :=
  let v := f.call ident.left ident.right
  (Check.lt (kon 0) v).both (Check.le v (p.ap ident.left))

theorem trialPC (h' : Computes o h) (n' : Computes o n) (d' : Computes o d)
    (f : PC2 o F) (p : Computes o θ) (s : Check o S') (k' : Computes o k) (w' : Computes o w) :
    Check o (fun t => Trial.PaidAt (h t) (n t) (d t) (F t) (θ t) (S' t) (k t) (w t)) := by
  let a := Check.eq p (kon 0)
  let b := Check.eq (f.call ident (reducedPC n' k' h' w')) (kon 0)
  let c := seenPC s h' n' d' (portionPC f p) k' w'
  apply (Test.orPC (a.both b) (a.neg.both c)).congr
  intro t
  unfold Trial.PaidAt
  by_cases u : θ t=0
  · simp only [u,true_and,not_true_eq_false,false_and,or_false,ite_true]
  simp only [u,false_and,not_false_eq_true,true_and,false_or,ite_false]

end CDF.Kernel.Mesh
end MartinLR.Transfer
