import MartinLR.Transfer.SliceOracle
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

theorem cellPC (c : Computes o a) (f : PC2 o F) (u : Computes o x) (v : Computes o y) :
    Check o (fun z => Cell (a z) (F z) (x z) (y z)) :=
  (Check.le (MartinLR.Weighted.sigmaPC (F:=F) v f) (mulPC (u.add (kon 1)) c)).both
    (Check.le (mulPC u c) (MartinLR.Weighted.sigmaPC (F:=F) v.succ f))

theorem flatRowPC (n' : Computes o n) (k' : Computes o k) (f : PC2 o F) :
    PC2 o (fun z => Grid.flat (pow (n z)) (pow (k z)) (fun j _ => pow (n z)*F z j)) :=
  flattenPC (V:=fun z j _ => pow (n (lo z))*F (lo z) j)
    ((powerPC n').ap ident.left) ((powerPC k').ap ident.left) ident.right
    (mulPC ((powerPC n').ap ident.left.left.left) (f.call ident.left.left.left ident.left.right))

theorem nodePC (h' : Computes o h) (n' : Computes o n) (f : PC2 o F)
    (v : Accessible o Y) (i' : Computes o i) :
    PC2 o (fun z => node (h z) (n z) (F z) (Y z) (i z)) :=
  let pfx := mulPC (Register.packPC n' i' v) (powerPC n')
  let m := volumePC (powerPC n') (h'.cut i'.succ)
  f.next.block (m.ap ident.left) ((pfx.ap ident.left).add ident.right)

theorem heldPC (h' : Computes o h) (n' : Computes o n) (f : PC2 o F)
    (u : Accessible o R) (v : Accessible o Y) (k' : Computes o k) (i' : Computes o i) :
    Check o (fun z => held (h z) (n z) (F z) (R z) (Y z) (k z) (i z)) :=
  let g := nodePC h' n' f v i'
  cellPC (MartinLR.Weighted.sigmaPC (F:=fun z => node (h z) (n z) (F z) (Y z) (i z))
    (powerPC n') g) (flatRowPC n' k' g)
    (PathClass.rank_access (PathClass.row_access u i') (n'.add k'))
    (PathClass.rank_access (PathClass.row_access v i') (n'.add k'))

theorem meshPC (h' : Computes o h) (n' : Computes o n) (f : PC2 o F)
    (u : Accessible o R) (v : Accessible o Y) (k' : Computes o k) :
    Check o (fun z => AtMesh (h z) (n z) (F z) (R z) (Y z) (k z)) :=
  checkEvery (T:=fun z => held (h z) (n z) (F z) (R z) (Y z) (k z))
    (heldPC (h'.ap ident.left) (n'.ap ident.left) f.next
      (u.pre ident.left) (v.pre ident.left) (k'.ap ident.left) ident.right) h'

theorem countPC (n' : Computes o n) (h' : Computes o h) :
    Computes o (fun z => count (n z) (h z)) :=
  volumePC (powerPC n') h'

theorem weightPC (e : Register.Property o E) (a' : Computes o a) (b' : Computes o b) :
    PC2 o (fun z => Charge.weight (E z) (a z) (b z)) :=
  Check.choose e (a'.ap ident.left) (b'.ap ident.left)

theorem upPC (e : Register.Property o E) (n' : Computes o n) (d' : Computes o d) :
    PC2 o (fun z => up (E z) (n z) (d z)) :=
  weightPC e ((mulPC n' d').add (tallyPC (T:=fun z => Charge.no (E z)) (Check.neg e) n'))
    ((mulPC n' d').cut (tallyPC (T:=E) e n'))

theorem downPC (e : Register.Property o E) (n' : Computes o n) (d' : Computes o d) :
    PC2 o (fun z => down (E z) (n z) (d z)) :=
  weightPC e ((mulPC n' d').cut (tallyPC (T:=fun z => Charge.no (E z)) (Check.neg e) n'))
    ((mulPC n' d').add (tallyPC (T:=E) e n'))

end CDF.Kernel.Mesh
end MartinLR.Transfer
