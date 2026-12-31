import MartinLR.Transfer.TrackOracle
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

theorem packPC (n : Computes o n') (h : Computes o h') (v : Accessible o V') :
    Computes o (fun z => Mesh.pack (n' z) (V' z) (h' z)) :=
  loop (s:=fun z => Mesh.appendRow (n' z) (V' z)) h (kon 0)
    ((mulPC ident.right.right ((powerPC n).ap ident.left)).add
      (PathClass.rank_access (PathClass.row_access (v.pre ident.left) ident.right.left) (n.ap ident.left)))

theorem wordPC (n : Computes o n') (h : Computes o h') (r : Computes o r') :
    Computes o (fun z => word (n' z) (h' z) (r' z)) := by
  apply leastPC (P:=fun z => Fits (n' z) (h' z) (r' z)) _ (lastWordPC (h.pair n)).succ
    (fun _ _ p => ltS.mpr (level_le _ _ p.1))
  exact (levelPC ((h.pair n).ap ident.left) ident.right).both
    (Check.eq (packPC (n.ap ident.left) (h.ap ident.left) (sampleAccess ident.right)) (r.ap ident.left))

def Property (o : Fn M) (P : N M → N M → Prop) := Check o (fun z => P (lo z) (hi z))

theorem Property.pre (d : Property o P) (n : Computes o n') :
    Property o (fun z => P (n' z)) :=
  ((show Check o _ from d).pre ((n.ap ident.left).pair ident.right)).congr fun _ => by rw [lo_cp,hi_cp]

theorem Property.get (d : Property o P) (n : Computes o n') :
    Check o (fun z => P z (n' z)) :=
  ((show Check o _ from d).pre (ident.pair n)).congr fun _ => by rw [lo_cp,hi_cp]

theorem Property.defn (d : Property o P) (z : N M) : LocalPred M (P z) :=
  fun j => ((show Check o _ from d).localPred ((Num.const z).cp j)).congr fun _ => by rw [lo_cp,hi_cp]

theorem ltPC (key : Computes o (IU823FO.bit K)) (i : Computes o i') (j : Computes o j') :
    Check o (fun z => Hyp.Lt K (i' z) (j' z)) :=
  Check.eq (key.ap (i.succ.pair j)) (kon 1)

theorem placePC (key : Computes o (IU823FO.bit K)) (d : Property o P)
    (n : Computes o n') (r : Computes o r') :
    Computes o (fun z => place K (P z) (n' z) (r' z)) :=
  tallyPC (T:=fun z i => P z i ∧ Hyp.Lt K i (r' z))
    (Check.both d (ltPC key ident.right (r.ap ident.left))) n

theorem rowPC (key : Computes o (IU823FO.bit K)) (d : Property o P)
    (n : Computes o n') (r : Computes o r') :
    Computes o (fun z => row K (P z) (n' z) (r' z)) :=
  leastPC (P:=fun z i => P z i ∧ i<n' z ∧ place K (P z) (n' z) i=r' z)
    (Check.both d ((Check.lt ident.right (n.ap ident.left)).both
      (Check.eq (placePC key (d.pre ident.left) (n.ap ident.left) ident.right) (r.ap ident.left))))
    n (fun _ _ e => e.2.1)

theorem extractPC (key : Computes o (IU823FO.bit K)) (d : Property o P)
    (n : Computes o n') (v : Computes o g) :
    Accessible o (fun z => extract K (P z) (n' z) (sample (g z))) := by
  apply (samplePC (v.ap ident.left)
    ((rowPC key (d.pre ident.left) (n.ap ident.left) ident.right.left).pair ident.right.right)).cong
  exact fun z => (extract_bit K (d.defn _) _ _ _).symm

theorem encodePC (key : Computes o (IU823FO.bit K)) (d : Property o P)
    (n : Computes o n') (m : Computes o m') (v : Computes o g) :
    Computes o (fun z => encode K (P z) (n' z) (m' z) (sample (g z))) :=
  packPC m (tallyPC (T:=P) d n) (extractPC key d n v)

end Register
end MartinLR.Transfer
