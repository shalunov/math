import MartinLR.Transfer.OrdinalRegister
import MartinLR.Transfer.TrialTail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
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

def Fits (n h i w : N M) := Level (cp h n) w ∧ Mesh.pack n (sample w) h=i
def word (n h i : N M) := minim (Fits n h i)
def array (n h i : N M) := sample (word n h i)

theorem fitsD (n h : N M) (i : Num A I) (j : Num A J) :
    IU823FO.D A (fun t => Fits n h (I t) (J t)) :=
  (levelD (Num.const _) j).and ((Mesh.packD (Num.const _) (sampleD j) (Num.const _)).eq i)

theorem arrayD (n h : N M) (i : Num A I) :
    RV A (fun t => array n h (I t)) :=
  sampleD (minD (P:=fun t => Fits n h (I t)) (fitsD n h i.up (Num.norm (V.last A))))

theorem array_eq (b : i<Mesh.count n h) : Mesh.pack n (array n h i) h=i := by
  obtain ⟨T,rfl⟩ := Mesh.represented b
  have p : Fits n h (Mesh.pack n T h) (Cyl T (cp h n)) :=
    ⟨⟨T,rfl⟩,(Mesh.local_pack (agreeCyl (sample_mem _))).symm⟩
  exact (min_spec (P:=Fits n h _) (fun j => fitsD n h (Num.const _) j) ⟨_,p⟩).1.2

theorem array_bit (b : i<h) (d : j<n) (T : Real M) :
    IU823FO.bit (array n h (Mesh.pack n T h)) (cp i j) = IU823FO.bit T (cp i j) := by
  obtain ⟨p,u⟩ := path (Mesh.size n T h)
  have a := (Mesh.row_match u (array_eq (Mesh.size n T h)) b).symm.trans
    (Mesh.row_match u (R:=T) rfl b)
  have q := rank_eq_agree a j d
  rwa [lane_bit,lane_bit] at q

def extract (K : Real M) (U : N M → Prop) (n : N M) (T : Real M) :=
  tape (fun i => IU823FO.bit T (cp (row K U n (lo i)) (hi i)))
def encode (K : Real M) (U : N M → Prop) (n m : N M) (T : Real M) :=
  Mesh.pack m (extract K U n T) (tally U n)
def range (U : N M → Prop) (n m i : N M) := U (lo i) ∧ lo i<n ∧ hi i<m
def writeAt (K : Real M) (U : N M → Prop) (n m : N M) (Y T : Real M) :=
  tape (fun i => if range U n m i then IU823FO.bit Y (cp (place K U n (lo i)) (hi i))
    else IU823FO.bit T i)
def put (K : Real M) (U : N M → Prop) (n m r : N M) (T : Real M) :=
  writeAt K U n m (array m (tally U n) r) T

theorem extractD (K : Real M) (d : LocalPred M U) (n : N M) (x : RV A X') :
    RV A (fun t => extract K U n (X' t)) :=
  let i := Num.norm (V.last A)
  FnV.tape (IU821FO.bitD x.up (((FnV.fixed (rowIn K d n)).call i.lo).cp i.hi))

theorem encodeD (K : Real M) (d : LocalPred M U) (n m : N M) (x : RV A X') :
    Num A (fun t => encode K U n m (X' t)) :=
  Mesh.packD (Num.const _) (extractD K d n x) (Num.const _)

theorem rangeD (d : LocalPred M U) (n m : N M) : LocalPred M (range U n m) :=
  fun i => (d i.lo).and ((i.lo.lt (Num.const _)).and (i.hi.lt (Num.const _)))

theorem writeD (K : Real M) (d : LocalPred M U) (n m : N M)
    (y : RV A Y') (x : RV A X') :
    RV A (fun t => writeAt K U n m (Y' t) (X' t)) :=
  let i := Num.norm (V.last A)
  FnV.tape (Num.cond (rangeD d n m i)
    (IU821FO.bitD y.up (((FnV.fixed (placeIn K d n)).call i.lo).cp i.hi))
    (IU821FO.bitD x.up i))

theorem putD (K : Real M) (d : LocalPred M U) (n m : N M)
    (i : Num A I) (x : RV A X') :
    RV A (fun t => put K U n m (I t) (X' t)) :=
  writeD K d n m (arrayD _ _ i) x

theorem extract_bit (K : Real M) (d : LocalPred M U) (n : N M) (T : Real M) (i : N M) :
    IU823FO.bit (extract K U n T) i=IU823FO.bit T (cp (row K U n (lo i)) (hi i)) := by
  let j := Num.norm (V.root M)
  have h : Inside (fun i => IU823FO.bit T (cp (row K U n (lo i)) (hi i))) :=
    graph_exists (IU821FO.bitD (RV.const _) (((FnV.fixed (rowIn K d n)).call j.lo).cp j.hi))
  rw [extract,h.bit_tape,bit_bool]

theorem write_bit (K : Real M) (d : LocalPred M U) (n m : N M) (Y T : Real M) (i : N M) :
    IU823FO.bit (writeAt K U n m Y T) i =
      if range U n m i then IU823FO.bit Y (cp (place K U n (lo i)) (hi i)) else IU823FO.bit T i := by
  let j := Num.norm (V.root M)
  have h : Inside (fun i => if range U n m i then IU823FO.bit Y (cp (place K U n (lo i)) (hi i))
      else IU823FO.bit T i) :=
    graph_exists (Num.cond (rangeD d n m j)
      (IU821FO.bitD (RV.const _) (((FnV.fixed (placeIn K d n)).call j.lo).cp j.hi))
      (IU821FO.bitD (RV.const _) j))
  rw [writeAt,h.bit_tape]
  split <;> exact bit_bool _ _

end Register
end MartinLR.Transfer

