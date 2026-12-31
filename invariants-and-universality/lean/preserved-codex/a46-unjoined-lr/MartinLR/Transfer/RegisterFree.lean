import MartinLR.Transfer.RowRegister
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

theorem pack_eq (b : ∀ i, i<h → Agree (lane i X) (lane i Y) m) :
    Mesh.pack m X h=Mesh.pack m Y h := by
  obtain ⟨p,u⟩ := path (Mesh.size m Y h)
  exact (Mesh.match_path u (fun i a =>
    (rank_agree (b i a)).trans (Mesh.row_match u (R:=Y) rfl a).symm) (refl _)).trans u.last

theorem view_local (v : Full K) (d : LocalPred M U) (u : cp n m ≤ k)
    (e : Agree X Y k) : encode K U n m X=encode K U n m Y := by
  apply pack_eq
  intro i b j g
  rw [lane_bit,lane_bit,extract_bit K d,extract_bit K d,lo_cp,hi_cp]
  exact e _ (tll (cp_lt (tll (strictR _ g) (monoL _ (le_of_lt (locate v d b).2.1)))) u)

theorem written (v : Full K) (d : LocalPred M U)
    (b : r<Mesh.count m (tally U n)) (T : Real M) :
    encode K U n m (put K U n m r T)=r := by
  apply Eq.trans _ (array_eq b)
  apply pack_eq
  intro i a j l
  obtain ⟨p,q,e⟩ := locate v d a
  have g : range U n m (cp (row K U n i) j) := by
    rw [range,lo_cp,hi_cp]; exact ⟨p,q,l⟩
  rw [lane_bit,lane_bit,extract_bit K d,lo_cp,hi_cp,put,write_bit K d,ite_eq_left g,lo_cp,hi_cp,e]

theorem restored (v : Full K) (d : LocalPred M U) (e : range U n m i) (T R : Real M) :
    IU823FO.bit (put K U n m (encode K U n m T) R) i=IU823FO.bit T i := by
  rw [put,write_bit K d,ite_eq_left e,encode,
    array_bit (bounded v d e.1 e.2.1) e.2.2,extract_bit K d,lo_cp,hi_cp,recover v d e.1 e.2.1,full_pair]

theorem swap (v : Full K) (d : LocalPred M U) (n m : N M) (T Y : Real M) :
    put K U n m (encode K U n m Y) T = fill (range U n m) Y T := by
  apply Real.by_bit
  intro i
  rw [fill_bit (rangeD d n m)]
  split
  next e => exact restored v d e Y T
  next e => rw [put,write_bit K d,ite_eq_right e]

def read (K : Real M) (U : N M → Prop) (n m : N M) (c : Coins k) (i : N M) :=
  encode K U n m (Energy.point c i)
def write (K : Real M) (U : N M → Prop) (n m : N M) (c : Coins k) (r i : N M) :=
  Grid.digit c (put K U n m r (Energy.point c i))

theorem free (v : Full K) (d : LocalPred M U) {c : Coins k} (u : cp n m ≤ c.width)
    {P : N M → Prop}
    (p : ∀ r y, r<Mesh.count m (tally U n) → y<k → P y → P (write K U n m c r y)) :
    Mesh.Trial.Free P k (Mesh.count m (tally U n)) (read K U n m c) (write K U n m c) := by
  refine ⟨graph_exists (encodeD K d _ _ (pointD c (Num.norm (V.root M)))),
    fun r y => Grid.digitD c (putD K d n m r (pointD c y)),
    fun _ _ _ => Mesh.size _ _ _,fun r y a b t => ⟨p r y a b t,(Grid.digit_get _ _).1⟩,?_,?_⟩
  · exact fun r y a _ _ => (view_local v d u (point_eq c _)).trans (written v d a _)
  intro r y _ b _
  apply (Grid.draw_design b _).mpr
  intro i e
  by_cases l : range U n m i
  · exact (restored v d l (Energy.point c y) _).symm
  unfold put
  rw [write_bit K d,ite_eq_right l]
  have f := (point_eq c (put K U n m r (Energy.point c y)) i e).symm
  rw [put,write_bit K d,ite_eq_right l] at f
  exact f

end Register
end MartinLR.Transfer

