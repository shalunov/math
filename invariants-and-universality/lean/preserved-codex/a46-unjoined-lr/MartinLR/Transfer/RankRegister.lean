import MartinLR.Transfer.Track
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 370000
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

open Visits.Binary
variable {p d a t : N M}

def splitOk (m w u : N M) := hi u<m ∧ w=lo u*m+hi u
def halves (m w : N M) := minim (splitOk m w)

theorem splitD (m : N M) (w : Num A I) (u : Num A J) :
    D A (fun z => splitOk m (I z) (J z)) :=
  (u.hi.lt (Num.const m)).and (w.eq ((timesD u.lo (Num.const m)).add u.hi))

theorem halvesD (m : N M) (w : Num A I) : Num A (fun z => halves m (I z)) :=
  minD (P:=fun z => splitOk m (I z)) (splitD m w.up (Num.norm (V.last A)))

theorem halves_eq (e : j<m) (i : N M) : halves m (i*m+j)=cp i j := by
  obtain ⟨b,t⟩ := (min_spec (P:=splitOk m (i*m+j))
    (fun u => splitD m (Num.const _) u) ⟨cp i j,by rw [splitOk,lo_cp,hi_cp]; exact ⟨e,rfl⟩⟩).1
  have q := (uniqueIndex e b t).symm
  rw [q] at t
  unfold halves
  exact (full_pair _).symm.trans (by rw [q,←cancel t])

def sectionOf (d r : N M) := sample (minim (fun i => Level d i ∧ Cubical.rank (sample i) d=r))
theorem sectionD (d : N M) (r : Num A I) :
    RV A (fun z => sectionOf d (I z)) := by
  let i := Num.norm (V.last A)
  exact sampleD (minD (P:=fun z i => Level d i ∧ Cubical.rank (sample i) d=I z)
    ((levelD (Num.const _) i).and ((rankD (sampleD i) (Num.const _)).eq r.up)))

theorem section_eq (e : r<pow d) : Cubical.rank (sectionOf d r) d=r := by
  obtain ⟨X,rfl⟩ := all_ticks e
  apply (min_spec (P:=fun i => Level d i ∧ Cubical.rank (sample i) d=Cubical.rank X d)
    (fun i => (levelD (Num.const _) i).and ((rankD (sampleD i) (Num.const _)).eq (Num.const _)))
    ⟨Cyl X d,⟨X,rfl⟩,(rank_agree (agreeCyl (sample_mem _))).symm⟩).1.2

def selects (p d i : N M) := lo i=0 ∧ p≤hi i ∧ hi i<p+d
def reading (p d : N M) (T : Real M) := Cubical.rank (tail (lane 0 T) p) d
def insertAt (p d r : N M) (T : Real M) :=
  tape (fun i => if selects p d i then IU823FO.bit (sectionOf d r) (IU823FO.cut (hi i) p)
    else IU823FO.bit T i)

theorem selectsD (p d : N M) : LocalPred M (selects p d) :=
  fun i => (i.lo.eq (Num.const _)).and (((Num.const _).le i.hi).and (i.hi.lt (Num.const _)))

theorem readingD (p d : N M) (x : RV A X') : Num A (fun z => reading p d (X' z)) :=
  rankD (tailD (laneD (Num.const 0) x) (Num.const p)) (Num.const d)

theorem insertD (p d : N M) (r : Num A I) (x : RV A X') :
    RV A (fun z => insertAt p d (I z) (X' z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (Num.cond (selectsD p d i)
    (IU821FO.bitD (sectionD d r.up) (i.hi.cut (Num.const _))) (IU821FO.bitD x.up i))

theorem insert_bit (p d r : N M) (T : Real M) (i : N M) :
    IU823FO.bit (insertAt p d r T) i =
      if selects p d i then IU823FO.bit (sectionOf d r) (IU823FO.cut (hi i) p) else IU823FO.bit T i := by
  let j := Num.norm (V.root M)
  have h : Inside (fun i => if selects p d i then IU823FO.bit (sectionOf d r) (IU823FO.cut (hi i) p)
      else IU823FO.bit T i) :=
    graph_exists (Num.cond (selectsD p d j)
      (IU821FO.bitD (RV.const _) (j.hi.cut (Num.const _))) (IU821FO.bitD (RV.const _) j))
  rw [insertAt,h.bit_tape]
  split <;> exact bit_bool _ _


theorem reading_local (v : cp 0 (p+d) ≤ k) (e : Agree T T' k) :
    reading p d T=reading p d T' := by
  apply rank_agree
  intro i b
  rw [tail_bit,tail_bit]
  exact lane_agree 0 v e _ (strictR p b)

theorem read_insert (p : N M) (e : r<pow d) (T : Real M) :
    reading p d (insertAt p d r T)=r := by
  apply Eq.trans _ (section_eq e)
  apply rank_agree
  intro i b
  have h : selects p d (cp 0 (plus p i)) := by
    rw [selects,lo_cp,hi_cp]; exact ⟨rfl,leP _ _,strictR _ b⟩
  rw [tail_bit,←plus_eq,lane_bit,insert_bit,ite_eq_left h,hi_cp,cut_plus]

theorem read_restore (e : selects p d i) (T R : Real M) :
    IU823FO.bit (insertAt p d (reading p d T) R) i=IU823FO.bit T i := by
  have g : IU823FO.cut (hi i) p < d := by
    apply (total _ _).resolve_left
    intro h
    have y := monoR p h
    rw [cut_eq e.2.1] at y
    exact nlt y e.2.2
  have m := rank_eq_agree (section_eq (r:=reading p d T) (d:=d) (rank_bound _ _)) _ g
  rw [insert_bit,ite_eq_left e,m,tail_bit,←plus_eq,lane_bit,cut_eq e.2.1,←e.1,full_pair]

end Register
end MartinLR.Transfer
