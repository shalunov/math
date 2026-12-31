import MartinLR.Transfer.Sheet
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}

structure Recovered (δ : Fn M) (A : Move M) (R : Real M) (z u : N M) : Prop where
  area : region z=A.area
  prior : earlierRows z=A.past
  size : width z=A.span
  rate : factor z=Rates.invDelta (δ A.group)
  level : threshold z=A.threshold R
  table : rule z=A.rule R
  sign : A.sign=u

theorem recovered (v : AtCall J k c x t) (j l z s i r u : N M) (R : Real M) :
    Recovered (Allocation.scale J) (action J O k c x t l z s i r u) R
      (data J O k c x t j l z s i r R) u := by
  constructor <;> simp only [region,earlierRows,width,factor,threshold,rule,data,record,
    lo_cp,hi_cp,action,Allocation.scale,node_id J v]
  · exact decode_eq (sliceD J _ _ _ _ _ _ _ _) (fun _ h => used_bound J h.1)
  · exact decode_eq (pastD J _ _ _ _ _ _ _ _) (fun _ h => used_bound J h.1)
  exact rule_eq J O (branchIn J _ _ _ _) _ _ _ _ _ _ _ _ _

def live (w : N M) := lo w≠0
def touches (w r : N M) := live w ∧ region (hi w) r ∧ r<width (hi w)

include y' key
theorem running (f : Fn M) (T U : Real M) (m : N M) :
    live (value (report J O m) T U) ↔ (program J O f T m).active := by
  simp only [live,value_eq J O y' key,frame,lo_cp,active_iff,active]

theorem read_program (h : (program J O f T m).active) (U : Real M) :
    Recovered (Allocation.scale J) (program J O f T m) U
      (hi (value (report J O m) T U)) (f m) := by
  obtain ⟨q,j,l,z,i,a⟩ := (active J O _).mp h
  rw [value_eq J O y' key,read_frame J O a,hi_cp,action_eq J O a,issue,(from_args J a.1.1).1]
  exact recovered J O a.1.2.visit _ _ _ _ _ _ _ _

theorem touches_iff (f : Fn M) (T U : Real M) (m r : N M) :
    touches (value (report J O m) T U) r ↔ Changed (program J O f T) m r := by
  rw [touches,running J O y' key f,Changed]
  by_cases a : (program J O f T m).active
  · let h := read_program J O y' key a U
    rw [h.area,h.size]
    rfl
  exact iff_of_false (fun h => a h.1) (fun h => a h.1)

theorem info_at (h : ActionAt J O T m q j l z i) (U : Real M) :
    let c := nodeID J q
    let k := root J q
    let s := Allocation.phase J O T q j
    let a := L J O k c q l z
    info (hi (value (report J O m) T U)) =
      details q (Walk.exponent c) (Walk.height c) j i
        (pick J O k c q l z s i (sampleRank c q (rankStart J O q j) i T) U)
        (a (midAt s i)) (a (midAt s (S i))) := by
  simp only [value_eq J O y' key, read_frame J O h, info, data,record,hi_cp,(from_args J h.1.1).1]

end Slots
end Book
end Visits
end MartinLR.Transfer
