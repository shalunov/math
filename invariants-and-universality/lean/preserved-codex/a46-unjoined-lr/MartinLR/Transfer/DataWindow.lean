import MartinLR.Transfer.DataOracle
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

theorem data_local (e : Agree T U (span J O.width k)) (c x t j l z s i r : N M) :
    data J O k c x t j l z s i r T=data J O k c x t j l z s i r U := by
  let a := branch J k c x t
  let q := lo x
  let w := pick J O k c q l z s i r
  have p : w T=w U := by
    unfold w pick Chunks.valid Chunks.names
    rw [P_eq J O e]
  have f : function J O a k c q l z s i (w T) T=function J O a k c q l z s i (w U) U := by
    rw [p]
    funext j
    apply output_local J O (branchIn J k c x t)
    intro h b
    rw [Register.put,Register.put,Register.write_bit _ (sliceD J _ _ _ _ _ _ _ _),
      Register.write_bit _ (sliceD J _ _ _ _ _ _ _ _),e h b]
  dsimp only [data,choice]
  unfold w q a at f
  unfold w q at p
  rw [f,p]

def frame (m : N M) (T U : Real M) :=
  let d := code J O T m
  cp d (if d=0 then 0 else detail J O T d U)

theorem read_frame (h : ActionAt J O T m q j l z i) (U : Real M) :
    frame J O m T U =
      cp (tag q j l z i) (data J O (root J q) (nodeID J q) (args J q) (stack J q) j l z
        (Allocation.phase J O T q j) i
        (sampleRank (nodeID J q) q (rankStart J O q j) i T) U) := by
  dsimp only [frame]
  rw [ite_eq_right ((active_iff J O).mpr ⟨_,_,_,_,_,h⟩),read J O h]
  simp only [detail,draw,group,level,place,trial,tag,lo_cp,hi_cp,(from_args J h.1.1).1]

include y'

theorem frame_local (m : N M) (a : Agree T T' (useRow J O m))
    (b : Agree U R₁ (useRow J O m)) :
    frame J O m T U=frame J O m T' R₁ := by
  have e : same J O m T T' := lane_agree 0 (refl _) a
  by_cases h : happens J O T m
  · obtain ⟨q,j,l,z,i,w⟩ := h
    have p := after_observations J O y' w.1.2.visit
    rw [(from_args J w.1.1).1] at p
    have u := ll p (ll (leP _ _) (separated J O y' (IU823FO.trans (before_position J O w) (IU823FO.next m))))
    obtain ⟨g,d⟩ := same_draw J O y' e (refl m) w
    rw [read_frame J O w,read_frame J O (persists J O y' e (refl m) w),g,d,
      data_local J O (b.mono (ll u (cpR _ _)))]
  dsimp only [frame]
  rw [←stable J O y' e (refl m),absent J O h,ite_eq_left rfl,ite_eq_left rfl]

include key in
theorem framePC (m : Computes C.o a) (t : Computes C.o b) (u : Computes C.o f) :
    Computes C.o (fun r => frame J O (a r) (sample (b r)) (sample (f r))) :=
  let d := codePC J O y' t m
  d.pair ((Check.eq d (kon 0)).choose (kon 0) (detailPC J O y' key t d u))

end Slots
end Book
end Visits
end MartinLR.Transfer
