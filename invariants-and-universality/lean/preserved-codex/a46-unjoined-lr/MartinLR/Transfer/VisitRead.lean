import MartinLR.Transfer.VisitID
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
namespace Visits
variable {K X w U Z D : Real M} {e i j z k t x v r : N M} {C : Course M} {a b : Fn M}

open RR.Internal.Cubical
variable {f g : Fn M} (J : Journal C (join w X) e)

theorem rootPC (a : Computes C.o f) : Computes C.o (fun z => atRoot J (f z)) :=
  let p := C.active.power.ap a
  let q := J.statesPC.ap a
  (kon 1).pair ((Walk.rootPC p q).pair ((preparePC p q).pair (kon 0)))

def entry (k j : N M) := C.O.run (atRoot J k) j

theorem entryPC (a : Computes C.o f) (b : Computes C.o g) :
    Computes C.o (fun i => entry J (f i) (g i)) :=
  Ops.runPC (active C) (rootPC J a) b

def location (i y : N M) := Visit J (S i) (lo y) (hi y)
theorem locate : ∃ f, Computes C.o f ∧ ∀ i, location J i (f i) := by
  apply RR.Internal.choose_check
  · have v := entryPC J ident.right.left ident.right.right
    exact (Check.eq v.left (kon 1)).both (Check.eq (counterPC v) ident.left.succ)
  intro i
  obtain ⟨k,j,h⟩ := visit_exists J (ltS.mpr (zle i))
  exact ⟨cp k j,by unfold location; rw [lo_cp,hi_cp]; exact h⟩

def point (i : N M) := (locate J).choose (pred i)
def config (i : N M) := entry J (lo (point J i)) (hi (point J i))
theorem pointPC : Computes C.o (point J) := (locate J).choose_spec.1.ap ident.prev
theorem configPC : Computes C.o (config J) :=
  entryPC J (pointPC J).left (pointPC J).right

theorem selected (p : 0<i) : Visit J i (lo (point J i)) (hi (point J i)) := by
  have h := (locate J).choose_spec.2 (pred i)
  unfold location at h
  rwa [show S (pred i)=i by rcases casesN i with rfl|⟨a,rfl⟩; exact (nlt (refl _) p).elim; rw [pred_s]] at h

theorem selected_at (p : Visit J i k j) : point J i=cp k j := by
  have a := ll (J.increments _) p.low
  obtain ⟨h,g⟩ := (selected J (tll (ltS.mpr (zle _)) a)).unique p
  rw [←h,←g]
  exact (full_pair _).symm

theorem config_at (p : Visit J i k j) : config J i=entry J k j := by
  rw [config,selected_at J p,lo_cp,hi_cp]

end Visits
end MartinLR.Transfer
