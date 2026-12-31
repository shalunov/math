import MartinLR.Transfer.ParentGate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 70000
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

open CDF.Kernel


theorem pickD (k c q l z s : N M) (i : Num A I) (r : Num A H) (v : RV A R') :
    Num A (fun y => pick J O k c q l z s (I y) (H y) (R' y)) := by
  let m : Num A (fun y => midAt s (I y)) := by
    simp only [midAt, Spacing.endAt,←Counting.mul_eq,Limit.mul_bridge]
    exact ((Num.const (hi s)).add (timesD i (Num.const (plus (radius s) (radius s))))).cut
      (Num.const (radius s))
  unfold pick Spacing.parent
  exact Num.cond (presentD J O k c q l z v m r)
    (cylD (nameD J O k c q l z v m r) ((FnV.fixed (length_in J O k c q (chunk c q l) (fan c q) z)).call m)).s
    (Num.const (0:N M))


set_option maxHeartbeats 300000

theorem endNumber (s : N M) (i : Num A I) : Num A (fun y => Spacing.endAt s (I y)) := by
  simp only [Spacing.endAt,←Counting.mul_eq,Limit.mul_bridge]
  exact (Num.const _).add (timesD i (Num.const _))

theorem midNumber (s : N M) (i : Num A I) : Num A (fun y => midAt s (I y)) :=
  (endNumber s i).cut (Num.const _)

theorem pendingVar (k c q l z s : N M) (i : Num A I) (u : Num A U')
    (v : RV A R') (w : Num A H) :
    IU823FO.D A (fun r => available J O k c q l z s (I r) (U' r) (R' r) (H r)) := by
  let m : FnV A (fun _ => L J O k c q l z) :=
    FnV.fixed (length_in J O k c q (chunk c q l) (fan c q) z)
  exact (w.lt (Num.const _)).and ((presentD J O k c q l z v (endNumber s i.s) w).and
    ((cylD (nameD J O k c q l z v (endNumber s i.s) w) (m.call (midNumber s i))).s.eq u))

theorem nextVar (k c q l z s : N M) (i : Num A I) (u : Num A U') (v : RV A R') :
    Num A (fun r => nextAt J O k c q l z s (I r) (U' r) (R' r)) := by
  let j := Num.norm (V.last A)
  let p := pendingVar J O k c q l z s i.up u.up v.up j
  let m := minD (P:=fun r => available J O k c q l z s (I r) (U' r) (R' r)) p
  let d : FnV A (fun _ => L J O k c q l z) :=
    FnV.fixed (length_in J O k c q (chunk c q l) (fan c q) z)
  let t := d.call (midNumber s i.s)
  let a := endNumber s i.s
  let w := (cylD (nameD J O k c q l z v a m) t).s
  let b := (cylD (nameD J O k c q l z v.up a.up j) t.up).s
  apply Num.cond _ w (Num.const _)
  exact (IU823FO.D.exN p).and (IU823FO.D.allN (p.imp (b.eq w.up)))

def track (k c q l z s r : N M) (T : Real M) :=
  iter (pick J O k c q l z s 0 r T) (fun i u => nextAt J O k c q l z s i u T)

theorem trackD (k c q l z s : N M) (r : Num A H) (v : RV A R') (i : Num A I) :
    Num A (fun y => track J O k c q l z s (H y) (R' y) (I y)) :=
  Num.iter (s:=fun y i u => nextAt J O k c q l z s i u (R' y))
    (pickD J O k c q l z s (Num.const _) r v) i
    (nextVar J O k c q l z s (Num.norm (V.last _)).up (Num.norm (V.last _)) v.up.up)

theorem trackIn (k c q l z s r : N M) (T : Real M) : Inside (track J O k c q l z s r T) :=
  graph_exists (trackD J O k c q l z s (Num.const _) (RV.const _) (Num.norm (V.root M)))

theorem track_start (k c q l z s r : N M) (T : Real M) :
    track J O k c q l z s r T 0=pick J O k c q l z s 0 r T :=
  iter_zero _ (show Step (fun i u => nextAt J O k c q l z s i u T) from
    fun i u => nextVar J O k c q l z s i u (RV.const _))

theorem track_next (k c q l z s r : N M) (T : Real M) (i : N M) :
    track J O k c q l z s r T (S i)=nextAt J O k c q l z s i (track J O k c q l z s r T i) T :=
  iter_succ _ (show Step (fun i u => nextAt J O k c q l z s i u T) from
    fun i u => nextVar J O k c q l z s i u (RV.const _)) i


theorem right_track (h : Signs.Interval (L J O k c q l z) (names J O k c q l z T)
    (Chunks.valid J O k c q l z T) n (Chunks.rows c q) (Chunks.offset c q) s D) :
    ∃ r, r<Chunks.rows c q ∧ ∀ i, i≤n →
      track J O k c q l z s r T i=Spacing.parent (L J O k c q l z) D (midAt s i) := by
  obtain ⟨r,b,d,a⟩ := smaller h.order h.pruned h.last (h.spaced.mid_le (zle _))
  refine ⟨r,b,Signs.follows h (trackIn J O k c q l z s r T) ?_ (fun i _ => track_next J O _ _ _ _ _ _ _ _ i)⟩
  rw [track_start,pick,ite_eq_left d]
  exact congrArg S (cyl_eq a).symm

theorem track_present (h : Signs.Interval (L J O k c q l z) (names J O k c q l z T)
    (Chunks.valid J O k c q l z T) n (Chunks.rows c q) (Chunks.offset c q) s D)
    (g : i≤n) :
    ∃ r, r<Chunks.rows c q ∧ pick J O k c q l z s i r T=
      Spacing.parent (L J O k c q l z) D (midAt s i) := by
  obtain ⟨r,b,d,a⟩ := smaller h.order h.pruned h.last (h.spaced.mid_le g)
  refine ⟨r,b,?_⟩
  rw [pick,ite_eq_left d]
  exact congrArg S (cyl_eq a).symm

include eq in
theorem track_same (b : Spaced s n (Chunks.offset c q)) (g : j<n)
    (e : Sees J k c q (startTrial c q l z s j) T T') (r : N M) :
    let O := J.observer B v v' y'
    ∀ i, i≤j → track J O k c q l z s r T i=track J O k c q l z s r T' i := by
  intro O
  apply IU823FO.D.ind (r:=fun i => i≤j → track J O k c q l z s r T i=track J O k c q l z s r T' i)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((FnV.fixed (trackIn J O _ _ _ _ _ _ _ T)).call i).eq
      ((FnV.fixed (trackIn J O _ _ _ _ _ _ _ T')).call i))
  · intro h
    have m : Spacing.endAt s 0≤Spacing.endAt s j := by
      simp only [Spacing.endAt,←Counting.mul_eq,Limit.mul_bridge]
      exact monoR _ (mul_rle (zle j) _)
    have f : finishAt c q l z (midAt s 0)≤startTrial c q l z s j :=
      ll (mid_prior b (llt h g))
        (mul_rle (monoR _ (slot_mono _ (Sle.mpr (ltS.mpr m)))) _)
    have p := Sees.down J f e
    rw [track_start,track_start]
    unfold pick
    simp only [O,names_same J v v' y' eq p (refl _),valid_same J v v' y' eq p (refl _)]
  intro i ih y
  rw [track_next,track_next,ih (le_of_lt (Sle.mp y))]
  exact next_same J v v' y' eq (Sees.down J (ordered_slots b (Sle.mp y) g) e) _

end Book
end Visits
end MartinLR.Transfer
