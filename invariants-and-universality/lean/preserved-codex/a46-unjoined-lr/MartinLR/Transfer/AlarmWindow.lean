import MartinLR.Transfer.ConflictTest
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

namespace Allocation
open Chunks
variable {p s b₀ : N M} {I U' V' : Γ → N M} {R' : Γ → Real M}

theorem observation (y : C.o=IU823FO.bit Y) (i : N M) :
    span J O.width (lo (point J i)) ≤ beginAt J O i :=
  ll (MartinLR.Weighted.summand (a:=stratum J O) (stratumPC J O y).1 (IU823FO.next i)) (leP _ _)

theorem read_roll (u : Agree (lane 0 T) (lane 0 T') (beginAt J O i + charge J i)) :
    roll J O T i=roll J O T' i := by
  rw [Binary.read_row,Binary.read_row]
  exact Binary.local_draw u

theorem bad_iff (k c : N M) (u : Agree T T' (span J O.width k))
    (m : roll J O T i=roll J O T' i) (p : phase J O T i j=phase J O T' i j) :
    Bad J O k c i j T ↔ Bad J O k c i j T' := by
  simp only [Bad,At,Ambiguous,m,p,names_eq J O u]

theorem badL (v : span J O.width k ≤ beginAt J O i) (a : j<blocks J i) (c : N M) :
    Local (extent J O i) (Bad J O k c i j) := by
  intro T U e
  have b : Agree (lane 0 T) (lane 0 U) (beginAt J O i+reserve J i) :=
    lane_agree 0 (refl _) e
  have d := read_roll J O (i:=i) (b.mono (monoR _ (leP _ _)))
  have l : Agree T U (span J O.width k) :=
    e.mono (ll v (ll (leP _ _) (cpR _ _)))
  exact (bad_iff J O k c l d (j:=j)
    (pair_local (b.mono (ll (monoR _ (leP _ _)) (finished J O a))))).mp

include y in
theorem alarmL (i : N M) : Local (extent J O i) (Alarm J O i) := by
  rintro T U h ⟨j,a,v⟩
  exact ⟨j,a,badL J O (observation J O y i) a _ _ _ h v⟩

def fixed (n i : N M) := lo i≠0 ∨ hi i<n

theorem fixedD (n : N M) : LocalPred M (fixed n) :=
  fun i => (i.lo.eq (Num.const _)).neg.or (i.hi.lt (Num.const _))

theorem frozenObs (b : n≤p) (T U : Real M) :
    Agree (fill (fixed p) T U) T n := by
  intro i l
  have h : fixed p i := .inr (llt (ll (cpR _ _) (.inl (full_pair i))) (tll l b))
  rw [fill_bit (fixedD p),ite_eq_left h]

theorem frozenLane (b : n≤p) (T U : Real M) :
    Agree (lane 0 (fill (fixed p) T U)) (lane 0 T) n := by
  intro i l
  rw [lane_bit,lane_bit,fill_bit (fixedD p),ite_eq_left]
  exact .inr (by rw [hi_cp];exact tll l b)

theorem freshPhase (p s : N M) (T U : Real M) :
    pair p s (lane 0 (fill (fixed p) T U))=pair p s (lane 0 U) := by
  have e (n : N M) (l : p≤n) :
      Binary.tail (lane 0 (fill (fixed p) T U)) n=Binary.tail (lane 0 U) n := by
    apply Real.by_bit
    intro j
    rw [Binary.tail_bit,Binary.tail_bit,lane_bit,lane_bit,fill_bit (fixedD p),ite_eq_right]
    simp only [fixed,lo_cp,hi_cp,ne_eq,not_true_eq_false,false_or]
    exact nlt (ll l (leP _ _))
  rw [pair,pair,e p (refl _),e (p+scaleBits s) (leP _ _)]

end Allocation
end Visits
end MartinLR.Transfer
