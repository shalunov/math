import MartinLR.Transfer.ScopedScore
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

def finishAt (c q l z s : N M) := S (position c q z s)*chunk c q l

theorem fits (e : i≤s) (a : r<chunk c q l) :
    indexAt c q l z i + r < finishAt c q l z s :=
  index_lt (ltS.mpr (monoR _ (slot_mono _ e))) a

include eq

theorem list_same (h : Sees J k c q (finishAt c q l z s) T T') (e : i≤s) :
    let O := J.observer B v v' y'
    P J O k c q l z T i=P J O k c q l z T' i := by
  intro O
  funext w
  let n := L J O k c q l z i
  have r (U) : Inside (fun b => avg J O k c q n (indexAt c q l z i+b) w U) :=
    graph_exists (avgD J O _ _ _ (Num.const _) ((Num.const _).add (Num.norm (V.root M)))
      (Num.const _) (RV.const _))
  have m : totalMass J O k c q (chunk c q l) (position c q z i) w T =
      totalMass J O k c q (chunk c q l) (position c q z i) w T' :=
    sigma_eq (r T) (r T') (fun j d => local_avg J v v' y' eq h (fits e d) n w)
  change (chunk _ _ _ * _ < _ * totalMass _ _ _ _ _ _ (position _ _ _ _) _ T) =
    (chunk _ _ _ * _ < _ * totalMass _ _ _ _ _ _ (position _ _ _ _) _ T')
  rw [m]

theorem names_same (h : Sees J k c q (finishAt c q l z s) T T') (e : i≤s) :
    let O := J.observer B v v' y'
    names J O k c q l z T i=names J O k c q l z T' i := by
  intro O
  funext j
  unfold Chunks.names Words.entry Words.AtRank
  rw [list_same J v v' y' eq h e]

theorem valid_same (h : Sees J k c q (finishAt c q l z s) T T') (e : i≤s) :
    let O := J.observer B v v' y'
    Chunks.valid J O k c q l z T i=Chunks.valid J O k c q l z T' i := by
  intro O
  funext j
  let W := L J O k c q l z
  change ((∃ u, Words.AtRank (P J O k c q l z T) i j u) ∧
      ∀ n, n≤i → P J O k c q l z T n (Cyl (names J O k c q l z T i j) (W n))) =
    ((∃ u, Words.AtRank (P J O k c q l z T') i j u) ∧
      ∀ n, n≤i → P J O k c q l z T' n (Cyl (names J O k c q l z T' i j) (W n)))
  unfold Words.AtRank
  rw [names_same J v v' y' eq h e,list_same J v v' y' eq h e]
  exact propext (and_congr Iff.rfl (forall_congr' (fun n => imp_congr_right
    (fun a => by rw [list_same J v v' y' eq h (ll a e)]))))

theorem next_same
    (h : Sees J k c q (finishAt c q l z (Spacing.endAt s (S i))) T T') (u : N M) :
    let O := J.observer B v v' y'
    nextAt J O k c q l z s i u T=nextAt J O k c q l z s i u T' := by
  intro O
  unfold nextAt Signs.nextWord Spacing.advance pending
  simp only [O,names_same J v v' y' eq h (refl _),valid_same J v v' y' eq h (refl _)]

theorem test_same (h : Sees J k c q (finishAt c q l z (Spacing.endAt s (S i))) T T')
    (lim : Cut.Limit C.K (cutOf c)) (p : Inside a) (u : N M) :
    let O := J.observer B v v' y'
    testAt J O a k c q l z s i u T ↔ testAt J O a k c q l z s i u T' := by
  intro O
  let D := sample (pred u)
  let b := S (Spacing.endAt s i)
  have e : b≤Spacing.endAt s (S i) := by
    rw [Spacing.displacement]
    exact Sle.mpr (by
      have d := strictR (Spacing.endAt s i) (tll (pow_pos (lo s)) (leP _ (radius s)))
      rwa [p0] at d)
  have f (T) : Inside (fun r => erased J O a D T k c q (indexAt c q l z b+r)) :=
    graph_exists (erasedD J O p T _ _ _ (RV.const _) ((Num.const _).add (Num.norm (V.root M))))
  have m : Grid.block (erased J O a D T k c q) (chunk c q l) (position c q z b)=
      Grid.block (erased J O a D T' k c q) (chunk c q l) (position c q z b) :=
    sigma_eq (f T) (f T') (fun j d => local_erased J v v' y' eq h (fits e d) lim D a)
  unfold testAt passes level
  unfold D b at m
  rw [m]

theorem output_same (h : Sees J k c q (finishAt c q l z (Spacing.endAt s (S i))) T T')
    (lim : Cut.Limit C.K (cutOf c)) (p : Inside a) (u : N M) :
    let O := J.observer B v v' y'
    output J O a k c q l z s i u T=output J O a k c q l z s i u T' := by
  intro O
  unfold output
  simp only [O,next_same J v v' y' eq h u,test_same J v v' y' eq h lim p]

end Book
end Visits
end MartinLR.Transfer

