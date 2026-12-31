import MartinLR.Transfer.FirstThreshold
import MartinLR.Transfer.RowRandom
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

open CDF.Kernel

def choice (a : Fn M) (k c q l z s i u : N M) (T : Real M) :=
  Register.Threshold.choose (sizeAt J O a k c q l z s i) (span J O.width k)
    (function J O a k c q l z s i u T)

def PriorBits (a : Fn M) (k c q l z s i : N M) (T T' : Real M) :=
  ∀ r, Used J k c q (endTrial c q l z s i) (lo r) →
    Cut.below C.K (trialCut C a c q l z s i) (lo r) → IU823FO.bit T r=IU823FO.bit T' r

include eq

theorem frozen (lim : Cut.Limit C.K (cutOf c)) (d : Inside a)
    (p : PriorBits J a k c q l z s i T T') (u : N M) :
    let O := J.observer B v v' y'
    function J O a k c q l z s i u T=function J O a k c q l z s i u T' := by
  intro O
  funext j
  let n := span J O.width k
  let U := slice J a k c q l z s i
  let W := Register.put C.K U n n j
  have g : LocalPred M (fun r => r<n) := fun r => r.lt (Num.const _)
  have u' : LocalPred M U := sliceD J _ _ _ _ _ _ _ _
  let V := fill (fun r => r<n) (W T') (W T)
  have m : Sees J k c q (endTrial c q l z s i) (W T) V := by
    intro r b l
    rw [fill_bit g]
    split
    next e =>
      unfold W Register.put
      rw [Register.write_bit _ u',Register.write_bit _ u']
      split
      · rfl
      next h =>
        have w : lo r<n := llt (ll (cpL _ _) (.inl (full_pair r))) e
        have y : hi r<n := llt (ll (cpR _ _) (.inl (full_pair r))) e
        exact p r b (Classical.byContradiction fun z => h ⟨⟨b,l,z⟩,w,y⟩)
    rfl
  apply Eq.trans (output_same J v v' y' eq m lim d u)
  apply output_local J O d
  intro r b
  rw [fill_bit g,ite_eq_left b]

theorem choice_frozen (lim : Cut.Limit C.K (cutOf c)) (d : Inside a)
    (p : PriorBits J a k c q l z s i T T') (u : N M) :
    let O := J.observer B v v' y'
    choice J O a k c q l z s i u T=choice J O a k c q l z s i u T' := by
  intro O
  rw [choice,choice,frozen J v v' y' eq lim d p u]

theorem valid_choice (v₀ : AtCall J k c x t) (lim : Cut.Limit C.K (cutOf c))
    (d : Usable J k c (lo x) l z) (s i u : N M) (T : Real M) :
    let O := J.observer B v v' y'
    let a := branch J k c x t
    Mesh.Trial.Valid (sizeAt J O a k c (lo x) l z s i) (span J O.width k)
      (function J O a k c (lo x) l z s i u T) (choice J O a k c (lo x) l z s i u T) := by
  intro O a
  exact Register.Threshold.valid (functionIn J O (branchIn J k c x t) _ _ _ _ _ _ _ _ _)
    _ _ (fun j => mesh_price J v v' y' eq v₀ lim d s i u j T)

theorem trial_chance (v₀ : AtCall J k c x t) (lim : Cut.Limit C.K (cutOf c))
    (d : Usable J k c (lo x) l z) (s i u : N M) (T : Real M) (sign : Prop) (b : N M) :
    let O := J.observer B v v' y'
    let a := branch J k c x t
    let h := sizeAt J O a k c (lo x) l z s i
    let n := span J O.width k
    let D := Rates.invDelta (plan c (lo x)).s
    let r := Mesh.count (n+b) h
    let G := function J O a k c (lo x) l z s i u T
    let θ := choice J O a k c (lo x) l z s i u T
    r ≤ 4*D*tally (Mesh.Trial.PaidAt h n D G θ sign b) r := by
  intro O a h n D r G θ
  exact Mesh.Trial.price (functionIn J O (branchIn J k c x t) _ _ _ _ _ _ _ _ _)
    (Mesh.Trial.min_delta (leQ _ _)) sign (valid_choice J v v' y' eq v₀ lim d s i u T) b

end Book
end Visits
end MartinLR.Transfer

