import MartinLR.Transfer.MeshChoice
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

variable {R₀ : Real M}

def extract (a : Fn M) (k c q l z s i : N M) :=
  Register.extract C.K (slice J a k c q l z s i) (span J O.width k)

def stepMap (a : Fn M) (k c q l z s i u : N M) (sign : Prop) (R T : Real M) :=
  Mesh.Trial.Map (sizeAt J O a k c q l z s i) (span J O.width k) (Rates.invDelta (plan c q).s)
    (function J O a k c q l z s i u T) (choice J O a k c q l z s i u T)
    sign (extract J O a k c q l z s i R) (extract J O a k c q l z s i T)

def paid (a : Fn M) (k c q l z s i u : N M) (sign : Prop) (T : Real M) :=
  Mesh.Trial.Paid (sizeAt J O a k c q l z s i) (span J O.width k) (Rates.invDelta (plan c q).s)
    (function J O a k c q l z s i u T) (choice J O a k c q l z s i u T)
    sign (extract J O a k c q l z s i T)

def Wins (a : Fn M) (k c q l z s i u j : N M) (sign : Prop) (T : Real M) :=
  j=0 ∨ u=j ∧ paid J O a k c q l z s i u sign T

theorem extract_rows (r : MartinLof Z R₀) (a : Fn M) (k c q l z s i : N M) :
    Mesh.RandomRows (sizeAt J O a k c q l z s i) Z (extract J O a k c q l z s i R₀) := by
  intro j _
  have e : lane j (extract J O a k c q l z s i R₀)=
      lane (Register.row C.K (slice J a k c q l z s i) (span J O.width k) j) R₀ := by
    apply Real.by_bit
    intro n
    rw [lane_bit,lane_bit,extract,Register.extract_bit _ (sliceD J _ _ _ _ _ _ _ _),lo_cp,hi_cp]
  rw [e]
  exact BitOrder.random_lane r _

theorem delta (c q : N M) : 2≤Rates.invDelta (plan c q).s := Mesh.Trial.min_delta (leQ _ _)

include eq in
theorem fixed_input (lim : Cut.Limit C.K (cutOf c)) (d : Inside a)
    (r : MartinLof Z R₀) (k q l z s i u prior target : N M) (T : Real M) :
    let O := J.observer B v v' y'
    ∃ w, Signs.sampled w=u ∧ Signs.prior w=prior ∧ Signs.target w=target ∧
      ∀ b T', PriorBits J a k c q l z s i T T' →
        stepMap J O a k c q l z s i u (b=1) R₀ T' →
        Signs.actual w b=output J O a k c q l z s i u T' ∧
        ∀ j, Wins J O a k c q l z s i u j (b=1) T' → Signs.count w j b := by
  intro O
  obtain ⟨w,wa,wp,wt,u'⟩ := Mesh.Trial.record
    (functionIn J O d k c q l z s i u T) (delta c q) (extract_rows J O r a k c q l z s i)
    (span J O.width k) (choice J O a k c q l z s i u T) u prior target
  refine ⟨w,wa,wp,wt,fun b T' p g => ?_⟩
  rw [choice_frozen J v v' y' eq lim d p u,frozen J v v' y' eq lim d p u] at u'
  obtain ⟨x,y⟩ := u' b _ g
  exact ⟨x.trans (function_actual J O d _ _ _ _ _ _ _ _ _),y⟩

include eq in
theorem predict (h : MonotoneLengths J (J.observer B v v' y') k)
    (r : MartinLof Z R₀) (x t : N M) (lim : Cut.Limit C.K (cutOf c))
    (l z s i j u prior target : N M) (T : Real M) :
    let O := J.observer B v v' y'
    let a := branch J k c x t
    let L' := L J O k c (lo x) l z
    ∃ w, Signs.sampled w=u ∧ Signs.prior w=prior ∧ Signs.target w=target ∧
      ∀ (b : N M) T' D, PriorBits J a k c (lo x) l z s i T T' →
        stepMap J O a k c (lo x) l z s i u (b=1) R₀ T' →
        Allocation.Safe J O D T' k c x t j l z → s=Allocation.phase J O T' (lo x) j →
        i<Schedule.lanes (plan c (lo x)).s →
        prior=Spacing.parent L' D (midAt s i) →
        target=Spacing.parent L' D (midAt s (S i)) →
        (Signs.wager w → (Signs.predict w ↔ b=1)) ∧
        (Wins J O a k c (lo x) l z s i u prior (b=1) T' → Signs.wager w) := by
  intro O a L'
  obtain ⟨w,wu,wp,wt,act⟩ := fixed_input J v v' y' eq lim (branchIn J k c x t) r
    k (lo x) l z s i u prior target T
  refine ⟨w,wu,wp,wt,fun b T' D p g q e l' ep et => ?_⟩
  obtain ⟨f,m⟩ := act b T' p g
  have e' : Signs.sampled w=Signs.prior w → Signs.actual w b=Signs.target w := by
    intro t
    have z := wu.symm.trans (t.trans (wp.trans ep))
    rw [f,z,wt,et,e]
    exact true_word J O h q l'
  refine ⟨Signs.hit e',fun z => Signs.makes ?_ ?_ e' ?_⟩
  · rw [wp,ep];exact ltS.mpr (zle _)
  · rw [wt,et];exact ltS.mpr (zle _)
  rw [wp]
  exact m prior z

end Book
end Visits
end MartinLR.Transfer

