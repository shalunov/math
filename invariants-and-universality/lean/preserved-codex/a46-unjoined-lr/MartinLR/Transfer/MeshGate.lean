import MartinLR.Transfer.RegisterPrice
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

theorem output_local (u : Inside a) (h : Agree T T' (span J O.width k)) (c q l z s i w : N M) :
    output J O a k c q l z s i w T=output J O a k c q l z s i w T' := by
  have e : ∀ D, erased J O a D T k c q=erased J O a D T' k c q :=
    fun D => congrFun (score_eq J O u h c q) D
  unfold output nextAt testAt passes level Chunks.names Chunks.valid
  simp only [e,P_eq J O h]

def slice (a : Fn M) (k c q l z s i : N M) :=
  band J k c q (endTrial c q l z s i) (trialCut C a c q l z s i)

theorem sliceD (a : Fn M) (k c q l z s i : N M) :
    LocalPred M (slice J a k c q l z s i) := bandsD J _ _ _ _ _

def sizeAt (a : Fn M) (k c q l z s i : N M) :=
  tally (slice J a k c q l z s i) (span J O.width k)

def drawAt (a : Fn M) (k c q l z s i : N M) (Y : Real M) :=
  Register.encode C.K (slice J a k c q l z s i) (span J O.width k) (span J O.width k) Y

def function (a : Fn M) (k c q l z s i u : N M) (T : Real M) (r : N M) :=
  output J O a k c q l z s i u
    (Register.put C.K (slice J a k c q l z s i) (span J O.width k) (span J O.width k) r T)

theorem functionIn (p : Inside a) (k c q l z s i u : N M) (T : Real M) :
    Inside (function J O a k c q l z s i u T) :=
  graph_exists (outputD J O p k c q l z s i (Num.const _)
    (Register.putD C.K (sliceD J a k c q l z s i) _ _ (Num.norm (V.root M)) (RV.const _)))

theorem function_draw (p : Inside a) (k c q l z s i u : N M) (T Y : Real M) :
    function J O a k c q l z s i u T (drawAt J O a k c q l z s i Y) =
      output J O a k c q l z s i u (fill (trialMask J a k c q l z s i) Y T) := by
  let d : LocalPred M (slice J a k c q l z s i) := sliceD J _ _ _ _ _ _ _ _
  rw [function,drawAt,Register.swap C.order d]
  apply output_local J O p
  intro j b
  rw [trialMask,fill_bit (Register.rangeD d _ _),fill_bit (partD J _ _ _ _ _)]
  have e := full_pair j
  have l := llt (ll (cpL _ _) (.inl e)) b
  have r := llt (ll (cpR _ _) (.inl e)) b
  simp only [Register.range,l,r,and_self,and_true]
  rfl

theorem function_actual (p : Inside a) (k c q l z s i u : N M) (T : Real M) :
    function J O a k c q l z s i u T (drawAt J O a k c q l z s i T) =
      output J O a k c q l z s i u T := by
  rw [function_draw J O p]
  have e : fill (trialMask J a k c q l z s i) T T=T := by
    apply Real.by_bit
    intro j
    rw [trialMask,fill_bit (partD J _ _ _ _ _)]
    split <;> rfl
  rw [e]

theorem draw_local (p : Inside a) (h : Agree T T' (span J O.width k))
    (c q l z s i u : N M) (Y : Real M) :
    function J O a k c q l z s i u Y (drawAt J O a k c q l z s i T) =
      function J O a k c q l z s i u Y (drawAt J O a k c q l z s i T') := by
  rw [function_draw J O p,function_draw J O p]
  apply output_local J O p
  intro j b
  rw [trialMask,fill_bit (partD J _ _ _ _ _),fill_bit (partD J _ _ _ _ _),h j b]

def cards (a : Fn M) (k c q l z s i : N M) :=
  Mesh.count (span J O.width k) (sizeAt J O a k c q l z s i)

include eq in
theorem mesh_price (v₀ : AtCall J k c x t) (lim : Cut.Limit C.K (cutOf c))
    (d : Usable J k c (lo x) l z) (s i u j : N M) (T : Real M) :
    let O := J.observer B v v' y'
    let a := branch J k c x t
    let m := cards J O a k c (lo x) l z s i
    16*tally (fun r => function J O a k c (lo x) l z s i u T r=S j) m ≤ m := by
  intro O a m
  let n := span J O.width k
  let Z := slice J a k c (lo x) l z s i
  let W := function J O a k c (lo x) l z s i u T
  have h : Inside a := branchIn J _ _ _ _
  have w : Inside W := functionIn J O h _ _ _ _ _ _ _ _ _
  have p : LocalPred M (fun r => W r=S j) := fun r => ((FnV.fixed w).call r).eq (Num.const _)
  have zD : LocalPred M Z := sliceD J _ _ _ _ _ _ _ _
  rw [←Register.sixteen M]
  apply Register.transfer C.order zD n n p
  apply Register.small_event (coins J O k)
  · exact fun t => p (Register.encodeD C.K zD n n t)
  · intro A B e g
    exact (draw_local J O h e c (lo x) l z s i u T).symm.trans g
  rw [Register.sixteen]
  have g : (fun r => W (Register.encode C.K Z n n (Energy.point (coins J O k) r))) =
      onBlock J O a k c (lo x) l z s i u T := by
    funext r
    exact function_draw J O h _ _ _ _ _ _ _ _ _ _
  have b (r) := congrFun g r
  unfold W at b
  simp only [b]
  exact block_price J v v' y' eq v₀ lim d _ _ _ _ _

end Book
end Visits
end MartinLR.Transfer

