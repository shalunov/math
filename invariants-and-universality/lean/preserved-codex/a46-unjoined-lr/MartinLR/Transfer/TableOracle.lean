import MartinLR.Transfer.ScoreOracle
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

theorem flattenPC {V : N M → N M → Fn M} (s : Computes o a) (n : Computes o b)
    (j : Computes o f)
    (v : Computes o (fun z => V (lo (lo z)) (hi (lo z)) (hi z))) :
    Computes o (fun z => Grid.flat (a z) (b z) (V z) (f z)) := by
  apply MartinLR.Weighted.sigmaPC (F:=fun z i => sigma (b z)
    (fun k => if i*b z+k=f z then V z i k else 0)) s
  apply MartinLR.Weighted.sigmaPC (F:=fun z k =>
    if hi z*b (lo z)+k=f (lo z) then V (lo z) (hi z) k else 0) (n.ap ident.left)
  exact (Check.eq ((mulPC ident.left.right (n.ap ident.left.left)).add ident.right)
    (j.ap ident.left.left)).choose v (kon 0)

def actual (k c x t : N M) (T : Real M) :=
  data J O (branchIn J k c x t) T k c (lo x)

include y key
theorem bookPC (k : Computes C.o K') (c : Computes C.o a)
    (x : Computes C.o b) (t : Computes C.o T'') (v : Computes C.o F') :
    Test.BookPC C.o (fun z => (actual J O (K' z) (a z) (b z) (T'' z) (sample (F' z))).book) := by
  let p := J.lastPC.ap k
  let w := capacityPC J O y k
  refine ⟨mulPC p w,?_,?_⟩
  · intro f g h r i j
    apply flattenPC (V:=fun z => (actual J O (K' (f z)) (a (f z)) (b (f z)) (T'' (f z))
      (sample (F' (f z)))).payload (g z)) (p.ap r) (w.ap r) j
    let e := r.ap ident.left.left
    exact mulPC (portionPC J (k.ap e) (c.ap e) (x.ap e).left (i.ap ident.left.left)
      ident.left.right) (wordPC J O y key (k.ap e) (c.ap e).left ident.left.right
      ident.right (v.ap e))
  intro f g h r i j
  apply flattenPC (V:=fun z => (actual J O (K' (f z)) (a (f z)) (b (f z)) (T'' (f z))
    (sample (F' (f z)))).witness (lo (g z)) (h z)) (p.ap r) (w.ap r) i.right
  let e := r.ap ident.left.left
  let l := j.ap ident.left.left
  exact (Check.lt l (i.ap ident.left.left).left).choose
    (erasedPC J O y key (k.ap e) (c.ap e) (x.ap e) (t.ap e) l ident.right (v.ap e)) (kon 0)

theorem errorPC (k : Computes C.o K') (c : Computes C.o a)
    (x : Computes C.o b) (t : Computes C.o T'') (v : Computes C.o F') (r : Computes C.o g) :
    Check C.o (fun z => ErrorAt J O (branchIn J (K' z) (a z) (b z) (T'' z))
      (K' z) (a z) (lo (b z)) (sample (F' z)) (g z)) :=
  (bookPC J O y key k c x t v).exceptionPC (geometryPC c x.left)
    (mulPC (basePC J k c x.left) (powerPC (spanPC J k (wPC O y))))
    (reciprocalPC c _) (trialsPC c x.left) r

end Visits
end MartinLR.Transfer
