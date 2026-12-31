import MartinLR.Transfer.RealExperiment
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 600000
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
variable {a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {K' L' R'' F' G' W' P' H' T'' S' U'' : Fn M}
variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

variable {T''' W'' : Fn M}

include y key

theorem pickPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (r : Computes C.o U'') :
    Computes C.o (fun u => pick J O (K' u) (a u) (b u) (F' u) (G' u)
      (S' u) (f u) (U'' u) (sample (g u))) :=
  let w := midPC s i
  (presentPC J O y key k c q l z v w r).choose
    (sampleCyl (namesPC J O y key k c q l z v w r) (LPC J O y k c q l z w)).succ (kon 0)

theorem trackPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (r : Computes C.o U'') :
    Computes C.o (fun u => track J O (K' u) (a u) (b u) (F' u) (G' u)
      (S' u) (U'' u) (sample (g u)) (f u)) :=
  loop (s:=fun u t j => nextAt J O (K' u) (a u) (b u) (F' u) (G' u)
    (S' u) t j (sample (g u))) i (pickPC J O y key k c q l z v s (kon _) r)
    (nextPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
      (l.ap ident.left) (z.ap ident.left) (v.ap ident.left) (s.ap ident.left)
      ident.right.left ident.right.right)

theorem matchingPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (r : Computes C.o U'') :
    let E := fun u => Matching J O (K' u) (a u) (b u) (F' u) (G' u)
      (S' u) (U'' u) (f u) (sample (g u))
    Check C.o (fun u => E (lo u) (hi u)) :=
  (Check.lt ident.right ((rowsPC c q).ap ident.left)).both
    (Check.eq (pickPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
      (l.ap ident.left) (z.ap ident.left) (v.ap ident.left) (s.ap ident.left)
      (i.ap ident.left) ident.right) ((trackPC J O y key k c q l z v s i r).ap ident.left))

theorem eligiblePC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (r : Computes C.o U'') :
    Check C.o (fun u => Eligible J O (K' u) (a u) (b u) (F' u) (G' u)
      (S' u) (U'' u) (f u) (sample (g u))) := by
  let E := fun u => Matching J O (K' u) (a u) (b u) (F' u) (G' u)
      (S' u) (U'' u) (f u) (sample (g u))
  apply Check.both (Check.eq (trackPC J O y key k c q l z v s i r) (kon 0)).neg
  apply (checkSome (T:=E) (matchingPC J O y key k c q l z v s i r) (rowsPC c q)).congr
  exact fun _ => ⟨fun ⟨j,_,h⟩ => ⟨j,h⟩,fun ⟨j,h⟩ => ⟨j,h.1,h⟩⟩

theorem minMatchPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (r : Computes C.o U'') :
    Computes C.o (fun u => minim (Matching J O (K' u) (a u) (b u) (F' u) (G' u)
      (S' u) (U'' u) (f u) (sample (g u)))) :=
  leastPC (matchingPC J O y key k c q l z v s i r) (rowsPC c q) (fun _ _ e => e.1)

end Book
end Visits
end MartinLR.Transfer
