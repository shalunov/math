import MartinLR.Transfer.PresentOracle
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
variable {a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {K' L' R'' F' G' W' P' H' T'' S' U'' : Fn M}
variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

include y key

theorem nextPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (u : Computes C.o U'') :
    Computes C.o (fun r => nextAt J O (K' r) (a r) (b r) (F' r) (G' r)
      (S' r) (f r) (U'' r) (sample (g r))) := by
  let A := fun r => available J O (K' r) (a r) (b r) (F' r) (G' r)
    (S' r) (f r) (U'' r) (sample (g r))
  have p : Check C.o (fun z => A (lo z) (hi z)) :=
    availPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
      (l.ap ident.left) (z.ap ident.left) (v.ap ident.left)
      (s.ap ident.left) (i.ap ident.left) (u.ap ident.left) ident.right
  let d := rowsPC c q
  let m := leastPC (P:=A) p d (fun _ _ v => v.1)
  let j := endPC s i.succ
  let w := LPC J O y k c q l z (midPC s i.succ)
  let t := (sampleCyl (namesPC J O y key k c q l z v j m) w).succ
  let r := (sampleCyl (namesPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
    (l.ap ident.left) (z.ap ident.left) (v.ap ident.left) (j.ap ident.left) ident.right)
    (w.ap ident.left)).succ
  let N := fun r j => Spacing.parent (L J O (K' r) (a r) (b r) (F' r) (G' r))
    (names J O (K' r) (a r) (b r) (F' r) (G' r) (sample (g r))
      (Spacing.endAt (S' r) (S (f r))) j) (midAt (S' r) (S (f r)))
  have yes : Check C.o (fun z => ∃ j, A z j) := by
    apply (checkSome (T:=A) p d).congr
    exact fun _ => ⟨fun ⟨j,_,h⟩ => ⟨j,h⟩,fun ⟨j,h⟩ => ⟨j,h.1,h⟩⟩
  have all : Check C.o (fun z => ∀ j, j<Chunks.rows (a z) (b z) →
      ¬(A z j ∧ ¬N z j=N z (minim (A z)))) := by
    apply checkEvery _ d
    exact (p.both (Check.eq r (t.ap ident.left)).neg).neg
  have same : Check C.o (fun z => ∀ j, A z j → N z j=N z (minim (A z))) := by
    apply all.congr
    exact fun _ => ⟨fun f j h => Classical.byContradiction (fun x => f j h.1 ⟨h,x⟩),
      fun f j _ h => h.2 (f j h.1)⟩
  apply ((yes.both same).choose t (kon 0)).cong
  intro z
  unfold nextAt Signs.nextWord Spacing.advance
  dsimp only
  split
  next h => split
            · rfl
            next e => exact (e h).elim
  next h => split
            next e => exact (h e).elim
            · rfl

theorem testPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (w : Computes C.o W') :
    Check C.o (fun r => testAt J O (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r) (W' r) (sample (g r))) := by
  let m := chunkPC c x.left l
  let N := mulPC (serialPC (fanPC c x.left) z (endPC s i).succ) m
  apply Check.lt (mulPC m (mulPC (basePC J k c x.left) (powerPC (spanPC J k (wPC O y)))))
  apply mulPC (reciprocalPC c _)
  apply MartinLR.Weighted.sigmaPC (F:=fun r j =>
    erased J O (branch J (K' r) (a r) (b r) (T'' r))
      (sample (pred (W' r))) (sample (g r)) (K' r) (a r) (lo (b r))
      (indexAt (a r) (lo (b r)) (F' r) (G' r) (S (Spacing.endAt (S' r) (f r)))+j)) m
  exact erasedPC J O y key (k.ap ident.left) (c.ap ident.left) (x.ap ident.left)
    (t.ap ident.left) ((N.ap ident.left).add ident.right) (w.prev.ap ident.left) (v.ap ident.left)

theorem outputPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (u : Computes C.o U'') :
    Computes C.o (fun r => output J O (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r) (U'' r) (sample (g r))) :=
  let w := nextPC J O y key k c x.left l z v s i u
  (testPC J O y key k c x t l z v s i w).choose w (kon _)

end Book
end Visits
end MartinLR.Transfer

