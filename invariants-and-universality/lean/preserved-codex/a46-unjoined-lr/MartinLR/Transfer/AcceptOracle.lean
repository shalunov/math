import MartinLR.Transfer.LeastOracle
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

namespace Chunks

theorem accept_iff (i n w : N M) (T : Real M) :
    Accept O i n w T ↔ ∃ j, j<lo (O.clopen.raw i T) ∧ j<pow (O.clopen.h i) ∧ n≤O.n i ∧
      Cyl (sample (look (O.clopen.raw i T) j)) n=w := by
  constructor
  · rintro ⟨z,⟨j,h,r,rfl⟩,p,q⟩
    exact ⟨j,h,r,p,q⟩
  rintro ⟨j,h,r,p,q⟩
  exact ⟨_,⟨j,h,r,rfl⟩,p,q⟩

variable {b' : Fn M}
include y key
theorem acceptPC (i : Computes C.o K') (u : Computes C.o L') (b : Computes C.o a)
    (w : Computes C.o f) (v : Computes C.o g) (n : Computes C.o b') :
    Check C.o (fun z => Accept O (K' z) (b' z) (L' z) (fill (Cut.mask C.K (a z))
      (sample (f z)) (sample (g z)))) := by
  have l : Computes C.o O.clopen.list := y.symm ▸ O.clopen.lPC
  have h : Computes C.o O.clopen.h := y.symm ▸ O.clopen.hPC
  have p : Computes C.o O.clopen.width := y.symm ▸ O.clopen.wPC
  let B := fun z => IU823FO.bit (fill (Cut.mask C.K (a z)) (sample (f z)) (sample (g z)))
  have c := Computes.tab (r:=B) (p.ap i) (maskedBit key (b.ap ident.left)
    (w.ap ident.left) (v.ap ident.left) ident.right)
  let W := l.ap (i.pair c)
  apply Check.congr _ (fun z => (accept_iff O _ _ _ _).symm)
  apply checkSome _ W.left
  exact (Check.lt ident.right ((powerPC (h.ap i)).ap ident.left)).both
    ((Check.le (n.ap ident.left) (((nPC O y).ap i).ap ident.left)).both
      (Check.eq (sampleCyl ((W.ap ident.left).look ident.right) (n.ap ident.left)) (u.ap ident.left)))

theorem prefixPC (k : Computes C.o K') (c : Computes C.o a) (n : Computes C.o b)
    (j : Computes C.o f) (u : Computes C.o L') (v : Computes C.o g) :
    Computes C.o (fun z => prefixMass J O (K' z) (a z) (b z) (f z) (L' z) (sample (g z))) := by
  let i := (J.rowPC k j).right.right.left.left
  let r := spanPC J k (wPC O y)
  let A := (Alphabet.all C.o).choose_spec.1.ap r
  apply MartinLR.Weighted.sigmaPC (F:=fun z m => Grid.bit (Accept O
    ((J.board (K' z)).idAt (f z)) (b z) (L' z) (fill (Cut.mask C.K (cutOf (a z)))
    (sample (g z)) (Energy.point (coins J O (K' z)) m)))) (powerPC r)
  exact Test.bitPC (acceptPC O y key (i.ap ident.left) (u.ap ident.left) (c.ap ident.left).left
    (v.ap ident.left) ((A.ap ident.left).look ident.right) (n.ap ident.left))

theorem avgPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (n : Computes C.o H') (i : Computes C.o f) (u : Computes C.o L') (v : Computes C.o g) :
    Computes C.o (fun z => avg J O (K' z) (a z) (b z) (H' z) (f z) (L' z) (sample (g z))) := by
  apply MartinLR.Weighted.sigmaPC (F:=fun z j => portion J (K' z) (a z) (b z) (f z) j *
    prefixMass J O (K' z) (a z) (H' z) j (L' z) (sample (g z))) (J.lastPC.ap k)
  exact mulPC (portionPC J (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
    (i.ap ident.left) ident.right) (prefixPC J O y key (k.ap ident.left)
      (c.ap ident.left) (n.ap ident.left) ident.right (u.ap ident.left) (v.ap ident.left))

end Chunks
end Visits
end MartinLR.Transfer
