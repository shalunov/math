import MartinLR.Transfer.VisitWeights
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

def valAt (k c : N M) (D T : Real M) :=
  weighted (J.last k) (share J k c) (O.values (J.board k).idAt D) T

theorem valMeasured (k c : N M) (D : Real M) : Measured (valAt J O k c D) :=
  totalMeasured (scalar_weight (shareIn J k c) (O.scalar (J.board k).idPC.1 D)) _

theorem valWindow (k c : N M) (D : Real M) :
    Window (span J O.width k) (valAt J O k c D) := by
  apply totalWindow (scalar_weight (shareIn J k c) (O.scalar (J.board k).idPC.1 D))
  intro i l x y h
  have v := cyl_eq (h.mono (small J O.wPC.1 l))
  simp only [Observations.values,Observations.hit,Clopen.hit,Clopen.raw]
  change _ = share J k c i * Grid.bit (Clip
    (look (O.clopen.list (cp ((J.board k).idAt i) (Cyl y (O.width ((J.board k).idAt i))))))
    (lo (O.clopen.list (cp ((J.board k).idAt i) (Cyl y (O.width ((J.board k).idAt i))))))
    (pow (O.clopen.h ((J.board k).idAt i))) (Cyl D (O.n ((J.board k).idAt i))))
  rw [←v]
  rfl

theorem valStream (k c : N M) (p : Agree D D' (span J O.n k)) :
    valAt J O k c D = valAt J O k c D' := by
  funext T
  apply sigma_eq (scalar_in (scalar_weight (shareIn J k c) (O.scalar (J.board k).idPC.1 D)) T)
    (scalar_in (scalar_weight (shareIn J k c) (O.scalar (J.board k).idPC.1 D')) T)
  intro i l
  simp only [Observations.values,Observations.hit,cyl_eq (p.mono (small J O.nPC.1 l))]

theorem sampleCyl (u : Computes o f) (v : Computes o g) :
    Computes o (fun z => Cyl (sample (f z)) (g z)) :=
  Computes.tab (r:=fun z => IU823FO.bit (sample (f z))) v
    (samplePC (u.ap ident.left) ident.right)

theorem valPC (y : C.o = IU823FO.bit Y)
    (fk : Computes C.o f) (fc : Computes C.o g) (da : Computes C.o a) (tb : Computes C.o b) :
    Computes C.o (fun z => valAt J O (f z) (g z) (sample (a z)) (sample (b z))) := by
  apply MartinLR.Weighted.sigmaPC
    (F:=fun z i => share J (f z) (g z) i *
      O.values (J.board (f z)).idAt (sample (a z)) i (sample (b z))) (J.lastPC.ap fk)
  apply mulPC (sharePC J (fk.ap ident.left) (fc.ap ident.left) ident.right)
  have p := (J.rowPC (fk.ap ident.left) ident.right).right.right.left.left
  rw [y] at p da tb ⊢
  exact O.clopen.hitPC p (sampleCyl (da.ap ident.left) (O.nPC.ap p)) (tb.ap ident.left)

end Visits
end MartinLR.Transfer
