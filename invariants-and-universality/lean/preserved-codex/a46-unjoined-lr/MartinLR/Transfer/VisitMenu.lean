import MartinLR.Transfer.VisitValue
import MartinLR.Transfer.ReportSlots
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

def cube (o : Fn M) (n : N M) : Coins (pow n) :=
  ⟨n,(Alphabet.all o).choose n,(Alphabet.all o).choose_spec.2 n⟩

def coins (k : N M) := cube C.o (span J O.width k)
def price (k c : N M) := pow (span J O.width k)*size J k c

def cell (k c u : N M) := Codes.raw (coins J O k) (price J O k c)
  (fun T => pow (exponent c)*valAt J O k c (sample (hi u)) T)

def menu (k c j : N M) := cp (span J O.n k)
  (tab (cp j (S (lastWord (span J O.n k)))) (cell J O k c))

variable (y : C.o=IU823FO.bit Y)
include y
theorem nPC : Computes C.o O.n := y.symm ▸ O.nPC
theorem wPC : Computes C.o O.width := y.symm ▸ O.wPC

theorem pricePC (fk : Computes C.o f) (fc : Computes C.o g) :
    Computes C.o (fun z => price J O (f z) (g z)) :=
  mulPC (powerPC (spanPC J fk (wPC O y))) (sizePC J fk fc)

theorem cellPC (fk : Computes C.o f) (fc : Computes C.o g) (da : Computes C.o a) :
    Computes C.o (fun z => cell J O (f z) (g z) (a z)) := by
  have w := spanPC J fk (wPC O y)
  refine w.pair (((Alphabet.all C.o).choose_spec.1.ap w).pair ((pricePC J O y fk fc).pair ?_))
  apply Computes.tab (r:=fun z t => pow (exponent (g z))*
    valAt J O (f z) (g z) (sample (hi (a z))) (sample t)) (lastWordPC w).succ
  exact mulPC (powerPC (fc.ap ident.left).right.left)
    (valPC J O y (fk.ap ident.left) (fc.ap ident.left) (da.ap ident.left).right ident.right)

theorem menuPC (fk : Computes C.o f) (fc : Computes C.o g) (da : Computes C.o a) :
    Computes C.o (fun z => menu J O (f z) (g z) (a z)) := by
  have n := spanPC J fk (nPC O y)
  exact n.pair (Computes.tab (r:=fun z => cell J O (f z) (g z))
    (da.pair (lastWordPC n).succ) (cellPC J O y (fk.ap ident.left) (fc.ap ident.left) ident.right))

theorem read (k c j : N M) (D : Real M) :
    Reports.menu (menu J O k c j) j D = Codes.raw (coins J O k) (price J O k c)
      (fun T => pow (exponent c)*valAt J O k c D T) := by
  have b : Inside (cell J O k c) := (cellPC J O y (kon k) (kon c) ident).1
  simp only [Reports.menu,menu,lo_cp,hi_cp]
  rw [look_tab b (cp_lt (strictR j (ltS.mpr
    (level_le _ _ (show Level (span J O.n k) (Cyl D _) from ⟨D,rfl⟩))))),cell,hi_cp]
  rw [valStream J O k c (agreeCyl (sample_mem (Cyl D (span J O.n k))))]

end Visits
end MartinLR.Transfer
