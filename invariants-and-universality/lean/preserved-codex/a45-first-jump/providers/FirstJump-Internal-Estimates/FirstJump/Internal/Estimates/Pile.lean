import FirstJump.Internal.Estimates.Claims
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}

open RR.Internal RR.Internal.Listing
variable {R U b : N M} {cr : Coins R} {cu : Coins U}
  {F : N M → N M → N M → Real M → Prop}
  {I J K L : Γ → N M}


def Cells (F : N M → N M → N M → Real M → Prop) : Prop :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J K Y}, Num A I → Num A J → Num A K → RV A Y →
    D A (fun z => F (I z) (J z) (K z) (Y z))

def tickets (cu : Coins U) (F : N M → N M → N M → Real M → Prop) (i j : N M) :=
  pile U fun a => slice (F i j a) cu.width

def tallyCells (cu : Coins U) (F : N M → N M → N M → Real M → Prop) (i j : N M) :=
  sigma U fun a => size (F i j a) cu.width

theorem pile_var {P : Γ → N M → N M → Prop} (n : N M) (w : Num A L)
    (d : D A.up.up (fun z => P z.1.1 (asN M z.1.2) (asN M z.2))) :
    D A (fun z => pile n (P z) (L z)) := by
  apply D.exN
  apply D.exN
  let i := (Num.norm (V.last A)).up
  let y := Num.norm (V.last A.up)
  exact (i.lt (Num.const _)).and (d.and (w.up.up.eq (i.cp y)))

theorem Cells.sl (d : Cells F) (i : Num A I) (j : Num A J) (k : Num A K)
    (m : N M) (w : Num A L) :
    D A (fun z => slice (F (I z) (J z) (K z)) m (L z)) := by
  apply D.exR
  let y := RV.view (V.last A)
  exact (w.up.eq (cylD y (Num.const _))).and (d i.up j.up k.up y)

theorem Cells.size' (d : Cells F) (i : Num A I) (j : Num A J) (k : Num A K)
    (m : N M) : Num A (fun z => size (F (I z) (J z) (K z)) m) :=
  countD (P:=fun z => slice (F (I z) (J z) (K z)) m)
    (d.sl i.up j.up k.up m (Num.norm (V.last A)))

theorem Cells.tk (d : Cells F) (cu : Coins U) (i : Num A I) (j : Num A J)
    (w : Num A L) : D A (fun z => tickets cu F (I z) (J z) (L z)) :=
  pile_var (P:=fun z a => slice (F (I z) (J z) a) cu.width) U w
    (d.sl i.up.up j.up.up (Num.norm (V.last A)).up cu.width (Num.norm (V.last A.up)))

theorem Cells.total (d : Cells F) (cu : Coins U) : Matrix (tallyCells cu F) := by
  intro Γ A I J i j
  exact sigmaD (F:=fun z a => size (F (I z) (J z) a) cu.width) (Num.const U)
    (d.size' i.up j.up (Num.norm (V.last A)) _)

theorem Cells.tk_card (d : Cells F) (cu : Coins U) (i j : N M) :
    Card (tickets cu F i j) (tallyCells cu F i j) := by
  apply pile_card (fun k w => d.sl (Num.const i) (Num.const j) k cu.width w)
  · exact graph_exists (d.size' (Num.const i) (Num.const j) (Num.norm (V.root M)) _)
  exact fun k _ => size_card (fun y => d (Num.const _) (Num.const _) (Num.const _) y) _

def passes (cu : Coins U) (F : N M → N M → N M → Real M → Prop) (R j : N M) :=
  pile R (fun i => tickets cu F i j)

theorem Cells.all_card (d : Cells F) (cu : Coins U) (R : N M) :
    Card (pile U (passes cu F R)) (norm₁ R U (tallyCells cu F)) := by
  have v : Matrix (tallyCells cu F) := d.total cu
  apply pile_card _ (Matrix.total v.flip R)
  · intro i _
    exact pile_card (fun j w => d.tk cu j (Num.const i) w)
      (Matrix.row (f:=fun j i => tallyCells cu F i j) v.flip i) (fun j _ => d.tk_card cu j i)
  intro Γ A J L j w
  exact pile_var (P:=fun z i => tickets cu F i (J z)) R w
    (d.tk cu (Num.norm (V.last A)).up j.up.up (Num.norm (V.last A.up)))

end FirstJump.Internal.Estimates
