import MartinLR.Recovery.SectionPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed Triangle
open FirstJump.Coding.Internal (Clock vd Later)
variable {E : Real M} {C β τ μ g : Real M → Real M} {f h : Real M} {l e : N M}
variable {Φ : Real M → M.obj} {Y₀ : Real M → Prop} {o : AddressOrder M}

variable {p b d : N M}

open FirstJump.Coding.Internal (GridDef)
open Listing.Lottery.Shift
open FirstJump.Majorants.Internal (Event Live tests baseWord)
variable {R t : Real M} {m q : N M}

theorem pair_price (ad : AD M) (a : Region M P)
    (v : Thin (costly false P (S (S b))) (S (S b))) :
    Thin P b := by
  apply from_closed ad a
  intro W h
  apply closed_sections false
  exact v.sub fun _ t q => t (q.sub (fun _ => h _))

def jointAt (E : Real M) (β C : Real M → Real M)
    (i d n : N M) (x r h z : Real M) (u : Real M) :=
  let v := vd (strong (data C i)) d x (join r (evenPart u))
  Event E (β v) (C v) (chartRow i n) (insert h z) (oddPart u)

theorem jointAtD (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (d : Num A I) (n : N M) (x r h z : Real M) (u : RV A X) :
    D A (fun v => jointAt E β C i (I v) n x r h z (X v)) := by
  let y := Coding.Internal.vdD (FnV.fixed (strong_clock a.grid.internal).inside)
    d (RV.const x) ((RV.const r).join (evenD u))
  exact eventD E _ (a.source.bases.graph y) (a.source.charts.graph y) (RV.const _) (oddD u)

def jointPower (b : N M) := ev (S (S (S b)))

theorem jointAt_price (ad : AD M) (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (v : SmallMeans (data C i) d n (jointPower b) h z) (x r : Real M) (j : N M) :
    Thin (jointAt E β C i (plus d (ev j)) n x r h z) b := by
  apply pair_price ad (fun u => jointAtD a (Num.const _) n x r h z u)
  have u := section_price (p:=S (S b)) (j:=S (S b)) ad (actual_grid a)
    a.family v x r j
  apply u.sub
  intro t e
  dsimp only
  intro h₁
  apply e
  apply h₁.sub
  intro y t₀
  change jointAt E β C i _ n x r h z (join t y) at t₀
  simpa only [jointAt,even_join,odd_join,a.chart,data] using t₀

end MartinLR.Recovery.Hidden
