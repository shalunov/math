import MartinLR.Rates
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Rates
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}
open FirstJump.Minima.Internal (accessSelf)
open Rounding (distance)
open MartinLR.Tables MartinLR.Recovery.Hidden
open FirstJump.Internal.Shifted (AE)
open RR.Internal.Reading
variable {d' k' L : N M} {T R : Fn M} {I₆ I₇ : Γ → N M}

theorem laterD (h : Data F v₀ E i u β Δ) (a : Clock f) (e : N M)
    (m : RV C X) (t : Num C I) (d : Num C J) (k : Num C K) :
    D C (fun z => AllLater Δ f e (X z) (I z) (J z) (K z)) := by
  apply D.allN
  let j := Num.norm (V.last C)
  apply D.imp (d.up.le j)
  apply D.allN
  let l := Num.norm (V.last C.up)
  apply D.imp (t.hi.up.up.le l)
  apply D.exN; apply D.allN
  let w := (Num.norm (V.last C.up.up)).up
  let r := Num.norm (V.last C.up.up.up)
  exact (w.le r).imp (nearbyD h a e m.up.up.up.up t.lo.up.up.up.up t.hi.up.up.up.up
    d.up.up.up.up k.up.up.up.up j.up.up.up r l.up.up)

theorem spatialD (h : Data F v₀ E i u β Δ) (a : Clock f) (e : N M)
    (m : RV C X) (t : Num C I) (d : Num C J) (q : Num C K) :
    D C (fun z => Spatial Δ f e (X z) (I z) (J z) (K z)) := by
  apply D.allN
  let k := Num.norm (V.last C)
  exact (q.up.le k).imp (laterD h a e m.up t.up d.up k)

theorem temporalD (h : Data F v₀ E i u β Δ) (a : Clock f) (e : N M)
    (m : RV C X) (t : Num C I) (z : Num C J) :
    D C (fun s => Temporal Δ f e (X s) (I s) (J s)) := by
  apply D.allN
  let d := Num.norm (V.last C)
  apply D.imp (z.up.le d)
  apply D.exN
  exact spatialD h a e m.up.up t.up.up d.up (Num.norm (V.last C.up))

theorem settlesD (h : Data F v₀ E i u β Δ) (a : Clock f) (e : N M) :
    Region M (Settles Δ f e) := by
  intro Γ C X m
  apply D.allN; apply D.exN
  exact temporalD h a e m.up.up (Num.norm (V.last C)).up (Num.norm (V.last C.up))

def cuts (Δ : Real M → Real M) (f : Fn M) (e : N M) (j : N M) (m : Real M) :=
  (lo j = 0 ∧ Temporal Δ f e m (lo (hi j)) (hi (hi j))) ∨
  (lo j ≠ 0 ∧ Spatial Δ f e m (lo (hi j)) (lo (hi (hi j))) (hi (hi (hi j))))

theorem cutsD (h : Data F v₀ E i u β Δ) (a : Clock f) (e : N M) :
    ChoiceDef M (cuts Δ f e) := by
  intro Γ C J X j m
  let p := j.lo.eq (Num.const 0)
  have y := temporalD h a e m j.hi.lo j.hi.hi
  have z := spatialD h a e m j.hi.lo j.hi.hi.lo j.hi.hi.hi
  unfold cuts
  exact (p.and y).or (p.neg.and z)

end MartinLR.Rates
