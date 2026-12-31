import MartinLR.ThroughTranscript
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

def loss (n : N M) := ev (eight (orderLimit n))

def Nearby (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M)
    (n l d k d' k' L : N M) :=
  let p := rateAt f d' k' L
  let t := rateAt f d k l
  t ≤ p ∧ ∀ x r g, g < orderLimit n →
    stretch (distance
      (projected (L2.list (sizeAt f d' k' L)) (frozen Δ f x m e n d' k' k') l r g)
      (stretch (entry Δ f x m e n d k l r g) (IU823FO.cut p t))) (loss n) ≤ pow p

def AllLater (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M) (i d k : N M) :=
  ∀ d', d ≤ d' → ∀ L, hi i ≤ L → ∃ z, ∀ k', z ≤ k' →
    Nearby Δ f e m (lo i) (hi i) d k d' k' L

def Spatial (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M) (i d q : N M) :=
  ∀ k, q ≤ k → AllLater Δ f e m i d k

def Temporal (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M) (i t : N M) :=
  ∀ d, t ≤ d → ∃ q, Spatial Δ f e m i d q

def Settles (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M) :=
  ∀ i, ∃ t, Temporal Δ f e m i t

theorem auxD (h : Data F v₀ E i u β Δ) (a : Clock f)
    (x : RV C X) (m : RV C Y) (e : N M) (n : Num C I₁) (d : Num C I₂)
    (k : Num C I₃) (l : Num C I₄) (L : Num C I₅) (r : RV C Z) (g : Num C I) :
    Num C (fun z => projected (L2.list (sizeAt f (I₂ z) (I₃ z) (I₅ z)))
      (frozen Δ f (X z) (Y z) e (I₁ z) (I₂ z) (I₃ z) (I₃ z)) (I₄ z) (Z z) (I z)) := by
  let w := sizeD a d k L
  let t := sampleD ((FirstJump.Coding.Internal.wordsD w.up).look (Num.norm (V.last C)))
  apply sigmaD (F:=fun z j => frozen Δ f (X z) (Y z) e (I₁ z) (I₂ z) (I₃ z) (I₃ z) (I z)
    (patch (I₄ z) (Z z) (Energy.point (L2.list (sizeAt f (I₂ z) (I₃ z) (I₅ z))) j)))
    (stretchD (Num.const 1) w)
  exact frozen_var h a x.up m.up (Num.const e) n.up d.up k.up g.up (patchD l.up r.up t)

theorem nearbyD (h : Data F v₀ E i u β Δ) (a : Clock f) (e : N M)
    (m : RV C X) (n : Num C I₁) (l : Num C I₂) (d : Num C I₃) (k : Num C I₄)
    (d' : Num C I₅) (k' : Num C I₆) (L : Num C I₇) :
    D C (fun z => Nearby Δ f e (X z) (I₁ z) (I₂ z) (I₃ z) (I₄ z) (I₅ z) (I₆ z) (I₇ z)) := by
  let p := k'.add (sizeD a d' k' L)
  let t := k.add (sizeD a d k l)
  apply D.and (t.le p)
  apply allR; apply allR; apply D.allN
  let x := (RV.view (V.last C)).up.up
  let r := (RV.view (V.last C.up)).up
  let g := Num.norm (V.last C.up.up)
  let b := orderLimitD n.up.up.up
  let c := b.add b
  let y := (c.add c).add (c.add c)
  let A := auxD h a x m.up.up.up e n.up.up.up d'.up.up.up k'.up.up.up l.up.up.up L.up.up.up r g
  let B := stretchD (entryD h a x m.up.up.up (Num.const e) n.up.up.up d.up.up.up k.up.up.up
    l.up.up.up r g) (p.cut t).up.up.up
  exact (g.lt b).imp ((stretchD ((A.cut B).add (B.cut A)) (y.add y)).le (stretchD (Num.const 1) p.up.up.up))

end MartinLR.Rates
