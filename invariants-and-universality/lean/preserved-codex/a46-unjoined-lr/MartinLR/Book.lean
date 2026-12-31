import MartinLR.Schedules
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Tables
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
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M} {D Q : Fn M}

def sizeAt (f : Fn M) (d k l : N M) := plus l (depth f d k)
def rateAt (f : Fn M) (d k l : N M) := plus k (sizeAt f d k l)
def entry (Δ : Real M → Real M) (f : Fn M) (x m : Real M) (e n d k l : N M) (r : Real M) :=
  projected (L2.list (sizeAt f d k l)) (frozen Δ f x m e n d k k) l r

theorem sizeD (a : Clock f) (d : Num C I) (k : Num C J) (l : Num C K) :
    Num C (fun z => sizeAt f (I z) (J z) (K z)) := by
  let p := ((FnV.fixed a.inside).call d).lo
  let q := (p.add p).add k
  exact l.add (q.add q)

theorem frozen_var (h : Data F v₀ E i u β Δ) (a : Clock f)
    (x : RV C X) (m : RV C Y) (e : Num C I₁) (n : Num C I₂) (d : Num C I₃)
    (k : Num C I₄) (g : Num C I₅) (r : RV C Z) :
    Num C (fun z => frozen Δ f (X z) (Y z) (I₁ z) (I₂ z) (I₃ z) (I₄ z) (I₄ z) (I₅ z) (Z z)) := by
  let y := vdD (FnV.fixed a.inside) d x (pairD r)
  apply Num.cond (Weighted.orderingD n g) _ (Num.const 0)
  exact (quoteD (h.graph y) ((e.cp n).cp g) (m.join (seedD r)) k k).lo

theorem entryD (h : Data F v₀ E i u β Δ) (a : Clock f)
    (x : RV C X) (m : RV C Y) (e : Num C I₁) (n : Num C I₂) (d : Num C I₃)
    (k : Num C I₄) (l : Num C I₅) (r : RV C Z) (g : Num C I) :
    Num C (fun z => entry Δ f (X z) (Y z) (I₁ z) (I₂ z) (I₃ z) (I₄ z) (I₅ z) (Z z) (I z)) := by
  let w := sizeD a d k l
  let t := sampleD ((FirstJump.Coding.Internal.wordsD w.up).look (Num.norm (V.last C)))
  apply sigmaD (F:=fun z j => frozen Δ f (X z) (Y z) (I₁ z) (I₂ z) (I₃ z) (I₄ z) (I₄ z) (I z)
    (patch (I₅ z) (Z z) (Energy.point (L2.list (sizeAt f (I₃ z) (I₄ z) (I₅ z))) j)))
    (stretchD (Num.const 1) w)
  exact frozen_var h a x.up m.up e.up n.up d.up k.up g.up (patchD l.up r.up t)

def book (Δ : Real M → Real M) (f : Fn M) (w : N M) :=
  let t := hi (lo w)
  let c := lo (lo w)
  IU823FO.tab (orderLimit (lo t)) (entry Δ f (sample (lo (hi w))) (sample (hi (hi w)))
    (lo c) (lo t) (lo (hi c)) (hi (hi c)) (lo (hi t)) (sample (hi (hi t))))

theorem book_in (h : Data F v₀ E i u β Δ) (a : Clock f) : Inside (book Δ f) := by
  apply graph_exists
  let w := Num.norm (V.root M)
  let c := w.lo.lo
  apply Num.tab (r:=fun z => entry Δ f (sample (lo (hi (asN M z)))) (sample (hi (hi (asN M z))))
    (lo (lo (lo (asN M z)))) (lo (hi (lo (asN M z)))) (lo (hi (lo (lo (asN M z)))))
    (hi (hi (lo (lo (asN M z))))) (lo (hi (hi (lo (asN M z))))) (sample (hi (hi (hi (lo (asN M z)))))))
    (orderLimitD w.lo.hi.lo)
  exact entryD h a (sampleD w.hi.lo.up) (sampleD w.hi.hi.up) c.lo.up w.lo.hi.lo.up
    c.hi.lo.up c.hi.hi.up w.lo.hi.hi.lo.up (sampleD w.lo.hi.hi.hi.up) (Num.norm (V.last _))

end MartinLR.Tables
