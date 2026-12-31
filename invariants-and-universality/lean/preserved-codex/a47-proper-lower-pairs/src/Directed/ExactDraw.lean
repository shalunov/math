import Directed.ObservationDomination
import Edge.Exclusion
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Resolution
open Design Product
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M} {d : Design M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4100

def Clear (P B R Z : Real M) :=
  let d := design M
  let a := d.seed B R Z
  ∀ i j, ¬(d.Inactive P a i j ∨ d.Common a i j)

theorem clear_draw (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (l : TLe C B) (r : Root J P B R) (s : StableLabel J B) :
    AE (Clear P B R) := by
  apply (_root_.Edge.exact_records ad g h l r s (TLe.refl B) s rfl).mono
  intro Z u i j y
  have a := (u i j).2.2.2.1
  rcases y with ⟨n,b,q,v,w⟩|⟨T,t,p,c⟩
  · exact v ((a.2.2.2.2.2.2 n b q).mp ((spec_programs ad).mpr w))
  exact c ((u i j).2.2.1.2.2 T t p)

theorem inactiveD {r : Γ → Real M} (P : Real M) (b : RV A x) (u : RV A r) (a : RV A z)
    (i : Num A p) (j : Num A q) : D A (fun w =>
      (design M).Inactive P ((design M).seed (x w) (r w) (z w)) (p w) (q w)) := by
  let d := design M
  let h := actual_samplers P
  let L := Program.readoutD u (Num.const d.bits)
  let Y := Program.readoutD a (Num.const d.bits)
  let T := b.join (L.join Y)
  let R := Program.readoutD L (Num.const d.unroll)
  let W := Program.readoutD T (Num.const d.main)
  let V₁ := b.join (permD L Y i)
  let V₂ := b.join (permD L W j)
  apply D.exN
  apply D.exN
  let n := (Num.norm (IU823FO.V.last A)).up
  let l := Num.norm (IU823FO.V.last A.up)
  let t := Num.cond (n.lo.le n) (bitD T.up.up n.lo) (bitD b.up.up (Num.const 0))
  apply ((l.eq (Num.const 0)).or (l.eq (Num.const 1))).and
  apply (t.eq l).neg.and
  apply D.exR
  let m := RV.view (IU823FO.V.last A.up.up)
  apply (D.TLe m ((RV.const P).join R.up.up.up)).and
  apply (_root_.Edge.sampleD₀ P ((FnV.fixed h.2.1).call (n.cp l).up) m).and
  apply D.exN
  apply D.exN
  exact (_root_.Edge.trialFairD V₁.up.up.up.up.up V₂.up.up.up.up.up m.up.up
    ((FnV.fixed h.1).call (n.cp l).up.up.up) (Num.norm (IU823FO.V.last A.up.up.up)).up
    (Num.norm (IU823FO.V.last A.up.up.up.up))).neg

end Resolution

end Directed
