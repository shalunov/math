import Directed.ExactDraw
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

theorem clearD (P : Real M) (b : RV A x) (r : RV A y) (a : RV A z) :
    D A (fun w => Clear P (x w) (y w) (z w)) := by
  let d := design M
  let L := Program.readoutD r (Num.const d.bits)
  let Y := Program.readoutD a (Num.const d.bits)
  let W := Program.readoutD (b.join (L.join Y)) (Num.const d.main)
  apply D.allN
  apply D.allN
  let i := (Num.norm (IU823FO.V.last A)).up
  let j := Num.norm (IU823FO.V.last A.up)
  apply D.neg
  apply (inactiveD P b.up.up r.up.up a.up.up i j).or
  apply D.exR
  let T := RV.view (IU823FO.V.last A.up.up)
  exact (D.TLe T (b.up.up.join (permD L.up.up Y.up.up i)).up).and
    ((D.TLe T (b.up.up.join (permD L.up.up W.up.up j)).up).and
      (D.TLe T b.up.up.up).neg)

theorem common_draw (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (q : Coded F) (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (p : Plans J Q I D₀ n)
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i))
    (r : MartinLof P R) (u : ∀ i, i < n → TLe C (entry M I i) ∧ Root J P (entry M I i) R) :
    AE (fun Z => ∀ i, i < n → (design M).Visit J F Q (entry M I i) (entry M D₀ i) R Z ∧
      Clear P (entry M I i) R Z) := by
  let H i Z := i < n → Clear P (entry M I i) R Z
  have a : ChoiceDef M H := fun i z =>
    (i.lt (Num.const _)).imp (clearD P (entryD (IU823FO.V.const I) i) (RV.const R) z)
  have v (i) : AE (H i) := by
    by_cases l : i < n
    · exact (clear_draw ad g h (u i l).1 (u i l).2 (st i l).1).mono fun _ b _ => b
    exact certain fun _ z => (l z).elim
  exact ((shared_visit ad g q f p st r).both (all_fair ad a v)).mono
    fun _ w i l => ⟨w.1 i l,w.2 i l⟩

def goodUpper (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P B Q : Real M) (j : N M) (R O : Real M) :=
  let d := design M
  ∃ T n I D₀ Z, Pool J F μ w₀ P B j R T n I ∧
    degree (join T (Program.readout Z d.bits)) = degree O ∧
    ∀ i, i < n → d.Visit J F Q (entry M I i) (entry M D₀ i) R Z ∧ Clear P (entry M I i) R Z

end Resolution

end Directed
