import MartinLR.Recovery.CoeffPrice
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

variable {L : N M}

def fullAcceptance (E : Real M) (β C : Real M → Real M)
    (i n k m L : N M) (x r h t : Real M) :=
  Accepted E β C (strong (data C i)) x r h i n k m L (evenPart t) (oddPart t)

theorem fullR (a : ProjectionData Φ o Y₀ E i g β C τ μ) (n k m L : N M)
    (x r h : Real M) : Region M (fullAcceptance E β C i n k m L x r h) :=
  fun t => acceptedD a (strong_clock a.grid.internal) x r h n k m L (evenD t) (oddD t)

theorem outer_sections (ad : AD M) (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (v : Thin (Triangle.Trial r k (Triangle.table m L) (fun y =>
      ¬SmallMeans (data C i) d (S n) (costPower (plus p (S (S b)))) h y))
      (plus (FirstJump.Internal.Shifted.two M) (S (S b)))) (x : Real M) :
    Thin (costly false (fullAcceptance E β C i n k m L x r h) p) b := by
  apply pair_price ad (costlyR false (fullR a n k m L x r h) p)
  apply (single_section false v).sub
  intro c q
  apply Classical.byContradiction
  intro g₀
  have u := coeff_price ad a (not_not.mp g₀) x
  have f := single_section (b:=p) false u
  apply q
  apply f.sub
  intro t e
  apply Classical.byContradiction
  intro w₀
  apply e
  apply (not_not.mp w₀).sub
  intro s v₀
  simpa only [part,weave,ite_false,Bool.false_eq_true,fullAcceptance,atCoeff,even_join,odd_join]
    using v₀

theorem outer_price (ad : AD M) (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (v : Thin (costly false (fullAcceptance E β C i n k m L x r h) (S (S b)))
      (plus (S (S b)) (lo w))) :
    Thin (fun t => Accepted E β C (strong (data C i)) x r h i n k m L
      (conditioned w (evenPart t)) (oddPart t)) b := by
  apply pair_price ad (fun t => acceptedD a (strong_clock a.grid.internal) x r h n k m L
    (conditionedD (Num.const w) (evenD t)) (oddD t))
  apply (conditional_price w v).sub
  intro c e t
  apply e
  apply t.sub
  intro y u
  simpa only [part,weave,ite_false,Bool.false_eq_true,fullAcceptance,even_join,odd_join]
    using u

end MartinLR.Recovery.Hidden
