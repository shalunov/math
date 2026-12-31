import MartinLR.Recovery.OuterSections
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

def priceDepth (w : N M) := S (S (plus (fourBits M) (lo w)))
def meanPrecision (w : N M) := costPower (plus (fourBits M) (priceDepth w))
def trialPrecision (w : N M) := plus (FirstJump.Internal.Shifted.two M) (priceDepth w)

theorem no_conflict (ad : AD M)
    (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (v : Conflict E β C i n w k m L d (meanPrecision w) (trialPrecision w) x r h) :
    False := by
  have u := outer_sections (b:=plus (fourBits M) (lo w)) (p:=fourBits M) ad a v.2 x
  have c := outer_price (b:=FirstJump.Internal.Shifted.two M) ad a u
  have y := thin_mono v.1 (le_of_lt (next (FirstJump.Internal.Shifted.two M)))
  exact not_thin_univ M ((c.either y).sub (fun _ _ => Classical.em _))

theorem no_obstruction (ad : AD M)
    (p₀ : ProjectionData Φ o Y₀ E i g β C τ μ) (pieces : Pieces C i U)
    (t : Strip l z) (v : MartinLof x z)
    (a : Obstruction E β C i U l j e w x f z h r s) : False := by
  obtain ⟨d,n,q⟩ := common_obstruction ad p₀ pieces t v a (meanPrecision w) (trialPrecision w)
  obtain ⟨k,m,L,_,_,_,u⟩ := q n (refl _)
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := u 0
  exact no_conflict ad p₀ e

theorem alternative_jump (ad : AD M)
    (p₀ : ProjectionData Φ o Y₀ E i g β C τ μ) (pieces : Pieces C i U)
    (a : Alternative E β C τ μ i o Φ U x) :
    ∀ f, Φ x = degree f → TLe (IU8114.jump x) f := by
  obtain ⟨z,h,l,j,m,t,_,u⟩ := a
  intro f b
  obtain ⟨_,_,_,_,_,_,v⟩ := u f b
  apply v.resolve_right
  rintro ⟨_,_,_,q⟩
  exact no_obstruction ad p₀ pieces t (vanLambalgen.mp m.1).1 q

end MartinLR.Recovery.Hidden
