import EnvelopeReduction1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Envelope
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Basic Summands
open Heisenberg (Twist null row col both row_eq col_eq)
variable {Z' : Resolution.Integers V} {A' : Alphabet V} {B' : Sparse.Sum H I}
variable {u : Section G H} {U' : Foundation G} {J' : Partial u U'}

variable {Q₁ : Cosets.Quot (multiples H n) D}
def Constraint (u : Section G H) (q : Cosets.Quot (multiples H n) D)
    (m : V.N) (f : V.obj) (x : Point G) (y : Point D) :=
  ∃ s, q.val s = y ∧ Cong n x (u.out.val s) ∧ Cong m (rep H f x) s

theorem constraintD : Formula (Constraint u Q₁ m f) := by
  intro _ ctx _ _ x y
  apply IU16410.DP.exG
  have z := DG.read (G:=H) (DF.here ctx)
  exact (IU16410.DP.eqG (Q₁.df z) y.up).both ((congD (DN.const _ _) x.up (u.out.df z)).both
    (congD (DN.const _ _) (repD (DF.const _ _) x.up) z))

theorem constraint_group (g : Abelian G) (h : Abelian H) (a : Reduced J' m f) :
    Plane (Constraint u Q₁ m f) := by
  obtain ⟨_,q,_⟩ := Residue.quotient h m
  let t := lower a q
  refine ⟨⟨1,Q₁.toArrow.one,by rw [u.out.one];exact Cong.refl _ _,?_⟩,?_,?_⟩
  · rw [Cong.iff q,q.toArrow.one]
    exact t.one
  · rintro x _ y _ ⟨s,rfl,k,v⟩ ⟨r,rfl,l,w⟩
    refine ⟨s*r,Q₁.times _ _,?_,Cong.trans h (a.1 _ _) (Cong.times h v w)⟩
    rw [u.out.times]
    exact Cong.times g k l
  rintro x _ ⟨s,rfl,k,v⟩
  refine ⟨s⁻¹,Q₁.toArrow.inverse _,?_,?_⟩
  · rw [u.out.inverse]
    exact Cong.inverse g k
  rw [Cong.iff q,q.toArrow.inverse,←(Cong.iff q).mp v]
  exact t.inverse x

theorem constraint_total (a : Reduced J' m f) (x : Point G) :
    Defined (Constraint u Q₁ m f) x := by
  obtain ⟨z,k⟩ := a.2.1 x
  let s := power (u.put z) m * rep H f x
  refine ⟨Q₁.val s,s,rfl,?_,(Cong.shift _ _ _).symm⟩
  unfold s
  rw [u.out.times,u.out.pow,u.back,k,inv_mul_cancel_right]
  exact Cong.refl _ _

theorem constraint_extends (h : Abelian H) (d : m ∣ n) (a : Reduced J' m f) :
    Stitch.Below (Matches J' Q₁) (Constraint u Q₁ m f) := by
  obtain ⟨_,q,_⟩ := Residue.quotient h m
  let t := lower a q
  rintro x _ ⟨_,s,k,l,rfl⟩
  refine ⟨s,rfl,l,?_⟩
  have v := Cong.map t (Cong.down d l)
  obtain ⟨z,r⟩ := v
  rw [Basic.exponent q] at r
  have e := mul_inv_eq_one.mp r.symm
  exact (Cong.iff q).mpr (e.trans ((Cong.iff q).mp (a.2.2 _ k)))

end Envelope
end Interval
end IU1636.Relative
