import EnvelopeCongruence1636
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

def Matches (J : Partial u U') (q : Cosets.Quot (multiples H n) D)
    (x : Point G) (y : Point D) :=
  Tor x ∧ ∃ s, J.rel (u.out.val s) s ∧ Cong n x (u.out.val s) ∧ q.val s = y

theorem prescribe (g : Abelian G) (p : 0 < n) (J : Partial u U')
    (q : Cosets.Quot (multiples H n) D) : Prescription (Matches J q) := by
  have t := tor g
  refine ⟨?_,?_,?_,?_,fun _ _ h => h.1⟩
  · intro _ ctx _ _ x y
    apply DP.both (t.1 x)
    apply IU16410.DP.exG
    have s := DG.read (G:=H) (DF.here ctx)
    exact (J.formula (u.out.df s) s).both ((congD (DN.const _ _) x.up (u.out.df s)).both
      (IU16410.DP.eqG (q.df s) y.up))
  · refine ⟨⟨t.one,1,by rw [u.out.one];exact J.plane.1,
        by rw [u.out.one];exact Cong.refl _ _,q.toArrow.one⟩,?_,?_⟩
    · rintro x _ y _ ⟨a,s,e,c,rfl⟩ ⟨b,r,f,d,rfl⟩
      refine ⟨t.times a b,s*r,?_,?_,q.times s r⟩
      · rw [u.out.times]
        exact J.plane.2.1 _ _ _ _ e f
      rw [u.out.times]
      exact Cong.times g c d
    rintro x _ ⟨a,s,e,c,rfl⟩
    refine ⟨t.inv a,s⁻¹,?_,?_,q.toArrow.inverse s⟩
    · rw [u.out.inverse]
      exact J.plane.2.2 _ _ e
    rw [u.out.inverse]
    exact Cong.inverse g c
  · rintro _ ⟨_,s,e,c,rfl⟩
    obtain ⟨x,k⟩ := c.symm
    rw [inv_one,mul_one] at k
    obtain ⟨y,i,w⟩ := U'.pure x n True.intro (k.symm ▸ (J.sub _ _ e).1)
    obtain ⟨v,l⟩ := J.defined y i
    have a := J.plane.pow J.formula l n
    rw [w,k] at a
    exact (q.kernel _).mpr ⟨v,J.plane.equal J.single a e⟩
  intro x h
  obtain ⟨z,l⟩ := U'.dense n p x h
  obtain ⟨s,e⟩ := J.defined _ l
  have a := (J.sub _ _ e).2
  refine ⟨q.val s,h,s,by rw [a];exact e,?_,rfl⟩
  rw [a]
  exact ⟨z,by rw [mul_inv_rev,inv_inv,g x,mul_assoc,inv_mul_cancel,mul_one]⟩

end Envelope
end Interval
end IU1636.Relative
