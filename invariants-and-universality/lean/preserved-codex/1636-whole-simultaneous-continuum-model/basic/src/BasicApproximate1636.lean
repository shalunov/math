import BasicProjective1636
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
namespace Basic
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

theorem approximate (g : Abelian G) (h : Abelian H) (u : 0 < n) (e : Exponent H n)
    (f : Formula R) (b : Plane R) (a : ∀ x, Defined R x) :
    ∃ p : Arrow G H, (∀ x, Tor x → p.val x = 1) ∧
      ∀ x, ∃ t y, Tor t ∧ x=t*y ∧ R y (p.val x) := by
  obtain ⟨D,q,d,_,c⟩ := Rational.quotient g
  obtain ⟨W,r,w,_,_⟩ := Residue.quotient d n
  let s := Summands.compose q.toArrow r.toArrow
  let S x y := ∃ z, s.val z = x ∧ R z y
  have k : Formula S := by
    intro _ _ _ _ x y
    apply IU16410.DP.exG
    exact (IU16410.DP.eqG (s.df (DG.read (DF.here _))) x.up).both
      (f (DG.read (DF.here _)) y.up)
  have l : Plane S := by
    refine ⟨⟨1,s.one,b.1⟩,?_,?_⟩
    · rintro _ y _ t ⟨x,rfl,i⟩ ⟨z,rfl,j⟩
      exact ⟨x*z,s.times _ _,b.2.1 _ _ _ _ i j⟩
    rintro _ _ ⟨x,rfl,i⟩
    exact ⟨x⁻¹,s.inverse x,b.2.2 _ _ i⟩
  have j (x) : Defined S x := by
    obtain ⟨y,rfl⟩ := r.onto x
    obtain ⟨i,rfl⟩ := q.onto y
    obtain ⟨z,o⟩ := a i
    exact ⟨z,i,rfl,o⟩
  obtain ⟨p,t⟩ := projective r d c u w h k l j e
  refine ⟨Summands.compose s p,?_,?_⟩
  · intro x i
    change p.val (r.val (q.val x)) = 1
    rw [(q.kernel x).mpr i,r.toArrow.one,p.one]
  intro x
  obtain ⟨y,o,z⟩ := t (s.val x)
  have m := (r.eq_iff (q.val x) (q.val y)).mp o.symm
  obtain ⟨w,l⟩ := m
  obtain ⟨v,rfl⟩ := q.onto w
  have i : Tor (x*(power v n * y)⁻¹) := by
    apply (q.eq_iff x _).mp
    rw [q.times,q.toArrow.pow,l,inv_mul_cancel_right]
  obtain ⟨j,k⟩ := a v
  have r := b.pow f k n
  rw [e] at r
  exact ⟨_,_,i,(inv_mul_cancel_right _ _).symm,by simpa only [Summands.compose,one_mul] using b.2.1 _ _ _ _ r z⟩

theorem lift_zero (g : Abelian G) (h : Abelian H) (u : 0 < n) (e : Exponent H n)
    (f : Formula R) (b : Plane R) (a : ∀ x, Defined R x) (d : ∀ x, Tor x → R x 1) :
    ∃ p : Arrow G H, (∀ x, Tor x → p.val x = 1) ∧ ∀ x, R x (p.val x) := by
  obtain ⟨p,r,k⟩ := approximate g h u e f b a
  refine ⟨p,r,?_⟩
  intro x
  obtain ⟨t,y,j,o,l⟩ := k x
  have w := b.2.1 _ _ _ _ (d t j) l
  rwa [one_mul,←o] at w
end Basic
end Interval
end IU1636.Relative
