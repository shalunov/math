import RationalDescent1636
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
namespace Rational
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
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}

def Embeds (w : Bilinear G G D) :=
  ∀ H K L : GroupCode V, Abelian H → Abelian K → Abelian L → Clear H → Clear K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    V.AtMost L.carrier (V.power V.omega) →
    ∀ v : Bilinear H K L, ∃ (p : Arrow H G) (q : Arrow K G) (r : Arrow L D),
      Function.Injective p.val ∧ Function.Injective q.val ∧ Function.Injective r.val ∧
        ∀ x y, w.val (p.val x) (q.val y) = r.val (v.val x y)

def Presented (V : ZFCModel.{0}) :=
  ∃ (G D : GroupCode V) (P : Presentation V G.carrier) (R : Presentation V D.carrier)
      (w : Bilinear G G D) (t : Bilinear G G G),
    Abelian G ∧ Clear G ∧ Divisible G ∧ Abelian D ∧ Divisible D ∧ Law P ∧ Law R ∧
    w.Borel P P R ∧ Universal w ∧ Embeds w ∧ t.Borel P P P ∧ Universal t

theorem presented (d : Displays V) : Presented V := by
  obtain ⟨D,R,a,v,l,u⟩ := Palette.divisible_output V
  obtain ⟨G,P,t,g,c,k,h,b,y,f⟩ := closed d
  obtain ⟨w,m,r⟩ := f D R a v l
  refine ⟨_,_,P,R,w,t,g,c,k,a,v,h,l,m,r,?_,b,y⟩
  intro H K L i j h e z c f y x
  obtain ⟨_,p,n⟩ := u L h y
  obtain ⟨q,s,qi,si,o⟩ := r _ _ i j e z c f (Residue.post x (Arrow.ofMap p))
  exact ⟨q,s,Arrow.ofMap p,qi,si,
    fun _ _ t => Point.ext (n _ _ (Point.mem _) (Point.mem _) (congrArg Point.v t)),o⟩

theorem from_consistency (a : IU1634.Syntax.Con IU1634.Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Heisenberg.Combined M.toSets ∧
      Presented M ∧ TorsionPairs.Presented M ∧ Residue.Presented M := by
  obtain ⟨M,n,b,h,u⟩ := TorsionPairs.from_consistency a
  exact ⟨M,n,b,presented (Charts.core b.1.1.1).2.2.2,h,u⟩
end Rational
end Interval
end IU1636.Relative
