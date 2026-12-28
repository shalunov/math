import ResidueSeparated1636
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
namespace Residue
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
variable {B' : Box G} {E' : Box D} {R : Presentation V D.carrier}
variable {w : Bilinear G G D} {V₁ V₂ : GroupCode V} {W : Bilinear V₁ V₂ E'.H}

def Embeds (w : Bilinear G G D) :=
  ∀ (H K L : GroupCode V), Abelian H → Abelian K → Abelian L →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    V.AtMost L.carrier (V.power V.omega) → Separated L →
    ∀ v : Bilinear H K L, ∃ (p : Arrow H G) (q : Arrow K G) (r : Arrow L D),
      Function.Injective p.val ∧ Function.Injective q.val ∧ Function.Injective r.val ∧
        ∀ x y, w.val (p.val x) (q.val y) = r.val (v.val x y)

theorem standard (d : Displays V) :
    ∃ (G D : GroupCode V) (P : Presentation V G.carrier) (R : Presentation V D.carrier)
        (w : Bilinear G G D),
      Abelian G ∧ Abelian D ∧ Law P ∧ Law R ∧ Separated D ∧ w.Borel P P R ∧ Universal w ∧ Embeds w := by
  obtain ⟨D,R,a,_,l,u⟩ := Palette.divisible_output V
  obtain ⟨E⟩ := box a
  obtain ⟨G,P,w,g,k,t,r⟩ := host d a l E
  refine ⟨_,_,_,_,w,g,E.swap,k,E.law l,E.separated,t,r,?_⟩
  intro H K L i j h b c f e v
  obtain ⟨z,m⟩ := (separated_iff E h f u).mp e
  obtain ⟨p,q,x,y,n⟩ := r _ _ i j b c (post v z)
  exact ⟨_,_,_,x,y,m,n⟩

def Presented (V : ZFCModel.{0}) :=
  ∃ (G D : GroupCode V) (P : Presentation V G.carrier) (R : Presentation V D.carrier)
      (w : Bilinear G G D),
    Abelian G ∧ Abelian D ∧ Law P ∧ Law R ∧ Separated D ∧ w.Borel P P R ∧ Universal w ∧ Embeds w

theorem realized (s : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Heisenberg.Combined M.toSets ∧
      Presented M ∧ ∃ (G : GroupCode M) (P : Presentation M G.carrier) (w : Bilinear G G G),
        Abelian G ∧ Separated G ∧ Law P ∧ w.Borel P P P ∧ Complete w := by
  obtain ⟨M,n,a⟩ := Heisenberg.realized s
  have d := (Charts.core a.1.1.1).2.2.2
  obtain ⟨G,P,w,g,h,l,t,r,_⟩ := closed d
  exact ⟨M,n,a,standard d,_,_,w,g,h,l,t,r⟩

theorem from_consistency (a : IU1634.Syntax.Con IU1634.Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Heisenberg.Combined M.toSets ∧
      Presented M ∧ ∃ (G : GroupCode M) (P : Presentation M G.carrier) (w : Bilinear G G G),
        Abelian G ∧ Separated G ∧ Law P ∧ w.Borel P P P ∧ Complete w :=
  realized (named_stages a)

end Residue
end Interval
end IU1636.Relative
