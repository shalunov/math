import OneCircleMixed1636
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
namespace OneCircle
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
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
variable {L : Dual G H}
variable {B : Sparse.Sum G I} {F₁ : Sparse.Sum D I} {E : Entries G D}
  {Y₁ : Dual G B.H} {O₁ : Fold.Operator F₁}
variable {P₀ : Presentation V I} {Q₀ : Presentation V B.H.carrier}
  {R₀ : Presentation V F₁.H.carrier} {U₀ : Presentation V Y₁.H.carrier}

def Embeds (L : Host p') :=
  ∀ G H T : GroupCode V, Abelian G → Abelian H → Abelian T →
    V.AtMost G.carrier (V.power V.omega) → V.AtMost H.carrier (V.power V.omega) →
    V.AtMost T.carrier (V.power V.omega) → ∀ w : Bilinear G H T, Quiet w →
      ∃ (p : Arrow G L.X) (q : Arrow H L.Y) (r : Arrow T D),
        Function.Injective p.val ∧ Function.Injective q.val ∧ Function.Injective r.val ∧
        ∀ x y, L.t.val (p.val x) (q.val y) = r.val (w.val x y)

def Presented (V : ZFCModel.{0}) :=
  ∃ (D : GroupCode V) (R : Presentation V D.carrier) (L : Host R),
    Abelian D ∧ Divisible D ∧ Law R ∧ Off L ∧ Embeds L

theorem presented (u : Displays V) : Presented V := by
  obtain ⟨D,R,d,v,l,e⟩ := Palette.divisible_output V
  obtain ⟨M,t⟩ := mixed u d v l
  refine ⟨_,R,M,d,v,l,t,?_⟩
  intro G H T g h a m n i w b
  obtain ⟨_,f,j⟩ := e T a i
  let r := Arrow.ofMap f
  obtain ⟨p,q,x,y,z⟩ := t _ _ g h m n (Residue.post w r)
    (fun x y l k => (congrArg r.val (b x y l k)).trans r.one)
  exact ⟨p,q,r,x,y,fun _ _ s => Point.ext (j _ _ (Point.mem _) (Point.mem _) (congrArg Point.v s)),z⟩

theorem from_consistency (a : IU1634.Syntax.Con IU1634.Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Heisenberg.Combined M.toSets ∧
      Presented M ∧ Rational.Presented M ∧ TorsionPairs.Presented M ∧ Residue.Presented M := by
  obtain ⟨M,n,b,h⟩ := Rational.from_consistency a
  exact ⟨M,n,b,presented (Charts.core b.1.1.1).2.2.2,h⟩
end OneCircle
end Interval
end IU1636.Relative
