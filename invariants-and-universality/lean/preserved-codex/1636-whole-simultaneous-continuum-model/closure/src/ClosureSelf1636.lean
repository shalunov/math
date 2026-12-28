import ClosureParallel1636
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
namespace Closure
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
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
variable {C : Cube G V.omega} {i' j' : V.N}

theorem padding (s : Split P₁) (h : Receives G) (p : Arrow H G) (a : Abelian H)
    (b : V.AtMost H.carrier (V.power V.omega)) :
    ∃ q : Arrow H G, Function.Injective q.val ∧ ∀ x, s.left.val (q.val x) = p.val x := by
  obtain ⟨i,k⟩ := h H a b
  obtain ⟨q,e⟩ := s.merge H p i
  exact ⟨q,fun x y t => k (by rw [←(e x).2,←(e y).2,t]),fun x => (e x).1⟩

theorem injective (s : Split P₁) (h : Receives G) (k : Renders P₁ R) :
    ∃ p : Bilinear G G D, p.Borel P₁ P₁ R ∧ Guest.Represents p := by
  obtain ⟨w,b,u⟩ := k
  refine ⟨Truncation.pull w s.left s.left,fun a x y => b a (s.first a x) (s.first a y),?_⟩
  intro X Y x y i j z
  obtain ⟨p,q,e⟩ := u X Y x y i j z
  obtain ⟨f,a,t⟩ := padding s h p x i
  obtain ⟨g,l,r⟩ := padding s h q y j
  exact ⟨f,g,a,l,fun α β => by simp only [Truncation.pull,t,r,e]⟩

structure Self (V : ZFCModel.{0}) where
  H : GroupCode V
  P : Presentation V H.carrier
  comm : Abelian H
  law : Law P
  accepts : Receives H
  t : Bilinear H H H
  borel : t.Borel P P P
  exact_val : Guest.Represents t

theorem complete (d : Displays V) : Nonempty (Self V) := by
  obtain ⟨L,u⟩ := large d
  obtain ⟨C⟩ := cube L.comm V.omega
  obtain ⟨s⟩ := slots V
  obtain ⟨a⟩ := split C s L.P
  have i := supplies C L.P
  obtain ⟨w,b,h⟩ := L.expands C.H _ a i
  have e : Receives C.H := by
    obtain ⟨f,g,_,r⟩ := i
    intro X x y
    obtain ⟨p,k⟩ := u X x y
    exact ⟨compose p g,(Function.LeftInverse.injective (f:=g.val) (g:=f.val) r).comp k⟩
  obtain ⟨p,l,r⟩ := injective a e (R:=chart C L.P)
    ⟨parallel C s w,measurable C s w b,represents C s w h⟩
  exact ⟨⟨C.H,_,C.swap,Palette.array_law C (V.refl_bound _) L.law,e,p,l,r⟩⟩

end Closure
end Interval
end IU1636.Relative
