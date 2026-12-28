import ClosureCorrection1636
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

theorem roots (s : Split P₁) (c : Character.Factors V) (m : Splice.Package V)
    (x : Supplies P₁ c.R) (y : Supplies P₁ c.Q) (u : Supplies P₁ c.P) (z : Supplies P₁ m.P)
    (d : Abelian D) (l : Law R) (v : BorelFunctions.Roots R) : Renders P₁ R := by
  obtain ⟨t,b,h⟩ := m.correct D R d l v
  obtain ⟨a,r,f⟩ := move z z b
  obtain ⟨w,p,q⟩ := off s c x y u d v.div l
  obtain ⟨o,g,k⟩ := blend s d l r p
  refine ⟨o,g,?_⟩
  intro X Y A B L N c
  obtain ⟨α,β,e⟩ := h X Y A B L N c
  let v := Truncation.pull t α β
  exact k X Y c v (f X Y _ ⟨α,β,fun _ _ => rfl⟩)
    (q X Y A B L N _ (fun x y i j => mul_inv_eq_one.mpr (e x y i j).symm))

structure Layer (V : ZFCModel.{0}) where
  H : GroupCode V
  P : Presentation V H.carrier
  comm : Abelian H
  law : Law P
  expands : Expands P

theorem grow (A : Layer V) (g : Abelian G) (l : Law P₁)
    (b : ∀ (X : GroupCode V) (P : Presentation V X.carrier), Split P →
      Supplies P A.P → Supplies P P₁ → Renders P P₁) :
    ∃ B : Layer V, Supplies B.P A.P ∧ Supplies B.P P₁ := by
  obtain ⟨T⟩ := Heisenberg.twist (null A.H G) g
  obtain ⟨P,h⟩ := Normalized.product T A.law l
  exact ⟨⟨_,P,Heisenberg.swap T A.comm g,h.law,attach h A.expands b⟩,fst h,snd h⟩

theorem supplement (A : Layer V) (g : Abelian G) (l : Law P₁) (b : Character.Closed P₁) :
    ∃ B : Layer V, Supplies B.P A.P ∧ Supplies B.P P₁ :=
  grow A g l (fun X P s _ => closed b X P s)

end Closure
end Interval
end IU1636.Relative
