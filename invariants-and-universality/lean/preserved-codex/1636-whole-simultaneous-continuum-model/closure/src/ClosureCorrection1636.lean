import ClosureBlend1636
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

open OneCircle (Image diff Quiet correct)

theorem off (s : Split P₁) (c : Character.Factors V)
    (x : Supplies P₁ c.R) (y : Supplies P₁ c.Q) (u : Supplies P₁ c.P)
    (d : Abelian D) (v : Divisible D) (l : Law R) :
    ∃ m : Bilinear G G D, m.Borel P₁ P₁ R ∧
      ∀ X Y : GroupCode V, Abelian X → Abelian Y →
        V.AtMost X.carrier (V.power V.omega) → V.AtMost Y.carrier (V.power V.omega) →
        ∀ w : Bilinear X Y D, Quiet w → Image w m := by
  obtain ⟨t,tb,h⟩ := c.read D R d v l
  obtain ⟨z,zb,k⟩ := c.ratio D R d v l
  obtain ⟨a,r,f⟩ := move u y tb
  obtain ⟨b,q,g⟩ := move y u (t:=Rational.flip t) (R:=R) (fun j x y => tb j y x)
  obtain ⟨o,p,e⟩ := move x x zb
  obtain ⟨n,nb,i⟩ := blend s d l q p
  obtain ⟨m,mb,j⟩ := blend s d l r nb
  refine ⟨m,mb,?_⟩
  intro X Y A B L N w h₀
  obtain ⟨α,β,first,_⟩ := correct c.s c.root.div h A B L N w h₀
  let t₁ := Truncation.pull t α β
  let w₁ := diff d w t₁
  apply j X Y w t₁ (f X Y _ ⟨α,β,fun _ _ => rfl⟩)
  have cleared (x y) (b : Tor x) : w₁.val x y = 1 :=
    mul_inv_eq_one.mpr (first x y b).symm
  obtain ⟨γ,δ,last,kills⟩ := correct c.s c.root.div h B A N L (Rational.flip w₁)
    (fun _ _ _ t => cleared _ _ t)
  let t₂ := Rational.flip (Truncation.pull t γ δ)
  apply i X Y w₁ t₂ (g X Y _ ⟨δ,γ,fun _ _ => rfl⟩)
  have zero : Rational.Vanishes (diff d w₁ t₂) := by
    rintro x y (b|b)
    · change w₁.val x y * (t.val (γ.val y) (δ.val x))⁻¹ = _
      rw [cleared _ _ b,kills _ b,show t.val (γ.val y) 1 = 1 from (Residue.right t _).one,
        inv_one,one_mul]
    exact mul_inv_eq_one.mpr (last y x b).symm
  obtain ⟨p,q,_,_,o⟩ := Rational.final_part k A B L N _ zero
  exact e X Y _ ⟨p,q,o⟩

end Closure
end Interval
end IU1636.Relative
