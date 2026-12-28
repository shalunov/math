import AdicFormsAlong1636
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
namespace AdicForms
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
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
  {L : Completion F P₁} {M : Completion F P₂} {N : Completion F R}
  {v : Bilinear G H N.H} {x₁ x₂ : Point L.H} {y₁ y₂ : Point M.H}

theorem factor (L : Completion F P₁) (M : Completion F P₂) (N : Completion F R)
    (g : Abelian G) (h : Abelian H) (d : Abelian D)
    (w : Bilinear G H N.H)
    {X Y A B : GroupCode V} (b : Bilinear X Y N.H)
    (u : Envelope.Tower X A F) (v : Envelope.Tower Y B F)
    (p : Arrow A G) (q : Arrow B H)
    (a : ∀ x y, w.val (p.val x) (q.val y) = b.val (u.out.val x) (v.out.val y)) :
    ∃ (s : Arrow X L.H) (t : Arrow Y M.H), ∀ x y,
      (extend L M N w d).val (s.val x) (t.val y) = b.val x y := by
  obtain ⟨s,i⟩ := exists_along L u p g
  obtain ⟨t,j⟩ := exists_along M v q h
  refine ⟨s,t,?_⟩
  intro x y
  apply N.ext
  intro n
  have e := preserve w N.swap (i x n) (j y n)
  rw [a] at e
  have l := Cong.trans N.swap e (preserve b N.swap (u.back x n).symm (v.back y n).symm)
  exact Cong.trans d (reduced L M N w d (s.val x) (t.val y) n)
    (carry (L:=N) d l)

def Represents (w : Bilinear G G D) :=
  ∀ X Y : GroupCode V, Abelian X → Abelian Y →
    V.AtMost X.carrier (V.power V.omega) → V.AtMost Y.carrier (V.power V.omega) →
    ∀ b : Bilinear X Y D, ∃ (s : Arrow X G) (t : Arrow Y G),
      ∀ x y, w.val (s.val x) (t.val y) = b.val x y

theorem universal (L : Completion F P₁) (N : Completion F R) (g : Abelian G) (d : Abelian D)
    (w : Bilinear G G N.H) (a : Abelian H) (s : ∀ X : GroupCode V, Abelian X → Envelope.Rich X H)
    (c : Palette.Complete H H w) : Represents (extend L L N w d) := by
  intro X Y x y i j b
  obtain ⟨B⟩ := direct_sum a (V.power V.omega)
  obtain ⟨r⟩ := Envelope.section_of_sum B x (s X x) i
  obtain ⟨k⟩ := Envelope.section_of_sum B y (s Y y) j
  obtain ⟨u⟩ := Envelope.tower x B.abelian F r
  obtain ⟨v⟩ := Envelope.tower y B.abelian F k
  obtain ⟨p,q,_,_,e⟩ := c _ (V.refl_bound _) B B
    (Palette.pull (B':=B) (C':=B) b u.out v.out)
  exact factor L L N g g d w b u v p q e

end AdicForms
end Interval
end IU1636.Relative
