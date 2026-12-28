import AdicWordLattice1636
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
namespace AdicWord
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
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}

structure Graph (L : Rational.Line V) (s : Assignment P P₁) where
  T : Lattice L P
  g : Abelian G
  l : Law P₁
  eval : Arrow T.int.H G
  regular : Regular T.n P₁ eval.val
  mark : ∀ i, V.mem i I → eval.val (T.int.atom i T.Z.gen) = s.val i
  U : Twist (null T.rat.H G)
  R : Presentation V U.H.carrier
  law : Normalized.Product V T.rat.H G T.m P₁ U R

theorem graph (L : Rational.Line V) (s : Assignment P P₁) (g : Abelian G) (l : Law P₁) :
    Nonempty (Graph L s) := by
  obtain ⟨T⟩ := lattice L P
  obtain ⟨e,m,k⟩ := evaluate T.Z T.int T.low s g l
  obtain ⟨U⟩ := Heisenberg.twist (null T.rat.H G) g
  obtain ⟨R,r⟩ := Normalized.product U T.rationals l
  exact ⟨⟨T,g,l,e,fun a b => m a b,k,U,R,r⟩⟩

namespace Graph
variable {s : Assignment P P₁} (D : Graph L' s)
abbrev joint : Arrow D.T.int.H D.U.H := both D.U D.T.inc D.eval
def line := D.joint.image (whole D.T.int.H)
def valid := span D.line

theorem swap : Abelian D.U.H := Heisenberg.swap _ D.T.rat.abelian D.g
theorem lines : Cyclic.Group D.line := D.joint.subgroup (all_group _)
theorem subgroup : Cyclic.Group D.valid := span_group D.swap D.lines

def cut (x : Point D.U.H) := D.T.cut ((Heisenberg.row D.U).val x)

theorem cutD : Internal D.cut := fun t => D.T.df ((Heisenberg.row D.U).df t)
theorem back (x : Point D.T.int.H) : D.cut (D.joint.val x) = x := by
  change D.T.cut ((Heisenberg.row D.U).val (D.U.pair (D.T.inc.val x) _)) = _
  rw [Heisenberg.row_eq,D.T.back]

theorem in_line (x : Point D.U.H) : D.line x ↔ D.joint.val (D.cut x) = x := by
  constructor
  · rintro ⟨z,_,rfl⟩
    rw [D.back]
  exact fun t => ⟨_,True.intro,t⟩

theorem joint_plot : Regular D.T.n D.R D.joint.val :=
  fun a t => D.law.merge a (D.T.regular a t) (D.regular a t)

theorem cut_plot : Regular D.R D.T.n D.cut :=
  fun a t => D.T.measurable a (D.law.fst a t)
end Graph

end AdicWord
end Interval
end IU1636.Relative
