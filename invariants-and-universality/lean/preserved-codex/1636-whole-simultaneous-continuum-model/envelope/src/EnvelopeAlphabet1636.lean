import BasicMixed1636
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

def Rich (G H : GroupCode V) := ∀ x : Point G, ∃ y : Point H,
  ∃ q : Arrow H G, Compatible x y ∧ q.val y = x

theorem torsion_letters (A : Alphabet V) (a : All G) : Rich G A.L := by
  intro x
  obtain ⟨_,p,k⟩ := a x
  exact A.split p k

theorem letters (A : Alphabet V) (Z : Resolution.Integers V) (T : Twist (null A.L Z.G))
    (g : Abelian G) : Rich G T.H := by
  intro x
  by_cases s : Tor x
  · obtain ⟨_,p,k⟩ := s
    obtain ⟨y,q,h,e⟩ := A.split p k
    refine ⟨T.pair y 1,compose (row T) q,?_,?_⟩
    · intro n l
      apply Heisenberg.projections T
      · rw [Arrow.pow,Heisenberg.row_eq,h n l,Arrow.one]
      rw [Arrow.pow,col_eq,unit,Arrow.one]
    change q.val ((row T).val _) = _
    rw [Heisenberg.row_eq,e]
  obtain ⟨q,e⟩ := Z.choose g x
  refine ⟨T.pair 1 Z.gen,compose (col T) q,?_,?_⟩
  · intro n l
    have z : n = 0 := Classical.byContradiction fun r => s ⟨n,N.pos r,l⟩
    rw [z,start]
  change q.val ((col T).val _) = _
  rw [col_eq,e]

theorem alphabet (V : ZFCModel.{0}) :
    ∃ H : GroupCode V, Abelian H ∧ V.AtMost H.carrier V.omega ∧
      ∀ G : GroupCode V, Abelian G → Rich G H := by
  obtain ⟨A⟩ := Summands.alphabet V
  obtain ⟨Z⟩ := Resolution.integers V
  obtain ⟨T⟩ := Heisenberg.twist (null A.L Z.G) Z.swap
  refine ⟨T.H,Heisenberg.swap T A.comm Z.swap,?_,fun _ => letters A Z T⟩
  rw [T.carrier]
  exact product_low (cross_spec V _ _) (omegaInf V) A.count Z.count

end Envelope
end Interval
end IU1636.Relative
