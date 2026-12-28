import AdicFormsExtension1636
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

variable (L : Completion F P₁) (T : Envelope.Tower H D F) (p : Arrow D G)

def seq (x : Point H) (i : V.N) := p.val (T.val x i)
theorem seqD (x : Point H) : SequenceD (seq T p x) :=
  fun i => p.df (T.df (DG.const _ _) i)

theorem exists_along (g : Abelian G) :
    ∃ q : Arrow H L.H, ∀ x i, Cong (F.val i) (L.val (q.val x) i) (p.val (T.val x i)) := by
  let f (x : Point H) := L.limit (seq T p x)
  have h (x i) : Cong (F.val i) (L.val (f x) i) (p.val (T.val x i)) :=
    L.reduction (seqD T p x) (fun _ => Cong.map p (T.agree x _)) i
  refine ⟨⟨f,?_,?_⟩,h⟩
  · intro _ _ α x
    exact L.limitD (φ:=fun t => seq T p (α t)) (fun _ => seqD T p _)
      (fun i => p.df (T.df x.up.up i))
  intro x y
  apply L.ext
  intro i
  have m := Cong.map p (T.times x y i)
  rw [p.times] at m
  exact Cong.trans g (h _ i) (Cong.trans g m
    (Cong.trans g (Cong.times g (h x i).symm (h y i).symm) (L.times _ _ i).symm))

end AdicForms
end Interval
end IU1636.Relative
