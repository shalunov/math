import RiseNoCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

theorem omega_one (sys : System V P L T D₀ φ₀ ψ₀)
    (j : V.mem J V.omegaTwo ∨ J = V.omegaTwo) (k : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) :
    (checkInclusion M g).j V.omegaOne = (extension M g).omegaOne := by
  let e := checkInclusion M g
  let E := extension M g
  have o := ordinal_up e V.laws.omegaOne_spec.1.1
  have t := E.laws.omegaOne_spec
  rcases ord_compare o t.1.1 with u|l
  · rcases ord_compare t.1.1 o with s|h
    · exact E.laws.ext _ _ fun _ => ⟨s _,u _⟩
    obtain ⟨a,i,v⟩ := (e.members _ _).mp h
    have c := FirstTrace.lift_count e (below_one i)
    rw [v] at c
    exact (smaller t.1 t.2.1 c).elim
  exact (smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
    (reflect_count sys j k M g (below_one l))).elim

theorem full_omega_one (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G) :
    (checkInclusion M g).j V.omegaOne = (extension M g).omegaOne :=
  omega_one sys (.inr rfl) (whole sys.iter) M g

end IU13B2.Dyadic.InternalTree.Rise
