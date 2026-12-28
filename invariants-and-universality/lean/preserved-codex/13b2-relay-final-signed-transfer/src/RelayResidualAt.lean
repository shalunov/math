import RelayOffsetCarry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem residual_slice (it : Iteration V P L T D₀)
    (c : Cut V P a Q) (d : Cut V P i R) (a₀ : V.sub a i) :
    ∃ T', Iteration V R L T' D₀ ∧ Cut V R a Q := by
  obtain ⟨T',t⟩ := truncation it d
  refine ⟨T',t,?_⟩
  intro p
  refine ⟨fun h => ⟨cut_inside c d a₀ p h,((c _).mp h).2⟩,fun h =>
    (c _).mpr ⟨((d _).mp h.1).1,h.2⟩⟩

theorem residual_slice_names (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo)
    (c : Cut V P a Q) (d : Cut V P i R) (a₀ : V.sub a i)
    (N : Presentation (internalOrder (cut_order it.orderOn c)))
    (h : Generic (internalOrder (cut_order it.orderOn c)) I)
    (M : Presentation (internalOrder (cut_order it.orderOn d)))
    (g : Generic (internalOrder (cut_order it.orderOn d)) G)
    (p : segment V G Q = I) {X : (extension N h).obj}
    (w : Residual V R a I (checkInclusion N h) X) :
    let u := checkInclusion N h
    let E := extension M g
    let O := w.orderOn (cut_order it.orderOn d)
    let B := Cross.graph O
    ∃ b : Generic (internalOrder O) (imageFilter u G),
      ∃ l : Inclusion (extension B b) E, Function.Surjective l.j ∧
      l.j (filterObj B b) = filterObj M g ∧
      (∀ x, l.j (b.name (u.j x)) = g.name x) ∧
      (∀ x, l.j ((checkInclusion B b).j (u.j x)) = (checkInclusion M g).j x) := by
  subst I
  intro u E O B
  obtain ⟨_,t,z⟩ := residual_slice it c d a₀
  have b : Generic (internalOrder O) (imageFilter u G) := residual_generic t j z N g h w
  obtain ⟨_,l,s,e,k,_,r,m,_⟩ := residual_names M g N h B b
  refine ⟨b,l,s,m,fun x => ?_,fun x => (k _).trans (e x)⟩
  exact (r _).trans ((congrArg (interpret E (filterObj M g)) (e x)).trans (interpret_name M g x))

end IU13B2.Dyadic.InternalTree.Loom
