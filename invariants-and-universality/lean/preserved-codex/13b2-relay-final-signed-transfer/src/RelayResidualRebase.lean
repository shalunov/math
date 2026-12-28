import RelayResidualNames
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

theorem residual_rebase (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (M : Presentation (internalOrder it.orderOn))
    (g : Generic (internalOrder it.orderOn) G)
    (N : Presentation (internalOrder (cut_order it.orderOn c)))
    (h : Generic (internalOrder (cut_order it.orderOn c)) (segment V G Q))
    (k : Inclusion (extension N h) (extension M g))
    (t : ∀ x, k.j ((checkInclusion N h).j x) = (checkInclusion M g).j x) :
    let u := checkInclusion N h
    let E := extension M g
    ∃ X, ∃ w : Residual V P a (segment V G Q) u X,
      let R := Cross.graph (w.orderOn it.orderOn)
      ∃ b : Generic (internalOrder (w.orderOn it.orderOn)) (imageFilter u G),
        let J := extension R b
        let l := checkInclusion R b
        ∃ i : Inclusion J E, Function.Surjective i.j ∧ (∀ y, i.j (l.j y) = k.j y) ∧
          (∀ y, i.j (b.name y) = interpret E (filterObj M g) (k.j y)) ∧
          i.j (filterObj R b) = filterObj M g ∧
          ∀ x, i.j (interpret J (filterObj R b) (l.j (u.j x))) = g.name x := by
  intro u E
  have v : Visible u (filterObj N h) (segment V G Q) := filter_mem N h
  obtain ⟨X,w⟩ := residual_set it j c u v ((meeting_iff _).mp h)
  let R := Cross.graph (w.orderOn it.orderOn)
  have b := residual_generic it j c N g h w
  have a' : Visible (checkInclusion M g) (filterObj M g) G := filter_mem M g
  obtain ⟨i,y,l,b₀⟩ := embed_extension R b (image_visible k t a')
  have d (x) : i.j (interpret (extension R b) (filterObj R b)
      ((checkInclusion R b).j (u.j x))) = g.name x :=
    (interpret_lift i _ _).trans ((congrArg₂ (interpret E) b₀ ((l _).trans (t _))).trans (interpret_name M g _))
  refine ⟨X,w,b,i,?_,l,y,b₀,d⟩
  intro z
  obtain ⟨x,rfl⟩ := as_name g z
  exact ⟨_,d x⟩

end IU13B2.Dyadic.InternalTree.Loom
