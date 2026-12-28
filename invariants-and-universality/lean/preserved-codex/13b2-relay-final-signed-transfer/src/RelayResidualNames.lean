import RelayResidualRecover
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

theorem image_visible {K' : ZFCModel.{0}} {u : Inclusion V K'} (j : Inclusion K' E)
    (t : ∀ x, j.j (u.j x) = e.j x) {B : E.obj} (v : Visible e B G) :
    Visible j B (imageFilter u G) := by
  intro x
  rw [v]
  constructor
  · rintro ⟨p,k,rfl⟩
    exact ⟨_,(image_entry u G p).mpr k,t p⟩
  rintro ⟨_,⟨p,k,rfl⟩,rfl⟩
  exact ⟨p,k,(t p).symm⟩

theorem residual_names {O' : IU11121.Forcing.Order V.toSets}
    (M : Presentation O) (g : Generic O G)
    (N : Presentation O') (h : Generic O' (segment V G Q))
    {R' : IU11121.Forcing.Order (extension N h).toSets} (R : Presentation R')
    (b : Generic R' (imageFilter (checkInclusion N h) G)) :
    let K := extension N h
    let J := extension R b
    let E := extension M g
    let u := checkInclusion N h
    let v := checkInclusion M g
    let l := checkInclusion R b
    ∃ j : Inclusion K E, ∃ i : Inclusion J E, Function.Surjective i.j ∧
      (∀ x, j.j (u.j x) = v.j x) ∧ (∀ y, i.j (l.j y) = j.j y) ∧
      (∀ x, j.j (h.name x) = interpret E (j.j (filterObj N h)) (v.j x)) ∧
      (∀ y, i.j (b.name y) = interpret E (filterObj M g) (j.j y)) ∧
      i.j (filterObj R b) = filterObj M g ∧
      ∀ x, i.j (interpret J (filterObj R b) (l.j (u.j x))) = g.name x := by
  intro K J E u v l
  obtain ⟨j,t,_,r⟩ := segment_inclusion M g N h
  have a : Visible v (filterObj M g) G := filter_mem M g
  obtain ⟨i,y,k,b₀⟩ := embed_extension R b (image_visible j t a)
  have d (x) : i.j (interpret J (filterObj R b) (l.j (u.j x))) = g.name x := by
    exact (interpret_lift i _ _).trans ((congrArg₂ (interpret E) b₀ ((k _).trans (t _))).trans (interpret_name M g _))
  refine ⟨j,i,?_,t,k,r,y,b₀,d⟩
  intro z
  obtain ⟨x,rfl⟩ := as_name g z
  exact ⟨_,d x⟩

end IU13B2.Dyadic.InternalTree.Loom
