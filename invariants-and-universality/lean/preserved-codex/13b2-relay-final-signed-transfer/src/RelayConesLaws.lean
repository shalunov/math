import RelayConesRegularCuts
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

noncomputable def highLaws : List Formula :=
  [codeOf (P := assignmentBank) assignment_code,codeOf start_code,codeOf shelves_code,
    codeOf necessities_code,codeOf ciFiniteSets,codeOf ciAbove,codeOf ciNumbered,codeOf ciNumberedRows]

theorem HighEnough.strong (h : HighEnough V H) :
    ∀ θ ∈ highLaws, Sat V H (basePoint V) θ := by
  have a := h.algebra
  have s := h.subsets
  have m := h.images
  have o := h.omega
  have v := h.at (n := 4) (by decide)
  intro θ l
  simp only [highLaws,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.port (J := assignmentBank) assignment_code (bank_ambient a s v)
  · exact h.port start_code (start_ambient a s v)
  · exact h.port shelves_code (shelves_ambient a s h.tower)
  · exact h.port necessities_code
      ⟨ambient_choices a s m o,ambient_sections a s,ambient_placement a s m⟩
  · apply h.port ciFiniteSets
    intro X j
    obtain ⟨_,i,z⟩ := ambient_families a s m o j
    exact ⟨_,i,fun _ l => (z _).trans (and_congr Iff.rfl (ambient_finite a s o l).symm)⟩
  · exact h.port ciAbove h.above
  · exact h.port ciNumbered (ambient_numbered a s m o)
  exact h.port ciNumberedRows (ambient_numbered_rows a s m o)

noncomputable def strongLaws (l : List Formula) := highLaws ++ basicLaws l

noncomputable def belowLaws (l : List Formula) :=
  localLaw (strongLaws l) :: basicLaws l

theorem belowLaws.true_in (l : List Formula) : acceptedLaws (belowLaws l) := by
  intro V s θ i
  rcases List.mem_cons.mp i with rfl|k
  · apply localLaw.full
    intro x
    obtain ⟨H,w,h⟩ := high_enough V x
    refine ⟨_,w,h.omega,h.algebra.trans,h.reals,?_⟩
    intro φ m
    exact (List.mem_append.mp m).elim (h.strong _) (h.laws l _)
  exact basicLaws.true_in l _ _ _ k

end IU13B2.Dyadic.InternalTree.Loom
