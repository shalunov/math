import ShuttleLiteral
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def localEvaluation (M : Presentation O) (A U f p τ N : V.obj) (g : Generic O G) :=
  let E := extension M g
  let j := checkInclusion M g
  let I := ownFilter V A f G
  LocalFilter V (V.app f M.carrier) (V.app f M.edges) U I ∧
  V.app f p ∈ I ∧ (∃ X, Visible j X I) ∧ ∀ X, Visible j X I →
    (∀ x, E.mem x (interpret E X (j.j (V.app f N))) ↔ E.mem x E.omega ∧ E.mem x (g.name τ)) ∧
    (E.mem (g.name τ) (C E) → interpret E X (j.j (V.app f N)) = g.name τ)

theorem local_value (M : Presentation O)
    (w : Setup M H A U f S b π τ d r v X Y Z forms) (h : V.isTrans H)
    (a : ownDense ∈ forms) (t : V.mem T A)
    (n : V.mem N A) (l : rowName V M.carrier T F N)
    (y : localLabels V (V.app f M.carrier) (V.app f T))
    (k : DigitTable M V.omega τ D) (s : Schedule V M.carrier M.edges D F u S₀) (r₀ : V.sub S₀ A)
    (p₀ : V.mem p A) (e : Serves M A b π τ d r v X Y p q)
    (g : Generic O G) (m : q ∈ G) : localEvaluation M A U f p τ N g := by
  let E := extension M g
  have z := master_hits M e.1 g m
  have c := w.collapse
  obtain ⟨i,o⟩ := own_read M g c t w.old n l y k s r₀ z
  refine ⟨(own_local c h a w.old w.edges).mpr
    (trace_filter (graph_order M) w.tests w.old (to_meets M g) z),
    (own_iff c p₀).mpr (g.weaker q m p e.2.1),i,?_⟩
  intro B j
  refine ⟨o B j,?_⟩
  intro b
  apply E.laws.ext
  intro x
  exact (o B j _).trans (and_iff_right_of_imp ((E.laws.power_spec _ _).mp b _))

end IU13B2.Dyadic.InternalTree.Loom
