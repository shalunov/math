import ShuttleHullSigns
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

theorem fixed_hull_name (M : Presentation O) (Q₀ R₀ A B : V.obj)
    (h : V.Map k (C V) D) :
    ∃ τ, (∀ i, V.mem i τ → ∃ x p, i = V.ordered x p) ∧
      ∀ {G}, ∀ g : Generic O G, ∀ t,
        onHull V A Q₀ R₀ B k G (checkInclusion M g) t →
        onHull V A Q₀ R₀ B k G (checkInclusion M g) (g.name τ) := by
  obtain ⟨f,r⟩ := restrict_tests h A
  obtain ⟨N,a⟩ := signed_name M Q₀ R₀ B f D True
  obtain ⟨U,b⟩ := signed_name M Q₀ R₀ B f D False
  obtain ⟨o,w⟩ := labels_total V M.carrier V.omega
  obtain ⟨τ,y,z⟩ := choice_signs M N U o
  refine ⟨τ,y,?_⟩
  intro G g t
  let E := extension M g
  have eq : E.omega = g.name o := (checkInclusion M g).natural.symm.trans (check_eq M g w)
  have q (t : E.obj) : onHull V A Q₀ R₀ B k G (checkInclusion M g) t ↔
      bothSigns E (g.name N) (g.name U) t (g.name o) := by
    refine (hull_signs h r _ _).trans ((and_congr Iff.rfl (and_congr
      (read_sign M g True (a g) _) (read_sign M g False (b g) _))).trans ?_)
    unfold bothSigns
    rw [←eq]
    exact and_congr (E.laws.power_spec _ _) (and_congr
      (forall_congr' fun _ => imp_congr_right fun _ => iff_of_eq (iff_true _))
      (forall_congr' fun _ => imp_congr_right fun _ => iff_of_eq (iff_false _)))
  exact fun v => (q _).mpr (z g _ ((q _).mp v))

end IU13B2.Dyadic.InternalTree.Loom
