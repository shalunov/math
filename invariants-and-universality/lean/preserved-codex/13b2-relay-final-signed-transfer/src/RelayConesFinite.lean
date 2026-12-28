import RelayConesRequirements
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

theorem StrongSection.finite_family (s : StrongSection V U H π l) (x : V.mem X H) :
    ∃ K, V.mem K H ∧ Family V X K := by
  obtain ⟨K,m,b⟩ := s.use ciFiniteSets (by simp [highLaws]) _ x
  have h := s.basic.1
  refine ⟨K,m,fun t => ?_⟩
  have i (j : V.mem t H) :=
    (b t j).trans (and_congr Iff.rfl (inside_finite h j))
  exact ⟨fun w => (i (h.transitive _ m _ w)).mp w,fun w =>
    (i (finite_inside h (fun _ k => h.transitive _ x _ (w.1 _ k)) w.2)).mpr w⟩

theorem StrongSection.columns (s : StrongSection V U H π (l.map coreCut))
    (j : ∀ φ ∈ searchRequests, φ ∈ l) : Columns V H := by
  intro side b x m i w z a n
  have u : digitRequest side ∈ l := j _ (by cases side <;> simp [searchRequests])
  apply s.accept (ciDigit side 1 2 3 4 0) u _ s.inner.omega (push b (push x (push m (V.env i))))
  exact in_push _ (in_push _ (in_push _ (fun _ => n) a) z) w

end IU13B2.Dyadic.InternalTree.Loom
