import RelayPickMove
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


theorem boundedRows.on_segment (w : boundedRows V B Y N) (eq : segment V G Y = segment V I Y) :
    projectedHit V N G = projectedHit V N I := by
  rw [← w.cut G,eq,w.cut]

theorem fullRequest.local (r : fullRequest V Ω U B R Z S j A C₀ N K F G)
    (it : Iteration V P L T D₀) (g : Generic (internalOrder it.orderOn) G)
    (t : Generic (internalOrder it.orderOn) I) (c : Cut V P j Y)
    (j₀ : V.mem j V.omegaTwo) (s : V.sub j J) (a : quickRead V P S J)
    (e : segment V G Y = segment V I Y)
    (w : boundedRows V B Y N) (v : boundedRows V B Y K) (l : boundedRows V B Y F)
    (om : Ω = V.omega) : fullRequest V Ω U B R Z S j A C₀ N K F I := by
  subst Ω
  have x := w.on_segment e
  have y := v.on_segment e
  have z := l.on_segment e
  obtain ⟨⟨b,h⟩,d⟩ := r
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold current agenda followsRow at *
    rwa [← y,← z]
  · intro i m u i' q o n n₀
    rw [← y,a.short it t c j₀ s m n₀,←e,←a.short it g c j₀ s m n₀]
    exact h _ m u i' q o n n₀
  intro p p₀
  rw [←x,←y]
  exact d _ p₀

theorem fullRequest.project [Countable V.obj]
    (it : Iteration V P L T D₀) (c : Cut V P j Y)
    (j₀ : V.mem j V.omegaTwo) (s : V.sub j J) (a : quickRead V P S J)
    (w : boundedRows V B Y N) (v : boundedRows V B Y K) (l : boundedRows V B Y F)
    (p₀ : V.mem p P) (e : Bank13B2.Prefix V p j q)
    (r : necessary V P L p (fullRequest V V.omega U B R Z S j A C₀ N K F)) :
    necessary V P L q (fullRequest V V.omega U B R Z S j A C₀ N K F) := by
  intro o I g k
  have t : Generic (internalOrder it.orderOn) I := g
  obtain ⟨G,h,z,m⟩ := lift_given it j₀ c (segment_generic it j₀ c t) p₀ e
    ⟨k,(c _).mpr ⟨g.valid _ k,prefix_early e⟩⟩
  exact (r _ _ h m).local it h t c j₀ s a z w v l rfl

end IU13B2.Dyadic.InternalTree.Loom
