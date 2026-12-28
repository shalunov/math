import RelayPadCut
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

variable {r t : GraphReader V} {σ : Fin 24 → V.obj}
variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}

theorem matchedObserver.play (u : matchedObserver V J Q R X r t)
    (h : LocalFilter V Q R U (SetOf V F))
    (m : V.Map r.listing V.omega A) (l : V.sub J Z)
    (w : ∀ x n, V.mem n V.omega → V.mem x J →
      (ByWitness V t.observer F x n ↔ ByWitness V r.observer N x n))
    (p : ∀ x n, V.mem n V.omega → V.mem x Z → ¬V.mem x J → ¬ByWitness V r.observer N x n)
    (a : instantRead V t X F π z x y β) :
    instantRead V r Z N π z x y β := by
  obtain ⟨s,b,c,d,i,j,k,o,f,g⟩ := a
  have b₀ := (u.tosameMachine.board (x := s) (b := b) (v := c) (w := d) (C₀ := C V)).mp ⟨k,o⟩
  rw [u.tags] at f
  exact ⟨s,b,c,d,i,u.tape h j m l w p,b₀.1,b₀.2,f,g⟩

def sameInputs (N' : Presentation O) (g₀ : Generic O G) (J : V.obj)
    (r t : GraphReader V) (F : (extension N' g₀).obj) :=
  let e := checkInclusion N' g₀
  let E := extension N' g₀
  ∀ x n, V.mem n V.omega → V.mem x J →
    (ByWitness E (e.j t.observer) F (e.j x) (e.j n) ↔
      ByWitness E (e.j r.observer) (filterObj N' g₀) (e.j x) (e.j n))

theorem matchedObserver.actual (a : matchedObserver V J B R X r t)
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (g₀ : Generic (internalOrder (cut_order sys.iter.orderOn c₀)) G) :
    let e := checkInclusion N' g₀
    let E := extension N' g₀
    ∀ F, LocalFilter E (e.j B) (e.j R) (e.j U) (SetOf E F) →
      sameInputs N' g₀ J r t F →
      instantRead E (moveReader e t) (e.j X) F (e.j π) (e.j z) (e.j x) (e.j y) β →
      codedRun N' g₀ r π z x y β := by
  intro e E F h s k
  obtain ⟨A,l,_⟩ := d.listing
  have m := lift_map e l
  rw [e.natural] at m
  apply (instant_iff N' g₀ r (v.2.2 g₀).1 π z x y β).mpr
  refine (a.up l e).play h m ?_ ?_ (u.off v g₀) k
  · intro b t'
    obtain ⟨_,i,rfl⟩ := (e.members _ _).mp t'
    exact (e.mem _ _).mpr (V.laws.omegaTwo_spec.1.1.1 _ j _ i)
  intro b n n' m'
  obtain ⟨_,l₀,rfl⟩ := (e.members _ _).mp m'
  obtain ⟨_,l₁,rfl⟩ := (digit e _).mp n'
  exact s _ _ l₁ l₀

end IU13B2.Dyadic.InternalTree.Loom
