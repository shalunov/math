import RelayInternalFiniteTests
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

def probes (V : ZFCModel.{0}) (r : GraphReader V) (π z x y : V.obj) :=
  putTest (readArgs V r π z) x y

theorem numeric_probe [Countable V.obj] (M : Presentation O) (r : GraphReader V)
    (a : readsGraph M r Q₀ R₀ p q τ) (g : Grid V π) (m : V.mem z (C V))
    (v : V.mem x (C V)) (w : V.mem y (C V)) (β : Prop)
    (h : codedPossible M r π z x y β)
    (extra : readSide M (probes V r π z x y) l) :
    numericProbe V l π z x y β := by
  let s := probes V r π z x y
  have t : canEvaluate M (probe_formula β).choose s := by
    obtain ⟨j,e,b⟩ := h
    exact ⟨j,e,fun {_} k u => (evaluated_probe M k r (a.2.2 k).1 _ _ _ _ _).mp (b k u)⟩
  obtain ⟨X,A,U,f,B,Y,G,e,d,b,i,j⟩ := sample_tests M (graph_slots _ _ _ _ _) t l
  apply sectionProbe.write _ g m v w
  have c := e.hull.c
  have hw := (c.maps.1.2 _ c.hull.nat).1
  rw [c.omega] at hw
  let σ : Fin 24 → V.obj := fun n => s n.val
  have eq : readWindow (V.app f ∘ σ) = V.app f ∘ s :=
    (window_map (V.app f) σ).trans (congrArg (fun u => V.app f ∘ u) (window_arguments r π z x y))
  refine ⟨U,Y,V.app f M.carrier,V.app f M.edges,B,V.app f ∘ σ,e.small,?_,c.grid g (d 4)⟩
  rw [eq]
  exact ⟨b,hw,fun n => (c.maps.1.2 _ (d n)).1,c.real m (d 5),c.real v (d 6),
    c.real w (d 7),j.mp extra,i⟩

def possibleDiagram (V : ZFCModel.{0}) (l : List Formula) (π z a b x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧ numericProbe V l π z x y β)

theorem marked_numeric [Countable V.obj] (M : Presentation O) (r : GraphReader V)
    (a₁ : readsGraph M r Q₀ R₀ p q τ) (g : Grid V π) (m : V.mem z (C V))
    (v : V.mem x (C V)) (w : V.mem y (C V)) (β : Prop)
    (h : markedPossible M r π z a b x y β)
    (extra : readSide M (probes V r π z x y) l) :
    possibleDiagram V l π z a b x y β := by
  rcases h with t|⟨u,k⟩
  · exact .inl t
  exact .inr ⟨u,numeric_probe M r a₁ g m v w β k extra⟩

end IU13B2.Dyadic.InternalTree.Loom
