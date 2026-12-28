import RelayBindMatrix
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


def unroll (V : ZFCModel.{0}) (A B R g : V.obj) (G : Set V.obj) :=
  segment V (takeRows V B R (runningRows V g G)) A

theorem GateRoute.decode [Countable V.obj] (r : GateRoute V P L U B R Z S δ π g)
    (it : Iteration V P L T D₀) (h : Serviced V U J B R) (sub : V.sub δ V.omegaTwo)
    (ord : V.Ordinal δ) (s₀ : V.sub δ J) (m₀ : V.mem δ J ∨ δ = J) (c : Cut V B δ A)
    (o : OrderOn V P L) (y : Generic (internalOrder o) G) (z : Loom.passes V g G)
    (on' : V.Onto π V.omega U) :
    LocalFilter V A R U (unroll V A B R g G) ∧
    ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → ∀ C, Cut V B i C →
      segment V (unroll V A B R g G) C = projectedHit V N G := by
  have u := r.hit it h.law sub o y z on'
  refine ⟨h.segment_at c m₀ (u.generated h.toServing),?_⟩
  intro n i b N F n₀ l C d
  have v := (r.sound _ _ _ _ _ n₀ l).1
  have f := (r.now o y z n₀ l d).1.1
  have p := r.return_to h.toServing s₀ it h.law sub o y z n₀ l
  exact (u.slice h c m₀ d (s₀ _ v) (ord.1 _ v) f p).2

theorem GateRoute.cofinal (r : GateRoute V P L U B R Z S δ π g)
    (h : Serving V U J B R) (s₀ : V.sub δ J) (lim : NoLast V δ) (on' : V.Onto π V.omega U)
    (a₀ : V.mem a δ) : ∃ n i b N F, V.mem n V.omega ∧ cell V g n i b N F ∧ V.mem a i := by
  obtain ⟨n,n₀,v⟩ := on' _ (h.transitive _ h.length _ (s₀ _ (lim _ a₀)))
  obtain ⟨_,_,_,_,t⟩ := r.total _ n₀
  obtain ⟨_,_,_,_,b,_,m,_⟩ := r.move _ _ _ _ _ n₀ t
  rw [v] at m
  exact ⟨_,_,_,_,_,V.laws.infinity.1.2 _ n₀,b,m (lim _ a₀) _ ((V.mem_succ _ _).mpr (.inr rfl))⟩

theorem GateRoute.observes (r : GateRoute V P L U B R Z S δ π g)
    (h : Serving V U J B R) (s₀ : V.sub δ J) (lim : NoLast V δ) (on' : V.Onto π V.omega U)
    (ord : V.Ordinal δ) (o : OrderOn V P L) (y : Generic (internalOrder o) G)
    (z : Loom.passes V g G)
    (w : ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → ∀ C, Cut V B i C →
      segment V I C = projectedHit V N G) :
    ∀ a, V.mem a δ → ∀ j, j = V.succ a → ∀ X, Cut V B j X → ∀ n, V.mem n V.omega →
      (observedBits V Z (segment V I X) a n ↔ observedBits V S G a n) := by
  rintro a v _ rfl X t n n₀
  obtain ⟨_,i,_,_,_,k,d,x⟩ := r.cofinal h s₀ lim on' v
  obtain ⟨C,e⟩ := cut_exists V B i
  have u := (r.now o y z k d e).2 _ x _ rfl _ t _ n₀
  rw [←w _ _ _ _ _ k d _ e] at u
  have sub : V.sub (V.succ a) i := fun j p => ((V.mem_succ _ _).mp p).elim
    (ord.2.1 _ (r.sound _ _ _ _ _ k d).1 _ x _) (fun l => l.symm ▸ x)
  have eq : segment V (segment V I C) X = segment V I X :=
    Set.ext fun _ => ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,cut_inside t e sub _ g.2⟩,g.2⟩⟩
  rwa [eq] at u

end IU13B2.Dyadic.InternalTree.Loom
