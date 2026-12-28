import RelayBindCoherent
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


theorem GateRoute.graphs (r : GateRoute V P L U B R Z S δ π g) (sub : V.sub δ V.omegaTwo) :
    ∃ u v, V.Map u V.omega V.omegaTwo ∧ V.Map v V.omega P ∧
      ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → V.app u n = i ∧ V.app v n = b := by
  obtain ⟨_,h⟩ := V.relate V.omega V.omegaTwo (V.env g)
    (fun s => ∃ b N F, cell V (s 2) (s 0) (s 1) b N F)
    (by unfold cell tuple5 Rise.Record; int16410)
  obtain ⟨_,m⟩ := V.relate V.omega P (V.env g)
    (fun s => ∃ i N F, cell V (s 2) (s 0) i (s 1) N F)
    (by unfold cell tuple5 Rise.Record; int16410)
  obtain ⟨u,t,k⟩ := select h (by
    intro n n₀
    obtain ⟨_,_,_,_,v⟩ := r.total _ n₀
    exact ⟨_,sub _ (r.sound _ _ _ _ _ n₀ v).1,_,_,_,v⟩)
  obtain ⟨v,z,j⟩ := select m (by
    intro n n₀
    obtain ⟨_,_,_,_,v⟩ := r.total _ n₀
    exact ⟨_,(r.sound _ _ _ _ _ n₀ v).condition.1,_,_,_,v⟩)
  refine ⟨_,_,t,z,?_⟩
  intro n i b N F n₀ x
  obtain ⟨_,_,_,e⟩ := k _ n₀
  obtain ⟨_,_,_,y⟩ := j _ n₀
  exact ⟨(r.single e x).1,(r.single y x).2.1⟩

theorem GateRoute.chain [Countable V.obj] (r : GateRoute V P L U B R Z S δ π g)
    (it : Iteration V P L T D₀) (h : OrderOn V B R) (sub : V.sub δ V.omegaTwo) :
    ∃ u v, Chain V P L u v ∧
      ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → V.app u n = i ∧ V.app v n = b := by
  obtain ⟨u,v,t,w,z⟩ := r.graphs sub
  have full : ∀ n m, V.mem n V.omega → V.mem m V.omega → V.sub n m →
      V.sub (V.app u n) (V.app u m) ∧ V.atPair L (V.app v m) (V.app v n) ∧
      Bank13B2.Prefix V (V.app v m) (V.app u n) (V.app v n) := by
    intro n m n₀ m₀ l
    obtain ⟨_,_,_,_,n'⟩ := r.total _ n₀
    obtain ⟨_,_,_,_,m'⟩ := r.total _ m₀
    obtain ⟨a,b⟩ := z _ _ _ _ _ n₀ n'
    obtain ⟨c,d⟩ := z _ _ _ _ _ m₀ m'
    rw [a,b,c,d]
    have y := r.coherent it h sub n₀ m₀ l n' m'
    have e := r.sound _ _ _ _ _ m₀ m'
    exact ⟨y.1,(it.projections.restrict _ (sub _ (r.sound _ _ _ _ _ n₀ n').1)
      _ _ e.condition.1 y.2.1).2.1,y.2.1⟩
  refine ⟨u,v,⟨t,w,fun _ _ a b c => (full _ _ a b c).1,
    fun _ _ a b c => (full _ _ a b c).2.1,?_,?_⟩,z⟩
  · intro n m a b c x y d
    rw [restrict_pair (full _ _ a b c).2.2]
    exact ⟨And.left,fun i => ⟨i,d⟩⟩
  intro n x n₀ l
  obtain ⟨_,_,_,_,a⟩ := r.total _ n₀
  obtain ⟨b,c⟩ := z _ _ _ _ _ n₀ a
  refine ⟨n,n₀,?_⟩
  rw [b]
  rw [c] at l
  exact (r.sound _ _ _ _ _ n₀ a).condition.2 _ l

end IU13B2.Dyadic.InternalTree.Loom
