import RelayPickPool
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


def frequent (V : ZFCModel.{0}) (P L U B R Z S i A C X N K F b : V.obj) :=
  ∀ t, V.mem t X → V.atPair L t b → ∃ G, ∃ o : OrderOn V P L, Generic (internalOrder o) G ∧
    t ∈ G ∧ (∃ p ∈ G, ∃ u, V.atPair p i u) ∧
    fullRequest V V.omega U B R Z S (V.succ i) A C N K F G

theorem frequent.pick [Countable V.obj] {T' : V.obj}
    (x : frequent V Q L U B R Z S i A C₀ X N K F b)
    (it : Iteration V Q L T D₀) (cf : Cut V Q i X) (df : Cut V Q (V.succ i) Y)
    (it' : Iteration V P L T' D₀) (d' : Cut V P (V.succ i) Y)
    (j : V.mem J V.omegaTwo) (m : V.mem i J) (a : quickRead V Q S J)
    (w : boundedRows V B X N) (v : boundedRows V B Y K) (l : boundedRows V B X F)
    (b₀ : V.mem b X) (o : Rise.Restricted V L X D) :
    ∃ Y' f, Screen V X D b Y' ∧ V.Map f Y' (Rise.Choices V T') ∧
      ∀ t, V.mem t Y' → childSlot V V.omega Q L T' U B R Z S i (V.succ i) A C₀ Y N K F t (V.app f t) := by
  let M : Presentation (internalOrder (cut_order it.orderOn cf)) := ⟨X,D,fun _ => Iff.rfl,o⟩
  have sub := cut_inside cf df (fun _ i => (V.mem_succ _ _).mpr (.inl i))
  have more (z) (u : boundedRows V B X z) : boundedRows V B Y z := by
    intro s t
    obtain ⟨_,_,c,d,rfl⟩ := u _ t
    exact ⟨_,_,c,sub _ d,rfl⟩
  obtain ⟨_,h⟩ := poolChoices V V.omega Q L T' U B R Z S i (V.succ i) A C₀ X Y N K F
  apply select_screen (graph_order M) (fun _ t => ((o _ _).mp t).1) b₀ h
  intro y y₀ t
  obtain ⟨G,_,g,s,⟨p,p₀,u,r⟩,d⟩ := x y y₀ ((o _ _).mp t).2.2
  obtain ⟨z,q,n,z₀,k,q₀,k',n₀,e⟩ :=
    d.find it cf df j m a (more _ w) v (more _ l) g ⟨s,y₀⟩ p₀ r
  have row := last_row it' ((d' _).mp q₀).1 k' n₀
  exact ⟨z,n,z₀,(o _ _).mpr ⟨z₀,y₀,k⟩,choice_bound row,row,q,q₀,k',n₀,e⟩

end IU13B2.Dyadic.InternalTree.Loom
