import RelayBindSelect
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

theorem Serving.improve [Countable V.obj] (h : Serving V U J B R)
    (it : Iteration V P L T D₀) (m : V.mem i J) (j : V.mem i V.omegaTwo)
    (k : Cut V B i A) (d : V.mem D U) (w : DenseOn V B R D)
    (c : Cut V P i X) (r : posted V Ω P L U B R Z S i A X b N F) :
    ∃ K, posted V Ω P L U B R Z S i A X b N K ∧ necessary V P L b (improves V D R F K) := by
  obtain ⟨E,e⟩ := restricted_exists (cut_order it.orderOn c)
  let M : Presentation (internalOrder (cut_order it.orderOn c)) := ⟨X,E,fun _ => Iff.rfl,e⟩
  obtain ⟨Y,f,s,t,y⟩ := h.selection it m j k d w c r e
  obtain ⟨K,k₀,k₁⟩ := flip_rows (X := X) t (fun _ a => ((e _ _).mp (s.1 _ a)).1)
  suffices u : ∀ G, Generic (internalOrder it.orderOn) G → b ∈ G →
      nowAt V Ω U B R Z S i A N K G ∧ improves V D R F K G by
    exact ⟨_,⟨r.1,r.2.1,k₀,fun _ _ g l => (u _ g l).1⟩,fun _ _ g l => (u _ g l).2⟩
  intro G g hb
  obtain ⟨⟨l₁,⟨p,_,_,_,un⟩,_⟩,z'⟩ := r.2.2.2 _ _ g hb
  have g' := segment_generic it j c g
  obtain ⟨z,z₀,z₁⟩ := Rise.selected M g' ⟨hb,r.1⟩ s
  have eq : ∀ q ∈ projectedHit V K G, q = V.app f z := by
    rintro q ⟨a,h',x⟩
    obtain ⟨z'',rfl⟩ := (k₁ _ _).mp x
    exact congrArg (V.app f) (single_choice M g' s ⟨h',(k₀.pair x).2⟩ z₀ z'' z₁)
  obtain ⟨m',j',q,x,t',y₁,a₁,a₂,a₃,a₄,a₅,a₆⟩ := y z z₁
  have q' : q ∈ projectedHit V F G := ⟨_,g.weaker _ z₀.1 _
    ⟨g.valid _ z₀.1,((c _).mp (r.2.2.1.pair a₁).2).1,a₂⟩,a₁⟩
  refine ⟨⟨⟨l₁,⟨_,m',h.transitive _ h.carrier _ m',⟨z,z₀.1,(k₁ _ _).mpr ⟨z₁,rfl⟩⟩,eq⟩,?_⟩,z'⟩,?_⟩
  · intro u f' x' xx
    rw [eq _ f'] at xx
    rw [prefix_eq xx a₄]
    exact ⟨_,g.weaker _ z₀.1 _ ⟨g.valid _ z₀.1,((c _).mp (r.2.1.pair a₅).2).1,a₆⟩,a₅⟩
  intro u f'
  rw [eq _ f']
  refine ⟨j',?_⟩
  intro u' m''
  rw [(un _ m'').trans (un _ q').symm]
  exact a₃

end IU13B2.Dyadic.InternalTree.Loom
