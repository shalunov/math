import RelayBindData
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

def ballotTwo (V : ZFCModel.{0}) (B D L R i F N u r : V.obj) :=
  V.mem r B ∧ V.mem r D ∧ ∃ p x t y, V.atPair F p t ∧ V.atPair L u t ∧ V.atPair R r p ∧
    Bank13B2.Prefix V r i x ∧ V.atPair N x y ∧ V.atPair L u y

theorem ballotTwo_rel (V : ZFCModel.{0}) (B D L R i F N X : V.obj) :
    ∃ Z, V.Rel X B Z (ballotTwo V B D L R i F N) := by
  exact V.relate X B (push B (push D (push L (push R (push i (push F (V.env N)))))))
    (fun s => ballotTwo V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by unfold ballotTwo Bank13B2.Prefix; int16410)

theorem Serving.selection [Countable V.obj] (h : Serving V U J B R)
    (it : Iteration V P L T D₀) (m : V.mem i J) (j : V.mem i V.omegaTwo)
    (k : Cut V B i A) (d : V.mem D U) (w : DenseOn V B R D)
    (c : Cut V P i X) (r : posted V Ω P L U B R Z S i A X b N F)
    (e : Rise.Restricted V L X K) :
    ∃ Y f, Screen V X K b Y ∧ V.Map f Y B ∧
      ∀ t, V.mem t Y → ballotTwo V B D L R i F N t (V.app f t) := by
  let M : Presentation (internalOrder (cut_order it.orderOn c)) := ⟨X,K,fun _ => Iff.rfl,e⟩
  obtain ⟨_,rel⟩ := ballotTwo_rel V B D L R i F N X
  apply select_screen (graph_order M) (fun _ z => ((e _ _).mp z).1) r.1 rel
  intro z z₀ z₁
  obtain ⟨G,g,q⟩ := generate (internalOrder it.orderOn) ((c _).mp z₀).1
  have hb := g.weaker _ q _ ⟨g.valid _ q,((c _).mp r.1).1,((e _ _).mp z₁).2.2⟩
  obtain ⟨⟨g₁,⟨p,p₁,_,p₂,_⟩,a⟩,_⟩ := r.2.2.2 it.orderOn G g hb
  obtain ⟨x₀,l⟩ := prefix_exists V p i
  obtain ⟨u,t₂,t₃,x,⟨s,s₀,s₁⟩,pr⟩ := h.take k m d w p₁ l g₁ (a _ p₂ _ l)
  obtain ⟨t,t₀,t'⟩ := p₂
  have g' := segment_generic it j c g
  obtain ⟨_,u',j₀,j₁⟩ := g'.directed _ ⟨t₀,(r.2.2.1.pair t').2⟩ _ ⟨s₀,(r.2.1.pair s₁).2⟩
  obtain ⟨a',a₁,a₂,a₃⟩ := g'.directed _ u' _ ⟨q,z₀⟩
  exact ⟨_,_,a₁.2,(M.edge _ _).mpr a₃,w.1 _ t₂,w.1 _ t₂,t₂,p,x,t,s,t',
    (a₂.trans j₀).2.2,t₃,pr,s₁,(a₂.trans j₁).2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
