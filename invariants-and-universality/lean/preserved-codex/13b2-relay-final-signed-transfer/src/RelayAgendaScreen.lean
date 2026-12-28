import RelayAgendaHit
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

theorem restricted_exists (o : OrderOn V X L) : ∃ K, Rise.Restricted V L X K :=
  ⟨(Cross.graph o).edges,fun u v => (Cross.graph o).edge u v⟩

theorem ballot_screen [Countable V.obj] (it : Iteration V P L T D₀)
    (v : Rise.Ready V P L A) (h : V.mem a V.omegaTwo) (i : V.mem a A)
    (l : Cut V P a Q) (x₀ : V.mem B A) (d : DenseOn V P L B)
    (y : V.mem j V.omegaTwo) (c : Cut V P j X) (r : preparedAt V P L A a Q X b N F)
    (e : Rise.Restricted V L X K) :
    ∃ Z f, Screen V X K b Z ∧ V.Map f Z A ∧
      ∀ t, V.mem t Z → ballot V A B L a F N t (V.app f t) := by
  let M : Presentation (internalOrder (cut_order it.orderOn c)) := ⟨X,K,fun _ => Iff.rfl,e⟩
  obtain ⟨_,m⟩ := ballot_rel V A B L a F N X
  apply select_screen (graph_order M) (fun _ z => ((e _ _).mp z).1) r.1 m
  intro z z₀ z₁
  obtain ⟨G,g,q⟩ := generate (internalOrder it.orderOn) ((c _).mp z₀).1
  have hb := g.weaker _ q _ ⟨g.valid _ q,((c _).mp r.1).1,((e _ _).mp z₁).2.2⟩
  obtain ⟨g₁,⟨p,p₁,p₀,p₂,_⟩,w⟩ := r.2.2.2 it.orderOn G g hb
  obtain ⟨u,t₁,t₂,t₃,x,k,s,s₀,s₁⟩ := agenda_hit it v h i l p₁ p₀ x₀ d g₁ (w _ p₂)
  obtain ⟨t,t₀,t'⟩ := p₂
  have g' := segment_generic it y c g
  obtain ⟨_,u',j₀,j₁⟩ := g'.directed _ ⟨t₀,(r.2.2.1.pair t').2⟩ _ ⟨s₀,(r.2.1.pair s₁).2⟩
  obtain ⟨a',a₁,a₂,a₃⟩ := g'.directed _ u' _ ⟨q,z₀⟩
  exact ⟨_,_,a₁.2,(M.edge _ _).mpr a₃,t₁,t₁,t₂,p,x,t,s,t',(a₂.trans j₀).2.2,t₃,k,s₁,(a₂.trans j₁).2.2⟩

theorem flip_rows (m : V.Map f Z A) (x : V.sub Z X) :
    ∃ K, boundedRows V A X K ∧ ∀ p t, V.atPair K p t ↔ V.mem t Z ∧ p = V.app f t := by
  obtain ⟨K,h⟩ := V.relate A X (push Z (V.env f))
    (fun s => V.mem (s 1) (s 2) ∧ V.atPair (s 3) (s 1) (s 0)) (by int16410)
  have y : boundedRows V A X K := h.1
  refine ⟨_,y,?_⟩
  intro p t
  constructor
  · intro i
    obtain ⟨u,v⟩ := (h.2 _ _ (y.pair i).1 (y.pair i).2).mp i
    exact ⟨u,(map_at m v).symm⟩
  rintro ⟨u,rfl⟩
  exact (h.2 _ _ (m.2 _ u).1 (x _ u)).mpr ⟨u,(m.2 _ u).2⟩

end IU13B2.Dyadic.InternalTree.Loom
