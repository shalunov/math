import RelayBindDecoded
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


theorem Serving.before (h : Serving V U J B R) (m : V.mem δ J ∨ δ = J)
    (k : Cut V B δ A) (u : V.mem p B) (t : Bank13B2.Prefix V p δ x) :
    V.mem x A ∧ V.atPair R p x := by
  rcases m with v|rfl
  · obtain ⟨s,_,e,_⟩ := h.project.project v u t
    exact ⟨(k _).mpr ⟨s,prefix_early t⟩,e⟩
  rw [prefix_eq t (h.project _ u).1]
  exact ⟨(k _).mpr ((h.cut_whole _).mp u),h.law.refl _ u⟩

theorem Serviced.limit [Countable V.obj] (h : Serviced V U J B R) (n : Count V U)
    (it : Iteration V P L T D₀) (o : V.Ordinal δ) (s₀ : V.sub δ J)
    (a : V.sub δ V.omegaTwo) (m : V.mem δ J ∨ δ = J) (lim : NoLast V δ)
    (e : travels V V.omega P L U B R Z S δ) (u : V.mem i δ) :
    movesUntil V V.omega P L U B R Z S i δ := by
  intro A X C Y k c d y b N F w
  obtain ⟨π,t,on'⟩ := onto_of_small n ⟨_,h.carrier⟩
  have v : gate V V.omega P L U B R Z S δ i b N F := ⟨u,A,X,k,c,w⟩
  obtain ⟨g,r,l⟩ := h.drive it o s₀ a e t v
  obtain ⟨q,p,z⟩ := r.fuse it h.law a o y
  obtain ⟨K,j⟩ := collectionMatrix V C B R g Y
  have n₀ := V.laws.infinity.1.1
  have p' : boundedRows V B Y F := by
    intro s b₀
    obtain ⟨_,_,f,x,rfl⟩ := w.2.2.1 _ b₀
    exact ⟨_,_,f,cut_inside c y (o.1 _ u) _ x,rfl⟩
  suffices hh : ∀ G, Generic (internalOrder it.orderOn) G → q ∈ G →
      nowAt V V.omega U B R Z S δ C K F G ∧ agrees V A N K G by
    exact ⟨q,K,(z _ _ _ _ _ n₀ l).2,⟨p,j.1,p',fun _ _ h' y' => (hh _ h' y').1⟩,
      fun _ _ h' y' => (hh _ h' y').2⟩
  intro G G₁ gq
  have f := r.passes it.orderOn z G₁ gq
  obtain ⟨g₀,w₀⟩ := r.decode it h a o s₀ m d it.orderOn G₁ f on'
  have ag := r.working it.orderOn G₁ f n₀ l
  have eq := r.read_matrix o y j G
  change projectedHit V K G = unroll V C B R g G at eq
  refine ⟨⟨⟨eq.symm ▸ g₀,ag,?_⟩,?_⟩,?_⟩
  · intro t b' x x'
    rw [eq]
    obtain ⟨_,m',_,_,un⟩ := ag
    rw [←un _ b'] at m'
    obtain ⟨s,r'⟩ := h.before m d m' x'
    exact ⟨⟨((d _).mp s).1,t,⟨_,_,_,_,_,n₀,l,b'⟩,r'⟩,s⟩
  · unfold tells
    rw [eq]
    exact r.observes h.toServing s₀ lim on' o it.orderOn G₁ f w₀
  intro p p₀
  rw [eq,← w₀ _ _ _ _ _ n₀ l A k]
  exact ⟨fun e' => ⟨e',p₀⟩,fun e' => e'.1⟩

end IU13B2.Dyadic.InternalTree.Loom
