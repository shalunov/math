import RelayPatternExposed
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

theorem physical_reader [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne) (n₀ : V.mem V.empty J)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) :
    ∃ r q, hardware V J r ∧ exposedTape sys c M r ∧
      readsGraph M r Q₀ R₀ p q τ ∧ ∃ S, alphabet V J S ∧ ∀ x ∈ stored V r, V.mem x S := by
  have j₀ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j
  obtain ⟨π,B₀,k,Γ,θ,ζ,B,grid,num,hθ,_,w,_,l⟩ := prefix_reading sys c j₀ (below_one j) M
  obtain ⟨_,_,_,A₀,_,_,b,π₀,d,r,v,X,Y,_,_,u,_,_,a,i,_,X₁,Y₁,T₁,S,net,x⟩ := l τ [] [p]
  obtain ⟨q,n,m,n₁,_,⟨K,b₀,o⟩,use⟩ := x _ h.1 (a _ List.mem_cons_self)
  obtain ⟨j',t,e⟩ := u.read.full _ (i _ n₀)
  let r₁ : GraphReader V := ⟨π,X₁,Y₁,T₁,S,π₀,d,r,X,Y,v,n,b,B,k,j'⟩
  have shape : hardware V J r₁ := ⟨grid,u.read.grid,u.read.tags,u.read.matrix,u.masks.sets.1,
    u.masks.sets.2.1,u.read.tape,n₁,t,⟨_,num⟩,A₀,u.read.domain,u.read.full,i⟩
  obtain ⟨_,play⟩ := playback V π j'
  refine ⟨r₁,q,shape,use.exposed j',⟨m.2.1,⟨K,b₀,_,o,play⟩,?_⟩,shape.box j⟩
  intro G g E e'
  obtain ⟨⟨_,_,o'⟩,Z,t',z,h',_,_,p₀,p₁,p₂⟩ := use g
  obtain ⟨_,l'⟩ := playback E (e'.j π) (e'.j j')
  refine ⟨⟨_,_,_,o',l'⟩,⟨t',p₀,Z,z,p₁⟩,?_⟩
  rintro K' b' v' t₂ ⟨m',a'⟩ ⟨y,Z',z',b₂⟩
  obtain rfl := collects_unique z z'
  obtain ⟨_,it⟩ := truncation sys.iter c
  have narrow := cut_narrow (prior_signals sys w hθ c (ord_mem V.laws.omegaTwo_spec.1.1 j₀) ζ) net
  have l₀ := lift_map e' u.read.domain
  rw [e'.natural] at l₀
  obtain ⟨a₁,a₂⟩ := tape_congr l₀ (narrow_up narrow e') (network_rank it u.read.domain net e')
    m' p₀ y p₁ b₂
  obtain ⟨k₀,k₁,k₂⟩ := p₂ _ _ m'
  refine ⟨fun y' => a₁.mp (k₀ y'),fun i' => ?_,?_⟩
  · have a₃ := a₁.mpr i'
    exact ⟨(k₁.mp a₃).1,(k₂ a₃ (h.2 g (k₁.mp a₃).1).1).trans a₂⟩
  intro x y' u' v'
  obtain ⟨s',_,_,_,_,mount⟩ := short_mount sys c s.here n₀
    (ord_mem V.laws.omegaOne_spec.1.1 j) s.left s.right it
  have entry : V.atPair b j' V.empty := e ▸ (u.read.domain.2 _ t).2
  exact tape_pass sys c j n₀ s' mount s.left s.right M g num entry u' v' _ _ _ z.1 y b₂ a' h'

end IU13B2.Dyadic.InternalTree.Loom
