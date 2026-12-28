import RelayIndexTruth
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

theorem equipped_reader [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne) (o : V.mem V.empty J)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) :
    ∃ r q, Fixtures V P L r.tags r.observer ∧ quickRead V Q r.observer J ∧
      hardware V J r ∧ exposedTape sys c M r ∧ readsGraph M r Q₀ R₀ p q τ := by
  have j₂ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j
  have ord := ord_mem V.laws.omegaTwo_spec.1.1 j₂
  obtain ⟨π,D,k,Γ,θ,ζ,Z,g,num,a,b,w,t,r⟩ := prefix_reading sys c j₂ (below_one j) M
  have read := prior_signals sys w a c ord ζ
  have charts : Fixtures V P L k Z := ⟨φ,θ,ζ,π,Γ,sys.firstCode,a,b,g,w,t⟩
  obtain ⟨_,_,_,U,_,_,f',π',d,m,v,X,Y,_,_,u,_,_,incl,sub,_,X',Y',T',S',net,above⟩ :=
    r τ [] [p]
  obtain ⟨q,n,good,nat,_,⟨K,h',out⟩,use⟩ := above p h.1 (incl _ List.mem_cons_self)
  obtain ⟨i,i₀,i₁⟩ := u.read.full _ (sub _ o)
  have at₀ : V.atPair f' i V.empty := i₁ ▸ (u.read.domain.2 _ i₀).2
  let R : GraphReader V := ⟨π,X',Y',T',S',π',d,m,X,Y,v,n,f',Z,k,i⟩
  refine ⟨R,q,charts,watchedEarly t read c j₂,
    ⟨g,u.read.grid,u.read.tags,u.read.matrix,u.masks.sets.1,u.masks.sets.2.1,
      u.read.tape,nat,i₀,⟨_,num⟩,U,u.read.domain,u.read.full,sub⟩,use.exposed i,good.2.1,?_,?_⟩
  · obtain ⟨_,play⟩ := playback V π i
    exact ⟨K,h',_,out,play⟩
  obtain ⟨_,it⟩ := truncation sys.iter c
  obtain ⟨s',_,_,_,_,mount⟩ := short_mount sys c s.here o
    (ord_mem V.laws.omegaOne_spec.1.1 j) s.left s.right it
  have narrow := cut_narrow read net
  intro G g₀ E e
  obtain ⟨⟨_,_,d₀⟩,A',y₀,co,lit,_,_,real,tape,eval⟩ := use g₀
  obtain ⟨_,play⟩ := playback E (e.j π) (e.j i)
  refine ⟨⟨_,_,_,d₀,play⟩,⟨y₀,real,A',co,tape⟩,?_⟩
  rintro B b' v' t' ⟨out',run⟩ ⟨y',Z',hit,wire⟩
  obtain rfl := collects_unique co hit
  have l₀ := lift_map e u.read.domain
  rw [e.natural] at l₀
  obtain ⟨onB,value⟩ := tape_congr l₀ (narrow_up narrow e) (network_rank it u.read.domain net e)
    out' real y' tape wire
  obtain ⟨covers,agrees,eq⟩ := eval _ _ out'
  have back := fun z => (agrees.mp (onB.mpr z)).1
  refine ⟨fun z => onB.mp (covers z),fun z => ⟨back z,(eq (onB.mpr z)
    (h.2 g₀ (back z)).1).trans value⟩,?_⟩
  exact fun _ _ x y => tape_pass sys c j o s' mount s.left s.right M g₀ num at₀ x y
    _ _ _ co.1 y' wire run lit

end IU13B2.Dyadic.InternalTree.Loom
