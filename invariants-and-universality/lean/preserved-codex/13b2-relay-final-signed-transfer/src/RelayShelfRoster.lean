import RelayShelfMaster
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

theorem completeInside.first (c : completeInside V Y H)
    (s : StrongSection V Y H π l) (r : FirstTrace.Roster V H X P) :
    FirstTrace.Roster V Y X P := by
  have inc := s.outer.transitive _ s.inner.inside
  refine ⟨s.outer,inc _ r.space,s.points r,inc _ r.order,?_⟩
  intro p
  rw [r.entries]
  constructor
  · rintro ⟨b,h,w,⟨A,⟨i,f,m,j,k⟩,u⟩,v⟩
    exact ⟨inc _ b,h,w,⟨A,⟨inc _ i,f,inc _ m,j,k⟩,u⟩,v⟩
  rintro ⟨b,h,w,⟨A,⟨i,f,m,j,k⟩,u⟩,v⟩
  obtain ⟨B,e,d⟩ := r.model.product r.space r.space
  have z : V.mem p H := c _ e _ b (fun x a => (d _).mpr (h x a))
  have a₀ : V.sub A X := by
    intro x a
    obtain ⟨y,n⟩ := (u _).mp a
    obtain ⟨_,_,s,t,g⟩ := h _ n
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) g
    exact s
  have a₁ := c _ r.space _ i a₀
  obtain ⟨D,p',q'⟩ := r.model.product a₁ r.model.omega
  have a₂ : V.mem f H := by
    apply c _ p' _ m
    intro z n
    obtain ⟨x,i₀,rfl⟩ := j.1 _ n
    exact (q' _).mpr ⟨_,_,i₀,(j.2 _ i₀).1,rfl⟩
  exact ⟨z,h,w,⟨A,⟨a₁,f,a₂,j,k⟩,u⟩,v⟩

theorem completeInside.second (c : completeInside V Y H)
    (s : StrongSection V Y H π l) (r : FirstTrace.Roster V H X P)
    (d : Portion V H W.Q Q) : Portion V Y W.Q Q := by
  have h := r.model
  have inc := s.outer.transitive _ s.inner.inside
  obtain ⟨B,e,b⟩ := h.product r.space r.space
  obtain ⟨N,f,n⟩ := h.product h.omega e
  obtain ⟨T,u,t⟩ := h.product h.omega f
  intro x
  rw [d]
  refine ⟨fun i => ⟨inc _ i.1,i.2⟩,fun i => ⟨?_,i.2⟩⟩
  obtain ⟨a,k,m,o,rfl⟩ := W.carrier.1 _ i.2
  obtain ⟨ma,mk⟩ := Fragment.components s.outer.transitive i.1
  have q : V.mem k H := c _ r.space _ mk (fun y j =>
    ((s.points r) _).mpr ⟨s.outer.transitive _ mk _ j,((W.handsets k).mp o).1 _ j⟩)
  apply h.ordered _ q
  apply c _ u _ ma
  intro z j
  obtain ⟨i₀,k₀,v,w,p₁,p₂,v',w',rfl⟩ := (W.table _).mp (((W.stemsets a).mp m).1 _ j)
  have y := Fragment.components s.outer.transitive
    (Fragment.components s.outer.transitive
      (Fragment.components s.outer.transitive (s.outer.transitive _ ma _ j)).2).2
  have g := (b _).mpr ⟨v,w,(s.points r _).mpr ⟨y.1,v'⟩,(s.points r _).mpr ⟨y.2,w'⟩,rfl⟩
  exact (t _).mpr ⟨i₀,_,p₁,(n _).mpr ⟨k₀,_,p₂,g,rfl⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
