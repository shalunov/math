import RelaySignal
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

def successorRows (_c : Collapse V H A U f forms)
    (d : Cross.Stage V P L T D₀ X Y b) (R a τ N : V.obj) :=
  ∀ {G}, ∀ g : Generic (internalOrder d.it.orderOn) G, ∀ I,
    Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V A f I) →
    ∀ W : Stock (d.world g), ∀ p, V.mem p A →
      let e := checkInclusion d.site (d.before g)
      let j := (d.before g).name
      (p ∈ raisedFilter V A R L a I (d.world g) (localValue e (j τ) f) (d.active g W) ↔
      ∃ t ∈ segment V G Y, V.atPair N p t)

theorem successor_rows (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b}
    {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C') (R a τ : V.obj) :
    ∃ N, successorRows c d R a τ N := by
  obtain ⟨θ,ρ,k⟩ := trigger_signature d.site A U R L a f τ N' K'
  obtain ⟨N,n⟩ := signal_graph V θ A R X Y L b d.site.carrier d.site.edges ρ
  refine ⟨N,?_⟩
  intro G g I v W p m e j
  have r := (meeting_iff _).mp (d.after g)
  have sub := cut_inside d.left d.right (fun _ i => (V.mem_succ _ _).mpr (.inl i))
  constructor
  · intro h
    have q : V.mem p R := h.2.1
    obtain ⟨w,u,i,l,t⟩ := (triggered (a := a) c o g v m q W).mp h
    obtain ⟨x,y⟩ := labels_total V d.site.carrier p
    obtain ⟨a',z,b⟩ := (k (d.before g) p x y i).mp t
    obtain ⟨_,t₀,e₀,f₀⟩ := r.directed _ _ u ⟨z.1,sub _ z.2⟩
    exact ⟨_,t₀,(n.2 _ _ m t₀.2).mpr ⟨q,_,_,_,_,u.2,z.2,l,e₀,f₀,y,b⟩⟩
  rintro ⟨_,t,h⟩
  obtain ⟨q,w,a',i,x,u,z,l,e₀,f₀,y,b⟩ := (n.2 _ _ m t.2).mp h
  exact (triggered (a := a) c o g v m q W).mpr
    ⟨_,r.weak _ _ t u e₀,_,l,(k (d.before g) p x y i).mpr
      ⟨_,⟨(r.weak _ _ t (sub _ z) f₀).1,z⟩,b⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
