import RelayPostCollect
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


theorem Serviced.projection_eq (h : Serviced V U J B R) (m : V.mem i J)
    (k : Cut V B i A) (j : V.mem (V.succ i) J ∨ V.succ i = J)
    (l : Cut V B (V.succ i) C₀) (w : LocalFilter V A R U I)
    (s : SelectedRows V U C₀ R G)
    (u : ∀ p ∈ G, ∃ x ∈ I, Bank13B2.Prefix V p i x) :
    segment V (envelope V U C₀ R G) A = I := by
  apply Set.Subset.antisymm
  · rintro p ⟨⟨_,_,q,a,b⟩,p₀⟩
    obtain ⟨x,v,r⟩ := u _ a
    have t := h.project.project m ((l _).mp (s.valid _ a)).1 r
    obtain ⟨n,g⟩ := (k _).mp p₀
    exact w.weak _ v _ (h.transitive _ h.carrier _ n) p₀ ((t.2.2.2 _ n g).1 b)
  intro p t
  have n := (w.inside _ t)
  have z := cut_inside k l (fun _ y => (V.mem_succ _ _).mpr (.inl y)) _ n.2
  obtain ⟨D,d,e⟩ := h.fork l j z z
  obtain ⟨q,b,_,c⟩ := s.meets _ d (fork_is_dense (cut_order h.law l) z e)
  obtain ⟨x,v,r⟩ := u _ b
  exact ⟨⟨n.1,z,q,b,((e q).mp c).2.1.resolve_right
    (not_not.mpr (h.transfer_common m k j l w (s.valid _ b) r v t))⟩,n.2⟩

theorem Serviced.raised (h : Serviced V U J B R) (m : V.mem i J)
    (k : Cut V B i A) (j : V.mem (V.succ i) J ∨ V.succ i = J)
    (l : Cut V B (V.succ i) C₀) (w : LocalFilter V A R U I)
    {v : V.obj → E.obj} {F : Set E.obj}
    (d : Hits V C₀ R U {p | activePoint V U C₀ i I E v F p})
    (z : ∀ p, activePoint V U C₀ i I E v F p →
      ∀ q, activePoint V U C₀ i I E v F q → Bank13B2.common V C₀ R p q) :
    LocalFilter V C₀ R U (raisedFilter V U C₀ R i I E v F) ∧
      segment V (raisedFilter V U C₀ R i I E v F) A = I := by
  have s := h.collect l j (fun _ a => a.2.1) d z
  refine ⟨h.generated l j s,h.projection_eq m k j l w s ?_⟩
  rintro p ⟨_,_,x,_,_,_,b,_,m,_⟩
  exact ⟨x,m,b⟩

end IU13B2.Dyadic.InternalTree.Loom
