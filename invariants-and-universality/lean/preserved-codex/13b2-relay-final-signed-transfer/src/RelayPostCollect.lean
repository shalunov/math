import RelayPostFork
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


theorem Serviced.generated (h : Serviced V U J B R) (k : Cut V B i A)
    (m : V.mem i J ∨ i = J) (s : SelectedRows V U A R I) :
    LocalFilter V A R U (envelope V U A R I) := by
  have sub := h.transitive _ (h.earlyIn k m)
  have o := cut_order h.law k
  have incl : I ⊆ envelope V U A R I :=
    fun _ i => ⟨sub _ (s.valid _ i),s.valid _ i,_,i,o.refl _ (s.valid _ i)⟩
  refine ⟨fun _ a => ⟨a.1,a.2.1⟩,?_,?_,?_,?_⟩
  · obtain ⟨_,a,_⟩ := s.meets A (h.earlyIn k m) ⟨refl _,fun _ i => ⟨_,i,o.refl _ i⟩⟩
    exact ⟨_,incl a⟩
  · rintro _ ⟨_,a,_,b,c⟩ _ r t e
    exact ⟨r,t,_,b,o.transitive _ _ _ (s.valid _ b) a t c e⟩
  · rintro _ ⟨_,a,_,b,c⟩ _ ⟨_,t,_,v,e⟩
    obtain ⟨_,r,x,y⟩ := s.directed _ b _ v
    exact ⟨_,incl r,o.transitive _ _ _ (s.valid _ r) (s.valid _ b) a x c,
      o.transitive _ _ _ (s.valid _ r) (s.valid _ v) t y e⟩
  intro D d w
  obtain ⟨_,a,y⟩ := s.meets _ d w
  exact ⟨_,incl a,y⟩

theorem Serviced.transfer_common (h : Serviced V U J B R) (m : V.mem i J)
    (k : Cut V B i A) (j : V.mem (V.succ i) J ∨ V.succ i = J)
    (l : Cut V B (V.succ i) C₀) (w : LocalFilter V A R U I)
    (u : V.mem p C₀) (b : Bank13B2.Prefix V p i x) (v : x ∈ I) (t : q ∈ I) :
    Bank13B2.common V C₀ R p q := by
  obtain ⟨r,n,a,d⟩ := w.directed _ v _ t
  obtain ⟨r₀,r₁⟩ := (k _).mp (w.inside _ n).2
  obtain ⟨z,z₀,z₁,z₂⟩ := ((h.project.project m ((l _).mp u).1 b).2.2.2 r r₀ r₁).2 a
  obtain ⟨s,i₀⟩ := prefix_exists V z (V.succ i)
  have y := (h.before j l z₀ i₀).1
  have x' (v) (v₀ : V.mem v C₀) (e : V.atPair R z v) : V.atPair R s v := by
    rcases j with j|j
    · obtain ⟨a,b⟩ := (l _).mp v₀
      exact ((h.project.project j z₀ i₀).2.2.2 _ a b).1 e
    have a := (h.project z z₀).1
    rw [← j] at a
    exact prefix_eq a i₀ ▸ e
  have q₀ := (w.inside _ t).2
  exact ⟨s,y,x' _ u z₁,x' _ (cut_inside k l (fun _ b => (V.mem_succ _ _).mpr (.inl b)) _ q₀)
    (h.law.transitive _ _ _ z₀ r₀ ((k _).mp q₀).1 z₂ d)⟩

end IU13B2.Dyadic.InternalTree.Loom
