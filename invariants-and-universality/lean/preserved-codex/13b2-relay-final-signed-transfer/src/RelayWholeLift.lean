import RelayOrigin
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

theorem Reindex.whole_lift [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (c : Cut V P (V.app f V.omegaTwo) Y) (m : V.mem p P) (a : V.mem p A) :
    ∃ q K, V.mem q Y ∧ boundedRows V A Y K ∧
      ∀ I, Generic (internalOrder (cut_order sys.iter.orderOn c)) I → q ∈ I →
        LocalFilter V P L A (projectedHit V K I) ∧ p ∈ projectedHit V K I := by
  obtain ⟨Q,d⟩ := cut_exists V P V.empty
  have fm := w.pick.1.c.maps.1
  have z := w.basic.1
  have a₀ : V.atPair f V.empty V.empty := by
    have l := (fm.2 _ z).2
    rw [w.pick.1.c.digit V.laws.infinity.1.1] at l
    exact l
  have u := w.time_in w.height (.inr rfl)
  have i := V.laws.omegaTwo_spec.1.1.1 _ u _ (own_height w.pick.1.c w.height).2.1
  obtain ⟨q,K,h,s,_⟩ := w.all_the_way sys req i z _ _ _ _ _ _ a₀ (fm.2 _ w.height).2
    d d (whole sys.iter) c _ _ _ (init_agenda sys.iter z d m a)
  refine ⟨q,K,s.1,s.2.1,?_⟩
  intro I g j
  obtain ⟨v,e⟩ := (c _).mp s.1
  obtain ⟨G,g',rfl,q'⟩ := lift_given sys.iter u c g v (earlier_prefix sys.iter v e) j
  obtain ⟨t,⟨x,_,_,⟨_,_,n⟩,_⟩,l⟩ := s.2.2.2 _ G g' q'
  obtain ⟨rfl,rfl⟩ := (singleton_entry _ _ _ _ _).mp n
  rw [s.2.1.cut G]
  have e' := ((d _).mp (blank_at sys.iter d)).1
  have z₀ := g'.weaker _ q' _ ⟨v,e',(sys.iter.projections.restrict _ i _ _ v h).2.1⟩
  exact ⟨t,l _ ⟨_,z₀,(singleton_entry _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩ _
    (earlier_prefix sys.iter m (((whole sys.iter) _).mp m).2)⟩

end IU13B2.Dyadic.InternalTree.Loom
