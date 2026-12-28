import ShuttleMatch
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem primary_params [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V) :
    ∃ params : List V.obj, ∀ {H A U f forms Q}, Collapse V H A U f forms → V.isTrans H →
      ownApp ∈ forms → ownDense ∈ forms → ownLive ∈ forms →
      (∀ x ∈ params, V.mem x A) → Rise.Ready V P L A → V.mem V.omegaTwo A →
      ∀ cut : Cut V P (V.app f V.omegaTwo) Q,
        slotLaw V A f Q₀ R₀ ∧ primaryMasters V P L A U f Q₀ R₀ Q (cut_order sys.iter.orderOn cut) := by
  obtain ⟨X,t,r⟩ := ground_transitive_cover V R₀
  obtain ⟨Y,g,z⟩ := Read.evaluate t Q₀
  obtain ⟨w,d⟩ := domain_map V Q₀ R₀
  obtain ⟨_,v,test⟩ := test_map V R₀ L
  refine ⟨[R₀,Q₀,L,X,Y,g,w,v],?_⟩
  intro H A U f forms Q c h a b l e ready ht cut
  have k : slotLaw V A f Q₀ R₀ := fun _ u y =>
    slot_down s m W c h a l (e _ (by simp)) (e _ (by simp)) (e _ (by simp)) (e _ (by simp))
      z r ready.1 u y
  refine ⟨k,primary_master sys s m W c h a b k (e _ (by simp)) (e _ (by simp)) ?_
    d (e _ (by simp)) test (e _ (by simp)) ready ht cut⟩
  rintro p u y _ ⟨v₀,n,rfl⟩
  have x := (Fragment.components t (t _ (t _ r _ y) _ n)).2
  exact ((eval_down c h a l (e _ (by simp)) (e _ (by simp)) (e _ (by simp))
    (e _ (by simp)) z).2 _ (packet_in c s.it ((s.right _).mp y).1 u n).2 x).1

end IU13B2.Dyadic.InternalTree.Loom
