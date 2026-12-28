import ShuttleProjection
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

def readOnCut (V : ZFCModel.{0}) (L A U f Q₀ R₀ B k : V.obj) (G : Set V.obj) :=
  primaryTrace V L A U f Q₀ R₀ V.empty G ∧
  ∀ {E : ZFCModel.{0}} (e : Inclusion V E) (t : E.obj),
    ownSigned V A f Q₀ R₀ B k G e t ↔ onHull V A Q₀ R₀ B k G e t

theorem linked_cut [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (b : constraints V D) (u : V.Map k (C V) D) (B : V.obj) :
    ∃ params : List V.obj, ∀ {H A U f forms}, Collapse V H A U f forms → V.isTrans H →
      ownApp ∈ forms → ownDense ∈ forms → ownLive ∈ forms →
      (∀ x ∈ params, V.mem x A) → Rise.Ready V P L A →
      ∀ {q}, Reading.Master V P L A q → ∀ {J Q p}, V.Ordinal J → V.mem V.empty J →
      ∀ cut : Cut V P J Q, Bank13B2.Prefix V q J p →
      ∀ {G}, Generic (internalOrder (cut_order s.it.orderOn cut)) G → p ∈ G →
        readOnCut V L A U f Q₀ R₀ B k G := by
  obtain ⟨X,t,r⟩ := ground_transitive_cover V R₀
  obtain ⟨Y,g,z⟩ := Read.evaluate t Q₀
  obtain ⟨w,d⟩ := domain_map V Q₀ R₀
  obtain ⟨_,v,test⟩ := test_map V R₀ L
  refine ⟨[R₀,Q₀,L,X,Y,g,w,v,B,k,D,C V],?_⟩
  intro H A U f forms c h a b₀ l e ready q master J Q p o n cut pr G gen p₀
  have law : slotLaw V A f Q₀ R₀ := fun _ y j =>
    slot_down s m W c h a l (e _ (by simp)) (e _ (by simp)) (e _ (by simp)) (e _ (by simp))
      z r ready.1 y j
  have closed : ∀ p, V.mem p A → V.mem p R₀ → ∀ t, rootSlot V Q₀ p t → V.mem t A := by
    rintro p y j _ ⟨v₀,u₀,rfl⟩
    have x := (Fragment.components t (t _ (t _ r _ j) _ u₀)).2
    exact ((eval_down c h a l (e _ (by simp)) (e _ (by simp)) (e _ (by simp))
      (e _ (by simp)) z).2 _ (packet_in c s.it ((s.right _).mp j).1 y u₀).2 x).1
  have eq := one_sub o n
  obtain ⟨y,h₀,y₀,_⟩ := prefix_through s.it ready master s.next s.right cut eq pr gen p₀
  have e₀ := earlier_generic s.it o cut s.right eq s.next gen
  have empty : V.atPair L y V.empty :=
    (s.it.order _ _ ((s.right _).mp h₀.1).1 (blank s.it)).mpr
      (fun _ _ i => (V.laws.empty_spec _ i).elim)
  have ht : primaryTrace V L A U f Q₀ R₀ V.empty G :=
    ⟨local_down c h a b₀ (e _ (by simp)) (e _ (by simp)) test (e _ (by simp)) _ h₀ e₀ y₀,
      (own_iff c ready.1).mpr (e₀.weaker _ y₀ _ ⟨h₀.1,blank_at s.it s.right,empty⟩),
      fun _ x₀ u₀ => primary_agreement s m W c h a law (e _ (by simp)) closed d
        (e _ (by simp)) e₀ (local_hits _ h₀ e₀ y₀) x₀ u₀⟩
  exact ⟨ht,fun {_} j t₀ => signed_comparison s m c h a (e _ (by simp))
    (e _ (by simp)) (e _ (by simp)) (e _ (by simp)) b u e₀ ht j t₀⟩

end IU13B2.Dyadic.InternalTree.Loom
