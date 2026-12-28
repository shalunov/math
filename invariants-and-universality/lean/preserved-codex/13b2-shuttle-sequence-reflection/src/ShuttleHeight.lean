import ShuttleLocal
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

theorem own_trans (c : Collapse V H A U f forms)
    (m : V.mem x A) (h : V.isTrans x) : V.isTrans (V.app f x) := by
  intro y a z b
  obtain ⟨i,j,k,rfl⟩ := (c.graph.image m).mp a
  obtain ⟨o,t,u,rfl⟩ := (c.graph.image j).mp b
  exact (c.reflects t m).mpr (h _ k _ u)

theorem own_ordinal (c : Collapse V H A U f forms)
    (m : V.mem x A) (h : V.Ordinal x) : V.Ordinal (V.app f x) := by
  refine ⟨own_trans c m h.1,?_,?_⟩
  · intro y b
    obtain ⟨i,j,k,rfl⟩ := (c.graph.image m).mp b
    exact own_trans c j (h.2.1 _ k)
  intro y z a b
  obtain ⟨i,j,k,rfl⟩ := (c.graph.image m).mp a
  obtain ⟨i',j',k',rfl⟩ := (c.graph.image m).mp b
  rcases h.2.2 _ _ k k' with rfl|t|t
  · exact .inl rfl
  · exact .inr (.inl ((c.reflects j j').mpr t))
  exact .inr (.inr ((c.reflects j' j).mpr t))

theorem own_small (c : Collapse V H A U f forms)
    (m : V.mem x A) : Count V (V.app f x) :=
  ZFCModel.trans (sub_bound (c.transitive _ (c.maps.1.2 _ m).1)) c.count

theorem own_height (c : Collapse V H A U f forms)
    (m : V.mem V.omegaTwo A) :
    V.mem (V.app f V.omegaTwo) V.omegaOne ∧
    V.mem V.empty (V.app f V.omegaTwo) ∧ Count V (V.app f V.omegaTwo) := by
  have o := own_ordinal c m V.laws.omegaTwo_spec.1.1
  have b := own_small c m
  have i := V.laws.infinity.1.1
  have j := V.laws.omegaTwo_spec.1.1.1 _ (omega_lt V) _ i
  refine ⟨(ord_compare o V.laws.omegaOne_spec.1.1).resolve_left ?_,?_,b⟩
  · exact fun t => smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
      (ZFCModel.trans (sub_bound t) b)
  exact c.digit i ▸ (c.reflects (c.hull.digits _ i) m).mpr j

end IU13B2.Dyadic.InternalTree.Loom
