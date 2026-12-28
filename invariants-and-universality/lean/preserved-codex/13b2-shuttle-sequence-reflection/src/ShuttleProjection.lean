import ShuttleSignLaw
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

theorem restrict_master (it : Iteration V P L T D₀) (z : Rise.Ready V P L A)
    (m : Reading.Master V P L A q) (i : V.mem a V.omegaTwo) (l : Cut V P a Q)
    (u : Bank13B2.Prefix V q a p) : Reading.Master V Q L A p := by
  have r := it.projections.restrict _ i _ _ m.1 u
  refine ⟨(l _).mpr ⟨r.1,prefix_early u⟩,?_⟩
  intro D v d t w e
  have y := (l _).mp w
  obtain ⟨B,b,k,j⟩ := z.2.2.2.2.2.2.2.1 _ v (fun _ h => ((l _).mp (d.1 _ h)).1)
  obtain ⟨x,h,xq,xt⟩ := r.2.2.2 _ y.1 y.2 e
  obtain ⟨s,v₀,a₀,o,g,gx,gs⟩ := m.2 _ b (full_demand it i l k d) x h xq
  obtain ⟨v',v₁,n,t₁⟩ := j _ a₀ v₀
  exact ⟨_,n,v₁,restrict_common it (ord_mem V.laws.omegaTwo_spec.1.1 i) l w (d.1 _ v₁)
    ⟨o,g,it.transitive _ _ _ g h y.1 gx xt,
      it.transitive _ _ _ g ((k _).mp a₀).1 ((l _).mp (d.1 _ v₁)).1 gs t₁⟩⟩

theorem prefix_through (it : Iteration V P L T D₀) (z : Rise.Ready V P L A)
    (m : Reading.Master V P L A q) (i : V.mem a V.omegaTwo) (l : Cut V P a Q)
    (k : Cut V P J R) (o : V.sub a J)
    (u : Bank13B2.Prefix V q J p) (g : Generic (internalOrder (cut_order it.orderOn k)) G)
    (p₀ : p ∈ G) :
    ∃ y, Reading.Master V Q L A y ∧ y ∈ segment V G Q ∧ Bank13B2.Prefix V q a y := by
  obtain ⟨y,w⟩ := prefix_exists V p a
  have e : Bank13B2.Prefix V q a y := by
    intro x
    rw [w]
    exact ⟨fun l => ⟨((u _).mp l.1).1,l.2⟩,fun ⟨v,t,b,r,l⟩ =>
      ⟨(u _).mpr ⟨v,t,b,r,o _ l⟩,t,b,r,l⟩⟩
  have l₀ := restrict_master it z m i l e
  have d := it.projections.restrict _ i _ _ ((k _).mp (g.valid _ p₀)).1 w
  exact ⟨y,l₀,⟨g.weaker _ p₀ _ ⟨g.valid _ p₀,cut_inside l k o _ l₀.1,d.2.1⟩,l₀.1⟩,e⟩

end IU13B2.Dyadic.InternalTree.Loom
