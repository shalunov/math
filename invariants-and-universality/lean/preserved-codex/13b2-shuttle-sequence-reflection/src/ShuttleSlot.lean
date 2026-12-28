import ShuttleEval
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

theorem slot_down [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (b : ownLive ∈ forms) (d : V.mem Q₀ A)
    (w : V.mem g A) (i : V.mem X A) (j : V.mem Y A)
    (k : Read.Evaluation V X Q₀ Y g) (r : V.mem R₀ X)
    (e : V.mem V.empty A) (u : V.mem p A) (l : V.mem p R₀) (t : V.obj) :
    rootSlot V (V.app f Q₀) (V.app f p) t ↔ rootSlot V Q₀ p t := by
  have z := c.digit V.laws.infinity.1.1
  have comm (v) (n : V.atPair p V.empty v) :
      interpret V (V.app f Q₀) (V.app f v) = interpret V Q₀ v := by
    have y := (packet_in c s.it ((s.right _).mp l).1 u n).2
    have x := (Fragment.components k.trans (k.trans _ (k.trans _ r _ l) _ n)).2
    obtain ⟨o,v₀⟩ := (eval_down c h a b d w i j k).2 _ y x
    exact v₀.trans (c.triple ((root_table s m W).2.1 _ _ l ⟨_,n,rfl⟩) o)
  constructor
  · rintro ⟨y,n,rfl⟩
    obtain ⟨x,v,r₀,_,q,t₀,rfl⟩ := unpack_packet c u n
    obtain rfl := c.injective _ _ r₀ e (t₀.trans z.symm)
    exact ⟨v,q,(comm _ q).symm⟩
  rintro ⟨v,n,rfl⟩
  have v₀ := (packet_in c s.it ((s.right _).mp l).1 u n).2
  exact ⟨V.app f v,by simpa only [z] using (c.graph_entry u e v₀).mpr n,comm _ n⟩

end IU13B2.Dyadic.InternalTree.Loom
