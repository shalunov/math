import RelayBoundedNext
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

theorem before_visible {d : Cross.Stage V P L T D₀ X Y a}
    (h : boundedRows V A X N) (n : namesRows V A f X N τ)
    (g : Generic (internalOrder (cut_order d.it.orderOn d.left)) (segment V G X)) :
    Visible (checkInclusion d.site g) (g.name τ) (ownFilter V A f (projectedHit V N G)) := by
  have v : namesRows V A f d.site.carrier N τ := by
    rw [Stage.site,graph_carrier]
    exact n
  apply rows_visible v
  intro p _
  exact Set.ext_iff.mp (h.cut G).symm p

theorem Reindex.before_move [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (a₀ : V.mem a A) (s : Cut V P a Q)
    {d : Cross.Stage V P L T D₀ X Y (V.app f a)}
    (r : preparedAt V P L A a Q X b N F) (n : namesRows V A f X N τ)
    (m : V.mem u X) (i : V.atPair L u b) (j : V.atPair L u t)
    (ft : V.atPair F p t) (pr : Bank13B2.Prefix V p a x) :
    recordsBefore d.site U f Q L τ u x := by
  intro I g y
  obtain ⟨l,e⟩ := (d.left _).mp m
  obtain ⟨_,h,rfl,z⟩ := lift_given d.it d.here d.left g l (earlier_prefix d.it l e) y
  have z₀ := h.weaker _ z _ ⟨l,((d.left _).mp r.1).1,i⟩
  have z₁ := h.weaker _ z _ ⟨l,((d.left _).mp (r.2.2.1.pair ft).2).1,j⟩
  obtain ⟨v,_,e₀⟩ := r.2.2.2 d.it.orderOn _ h z₀
  have x₁ := e₀ _ ⟨_,z₁,ft⟩ _ pr
  exact ⟨_,w.own_rows a₀ s v,before_visible (d := d) r.2.1 n g,
    (own_iff w.pick.1.c (v.inside _ x₁).1).mpr x₁⟩

end IU13B2.Dyadic.InternalTree.Loom
