import RelayAlignOffer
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

theorem Reindex.align_entry [Countable V.obj]
    {forms' : List Formula} {k' χ' H' D' : V.obj}
    (w : Reindex V P L k χ H A U f D forms)
    (w' : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    {s : Cross.Stage V P L T D₀ Q R a} {d : Cross.Stage V P L T D₀ X Y b}
    (o : Mounted s N₀ Y₀ Q₀ S₀) {N' Y' Q' S' : V.obj} (o' : Mounted d N' Y' Q' S')
    (aux : ComparisonHull V P L H' A₁ U₀ f₀ forms' [ciOffer.choose])
    (cmp : ComparisonHull V P L H A U f forms footprint)
    (a₀ : V.mem a A) (j : V.mem b A₁) (z : V.mem U A₁) (z' : V.mem S A₁)
    (slot : V.Rel U U S (oldSlot V A f R L a p)) (ti : V.mem τ A₁)
    (sig : oneSignal V A U R L a f τ X Y b B V.omega V.empty p t)
    (res : Rise.Restricted V L X B) (t₀ : V.mem t Y) (p₁ : V.mem p R)
    (g : Generic (internalOrder s.it.orderOn) G)
    (n : LocalFilter V X L A₁ I) (m : namesRows V A f X N τ)
    (u : LocalFilter V Q L A (projectedHit V N I))
    (sub : ∀ x, x ∈ projectedHit V N I → x ∈ G)
    {W : Stock (s.world g)} {B' : (s.world g).obj}
    (v : Visible (checkInclusion s.site (s.before g)) B' (ownFilter V A₁ f₀ I))
    (hit : t ∈ raisedFilter V A₁ Y L b I (s.world g)
      (localValue (checkInclusion s.site (s.before g)) B' f₀) (s.active g W)) : p ∈ G := by
  obtain ⟨i,h,r⟩ := w.outer_offer w' o' aux j z z' slot ti sig res t₀ n v hit
  have c := w.pick.1.c
  have c' := w'.pick.1.c
  obtain ⟨q,_,k,l⟩ := w'.pick.1.cuts _ _ j d.left
  have base := w'.cut_slice d.left d.it.orderOn (l.showOrder (cut_order d.it.orderOn d.left)) q k n
  have v' := base.row_value v w'.prod w'.pick.2.1 q ti m c.maps.1
    (c'.hull.elements _ z c.count) (matched_universe c' z c.transitive c.count).2
  have a' : Matched (s := s) g _ _ _ _ _ _ _ _ _ _ :=
    ⟨⟨cmp,w.pick.2.1,w.high,a₀,w.prod,w.own_rows a₀ s.left u,v'⟩,sub⟩
  exact a'.enters w o W p₁ slot h r

end IU13B2.Dyadic.InternalTree.Loom
