import RelayLabelEquality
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

theorem Matched.enters [Countable V.obj] {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) I}
    {B' : (s.world g).obj} (h : Matched (s := s) g k χ H A U f D forms G B')
    (w : Reindex V P L k χ H A U f D forms)
    (o : Mounted s N₀ Y₀ U₀ S₀) (W : Stock (s.world g)) (p₁ : V.mem p R)
    (z : V.Rel U U S (oldSlot V A f R L a p))
    {y : (s.world g).obj} (i : y ∈ s.active g W)
    (t : namesOffered (s.world g) ((checkInclusion s.site (s.before g)).j U)
      ((checkInclusion s.site (s.before g)).j S) B' y) : p ∈ I := by
  obtain ⟨q,x,b,_,q₀,l,m,n,k,j,r,d⟩ := offered_witness w.pick.1.c z h.view.visible t
  rw [h.last_eq w o q₀ m n k j r] at d
  have u := ((s.right _).mp q₀).1
  have v := ((s.right _).mp p₁).1
  obtain ⟨_,_,_,tab,back,gen,_⟩ := o.evaluated g W
  have x₀ : x ∈ segment V I Q := ⟨h.included _ r,(s.left _).mpr
    ⟨(s.it.projections.restrict _ s.here _ _ u k).1,prefix_early k⟩⟩
  have f' : Fiber V a R (segment V I Q) q b := ⟨q₀,j,_,x₀,k⟩
  have g₀ := tab.names _ (permit s f')
  have b₀ := gen.weaker _ i _ ⟨gen.valid _ i,g₀,d⟩
  refine g.weaker _ ((back _ _ q₀ k).mpr ⟨x₀,?_⟩).1 _ ⟨u,v,l⟩
  intro b' r'
  rwa [←Rise.functional s q₀ j r']

end IU13B2.Dyadic.InternalTree.Loom
