import RelayAlignPacket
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

theorem cutCert.extract (c : Collapse V H A U f forms)
    {s : Cross.Stage V P L T D₀ Q R a} (o : Mounted s N₀ Y₀ U₀ S₀)
    (g : Generic (internalOrder s.it.orderOn) G) (W : Stock (s.world g))
    (u : V.Map ρ A Z) (l : V.app ρ b = a)
    (j : cutCert V P L A U f ρ V.omega V.empty b p K) (k : p ∈ G)
    (m : Cut V P b X) (n : Cut V P (V.succ b) Y)
    (t₀ : V.mem t A) (y : V.mem t Y) (h : t ∈ projectedHit V K G) :
    let e := checkInclusion s.site (s.before g)
    let I := segment V (projectedHit V K G) X
    ∃ B', Visible e B' (ownFilter V A f I) ∧
      t ∈ raisedFilter V A Y L b I (s.world g) (localValue e B' f) (s.active g W) := by
  intro e I
  obtain ⟨_,_,_,_,_,_,_,N,τ,B,N',r,rfl,rfl,x,z,d,v,i,n₁,w,b₀,s₀,l₀,l₁⟩ := j
  obtain rfl := (map_at u r).symm.trans l
  obtain rfl := cut_unique x m
  obtain rfl := cut_unique z n
  obtain rfl := cut_unique d s.left
  obtain rfl := cut_unique v s.right
  have eq : projectedHit V N G = I := by
    rw [←i.cut G]
    exact projected_prior i (l₀ _ G g k) (fun _ a => (n₁.pair a.choose_spec.2).1)
  have vis := before_visible (d := s) i ((rowData_iff c.maps.1).mp w) (s.before g)
  rw [eq] at vis
  refine ⟨_,vis,(signal_correct c o b₀ s₀ g I vis W _ t₀).mpr ?_⟩
  obtain ⟨q,q₀,v⟩ := (l₁ _ G g k _ y).mp h
  exact ⟨q,⟨q₀,((show boundedRows V A _ N' from s₀.1).pair v).2⟩,v⟩

end IU13B2.Dyadic.InternalTree.Loom
