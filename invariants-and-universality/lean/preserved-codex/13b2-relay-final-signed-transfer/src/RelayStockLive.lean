import RelayStockMounted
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem Serviced.live_votes (h : Serviced V U J B R)
    (v : deckVotes V U J B R π Z k) (b : V.mem π U) (z : V.mem Z U) (t : V.mem k U)
    (j : V.mem J V.omegaTwo) (x : V.mem i J) (p : Cut V B i A) (q : Cut V B (V.succ i) C₀) :
    ∃ H, oldSupply V U C₀ H ∧
      ∀ {O : IU11121.Forcing.Order V.toSets}, ∀ M : Presentation O, ∀ {G}, ∀ g : Generic O G,
      let e := checkInclusion M g
      let E := extension M g
      ∀ L' D F, edgeCut V R A L' → forcingPair E (e.j U) D (e.j A) (e.j L') F →
        verifiedSection E D (e.j π) E.omega E.empty (e.j i) (e.j A) (e.j C₀)
          (e.j R) (e.j Z) (e.j k) F (e.j H) := by
  have y := next_within j x
  obtain ⟨A',L',u,w,c,d,_,a⟩ := h.slices _ (.inl x)
  obtain ⟨C',_,r,_,c',_⟩ := h.slices _ y
  obtain rfl := Rise.cut_unique p c
  obtain rfl := Rise.cut_unique q c'
  have n := h.transitive _ h.length _ x
  have m : V.mem (V.succ i) U := y.elim (h.transitive _ h.length _) (fun e => e.symm ▸ h.length)
  obtain ⟨H,l,f⟩ := housing_inside h.transitive n r v.1
  have vote := v.2 _ _ _ _ _ _ n m u r w l.1 ⟨x,rfl,p,q,d,f⟩
  have s := beamInside (h.transitive _ h.carrier _ h.blank) b n u r h.order z t l.1
  refine ⟨H,l,?_⟩
  intro O M G g e E L'' D F d' a'
  have eq : L'' = L' := V.laws.ext _ _ fun y => (d' y).trans (d y).symm
  subst L''
  exact vote.on_projection a s M g _ _ a'

end IU13B2.Dyadic.InternalTree.Loom
