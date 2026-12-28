import RelayStockSame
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


theorem originalVote [Countable V.obj] (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (j : V.mem J V.omegaTwo)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (w : Fixtures V P L k Z)
    (h : onDeck V J N.carrier N.edges i a A C₀ R H) (π : V.obj) :
    ∃ O : IU11121.Forcing.Order V.toSets, ∃ M : Presentation O,
      M.carrier = A ∧ M.edges = R ∧ ∀ {G}, ∀ g : Generic O G,
        evaluated M g benchStatement
          (readWindow (beamArgs V.empty π i A C₀ N.edges Z k H)) := by
  obtain ⟨d,_,_,_,_,o,_,r,t,b⟩ := originalSlices sys c j N h
  let M := r.showOrder (cut_order d.it.orderOn d.left)
  refine ⟨_,M,rfl,rfl,?_⟩
  intro G g
  apply (evaluated_across M d.site g _ _ (window_finite _)).mpr
  obtain ⟨I,u,rfl⟩ := extend_cut d.it d.here d.left g
  apply beamEval
  intro e E H' a' y
  exact (t.image e).read (w.actual d.left d.right o u b a' y)

end IU13B2.Dyadic.InternalTree.Loom
