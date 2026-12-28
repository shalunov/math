import RelayFreshGraph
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

theorem shorten_residual [Countable V.obj] (sys : System V P L T D₀ φ ψ) (hc : CH V)
    (s : Cross.Stage V P L T D₀ Q R a)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    {W : Stock (s.world g)} (z : Generic (tripleOrder W) (s.active g W))
    (law : DyadicTables T D₀ a s.site (s.before g) W)
    (l : Inclusion (Ext (factor_first z)) (extension M g))
    {B D f X Y U F i π K : (s.world g).obj} {n m : (Ext (factor_first z)).obj}
    {t : (extension M g).obj}
    (h : signedResidual s M g j z l B D f n m t)
    (v : vertical (s.world g) B) (r : Circuit (s.world g) X Y U F) (u : (s.world g).mem i X)
    (q : Grid (s.world g) π) (c : compiled (s.world g) X Y K π i f) (w : constraints (s.world g) D)
    (b : (s.world g).Map f (C (s.world g)) D) :
    let E := s.world g
    ∀ {P' L' S K' : E.obj} {φ' ψ' : Formula}, ∀ sys' : System E P' L' S K' φ' ψ',
      ∀ {Q' R' : E.obj}, ∀ s' : Cross.Stage E P' L' S K' Q' R' E.empty,
        ∀ {N' Y' U' S' : E.obj}, Mounted s' N' Y' U' S' →
          jointReader sys' B D f Q' R' := by
  intro E P' L' S K' φ' ψ' sys' Q' R' s' N' Y' U' S' m'
  have : Countable E.obj := extension_countable s.site (s.before g)
  obtain ⟨_,r₀,b₀,_,_,_,_,_,_,l',_,p,bank,_,_,hit,_⟩ := h
  obtain ⟨_,y,_,_,_,graph⟩ := fresh_graph sys hc s g r₀ b₀ sys' s' z law l' p b bank hit
  exact signed_short sys' s' m' v r u q c w b y graph

end IU13B2.Dyadic.InternalTree.Loom
