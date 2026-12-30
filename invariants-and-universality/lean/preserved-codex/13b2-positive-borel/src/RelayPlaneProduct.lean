import RelayPlaneJoin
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

def planeOpen (V : ZFCModel.{0}) (X B : V.obj) :=
  V.sub B X ∧ ∀ x y, V.atPair B x y → ∃ k, V.mem k V.omega ∧
    ∀ u v, V.mem u (C V) → V.mem v (C V) → MatchesWord V x u k → MatchesWord V y v k →
      V.atPair B u v

def planeBorel (V : ZFCModel.{0}) (A : V.obj) :=
  ∃ X, V.Product (C V) (C V) X ∧ borelOn V X (planeOpen V X) A

def binaryBT (V : ZFCModel.{0}) :=
  ∀ A, (∀ t, V.mem t A → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y) →
    vertical V A → ContinuousTests V A → planeBorel V A

theorem joined.open_preimage (d : Grid V π) (p : V.Product (C V) (C V) X)
    (m : joined V π X f) (h : COpen V A) (l : Pulls V X f A B) : planeOpen V X B := by
  have q := (pulls_iff m.1).mp l
  refine ⟨fun _ b => ((q _).mp b).1,?_⟩
  intro x y w
  obtain ⟨r,t⟩ := (q _).mp w
  obtain ⟨a,b⟩ := (product_entry p _ _).mp r
  obtain ⟨k,u,v⟩ := h.2 _ t
  obtain ⟨n,i,e⟩ := address_bound d _ u
  refine ⟨n,i,?_⟩
  intro j l s o w₀ w₁
  have z := (product_entry p _ _).mpr ⟨s,o⟩
  exact (q _).mpr ⟨z,v _ (m.1.2 _ z).1 (join_prefix (m.2 _ _ a b) (m.2 _ _ s o) e w₀ w₁)⟩

theorem joined.plane (d : Grid V π) (p : V.Product (C V) (C V) X)
    (m : joined V π X f) (a : V.sub A X) (k : splitChart V π g v)
    (q : Event V (fun t => V.atPair A (V.app g t) (V.app v t))) : planeBorel V A := by
  obtain ⟨B,b,e⟩ := q
  have l : Pulls V X f B A := by
    apply (pulls_iff m.1).mpr
    intro t
    by_cases h : V.mem t X
    · obtain ⟨x,y,i,j,rfl⟩ := (p _).mp h
      have z := (m.1.2 _ h).1
      obtain ⟨u,w⟩ := k.2.2 _ _ _ i j z (m.2 _ _ i j)
      rw [and_iff_right h,e _ z]
      change V.atPair A x y ↔ V.atPair A _ _
      rw [u,w]
    exact iff_of_false (fun c => h (a _ c)) (fun c => h c.1)
  refine ⟨_,p,a,?_⟩
  intro S s t
  apply s.fromCantor m.1 _ b l
  intro O w
  obtain ⟨_,r⟩ := inverse V X f O
  exact ⟨_,t _ (joined.open_preimage d p m w r),r⟩

theorem comparisonGame.plane (t : DyadicAgreement V) (a : closedTests V A)
    (e : vertical V A) (h : mountedSigns V A) (b : deltaGames V)
    (u : ∀ t, V.mem t A → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y) :
    planeBorel V A := by
  obtain ⟨π,d⟩ := grid_exists V
  obtain ⟨_,p⟩ := V.cartesian (C V) (C V)
  obtain ⟨_,m⟩ := joined.exists d p
  obtain ⟨_,_,k⟩ := splitChart.obtain_maps d
  exact m.plane d p (fun _ q => (p _).mpr (u _ q)) k (comparisonGame.borel d t a e h k.1 k.2.1 b)

end IU13B2.Dyadic.InternalTree.Loom
