import RelayPlaneProduct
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

def closedBT (V : ZFCModel.{0}) :=
  ∀ A, (∀ t, V.mem t A → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y) →
    vertical V A → closedTests V A → planeBorel V A

theorem closedBT.binary (b : closedBT V) : binaryBT V :=
  fun A p e t => b A p e (closedTests.cantor t)

theorem comparisonGame.conclusion [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (hc : CH V) (t : DyadicAgreement (extension M g)) (b : deltaGames (extension M g)) :
    closedBT (extension M g) :=
  fun _ u e a => comparisonGame.plane t a e (closedTests.project sys hc M g a e) b u

def undeterminedComparison (V : ZFCModel.{0}) (A : V.obj) :=
  ∃ π f g R, ∃ β : Prop, Grid V π ∧ splitChart V π f g ∧
    V.Rel (C V) (C V) R (comparisonGame V π A f g β) ∧ deltaTwoPair V R ∧ ¬won V R

theorem comparisonGame.obstruction (t : DyadicAgreement V) (a : closedTests V A)
    (e : vertical V A) (h : mountedSigns V A)
    (u : ∀ t, V.mem t A → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y)
    (no : ¬planeBorel V A) : undeterminedComparison V A := by
  obtain ⟨π,d⟩ := grid_exists V
  obtain ⟨f,g,k⟩ := splitChart.obtain_maps d
  by_contra bad
  have lead (β : Prop) :
      ∃ s, leadPlay V s ∧ ∀ y, V.mem y (C V) → comparisonGame V π A f g β (V.app s y) y := by
    obtain ⟨R,r⟩ := comparisonGame.code π A k.1 k.2.1 β
    have w : won V R := Classical.byContradiction fun w =>
      bad ⟨π,f,g,R,β,d,k,r,comparisonGame.delta d h k.1 k.2.1 r,w⟩
    rcases w with ⟨s,p,w⟩|⟨s,p,w⟩
    · exact ⟨s,p,fun _ i => (r.2 _ _ (p.1.2 _ i).1 i).mp (w _ i)⟩
    exact (comparisonGame.reply d t a e k.1 k.2.1 r p w).elim
  obtain ⟨_,p⟩ := V.cartesian (C V) (C V)
  obtain ⟨_,m⟩ := joined.exists d p
  obtain ⟨_,x,i⟩ := lead True
  obtain ⟨_,y,j⟩ := lead False
  apply no
  apply m.plane d p (fun _ q => (p _).mpr (u _ q)) k
  apply souslin_event d x.continuous y.continuous
  · exact fun _ b => (iff_of_eq (iff_true _)).symm.trans (i _ b).symm
  exact fun _ b => (iff_of_eq (iff_false _)).symm.trans (j _ b).symm

end IU13B2.Dyadic.InternalTree.Loom
