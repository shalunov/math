import RelayGamePlay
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

theorem leadPlay.continuous (h : leadPlay V s) : ContinuousBits V s :=
  ⟨h.1,fun _ n => ⟨_,n,h.2 _ n⟩⟩

theorem replyPlay.continuous (h : replyPlay V s) : ContinuousBits V s :=
  ⟨h.1,fun _ n => ⟨_,V.laws.infinity.1.2 _ n,h.2 _ n⟩⟩

theorem comparisonGame.reply (d : Grid V π) (t : DyadicAgreement V) (a : closedTests V A)
    (e : vertical V A) (u : BorelMap V f) (v : BorelMap V g)
    (r : V.Rel (C V) (C V) R (comparisonGame V π A f g β))
    (p : replyPlay V s) (w : ∀ x, V.mem x (C V) → ¬V.atPair R x (V.app s x)) : False := by
  have b := continuous_borel p.continuous
  obtain ⟨_,l,k⟩ := compose b u
  obtain ⟨_,m,j⟩ := compose b v
  apply no_hard_pair d t a e _ _ (¬β)
  refine ⟨l,m,?_⟩
  intro x h
  have n : ¬comparisonGame V π A f g β x (V.app s x) :=
    mt (r.2 _ _ h (p.1.2 _ h).1).mpr (w x h)
  unfold comparisonGame at n
  rw [k _ h,j _ h]
  tauto

theorem comparisonGame.lead (d : Grid V π) (t : DyadicAgreement V) (a : closedTests V A)
    (e : vertical V A) (h : mountedSigns V A) (u : BorelMap V f) (v : BorelMap V g)
    (b : deltaGames V) (β : Prop) :
    ∃ s, leadPlay V s ∧ ∀ y, V.mem y (C V) → comparisonGame V π A f g β (V.app s y) y := by
  obtain ⟨R,r⟩ := comparisonGame.code π A u v β
  rcases b R r.1 (comparisonGame.delta d h u v r) with ⟨s,p,w⟩|⟨s,p,w⟩
  · exact ⟨s,p,fun _ i => (r.2 _ _ (p.1.2 _ i).1 i).mp (w _ i)⟩
  exact (comparisonGame.reply d t a e u v r p w).elim

theorem comparisonGame.borel (d : Grid V π) (t : DyadicAgreement V) (a : closedTests V A)
    (e : vertical V A) (h : mountedSigns V A) (u : BorelMap V f) (v : BorelMap V g)
    (b : deltaGames V) :
    Event V (fun y => V.atPair A (V.app f y) (V.app g y)) := by
  obtain ⟨_,p,j⟩ := comparisonGame.lead d t a e h u v b True
  obtain ⟨_,q,k⟩ := comparisonGame.lead d t a e h u v b False
  apply souslin_event d p.continuous q.continuous
  · exact fun _ x => (iff_of_eq (iff_true _)).symm.trans (j _ x).symm
  intro y m
  exact (iff_of_eq (iff_false _)).symm.trans (k _ m).symm

end IU13B2.Dyadic.InternalTree.Loom
