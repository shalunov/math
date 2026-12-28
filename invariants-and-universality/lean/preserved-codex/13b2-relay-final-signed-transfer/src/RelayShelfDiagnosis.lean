import RelayShelfDistinct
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

variable {r t : GraphReader V} {σ : Fin 24 → V.obj}
variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}

def digitSign (V : ZFCModel.{0}) (π z a b c d : V.obj) (α : Plate V) (l : List Formula)
    (x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧
      ((pairReal V π c x y ∧ (pairReal V π d x y ↔ β)) ∨
        (¬pairReal V π c x y ∧ robustDigits V (certifiedProbe (registered V π z) β)
          (sliceLaws ++ l) fullQueries α π z x y β)))

def matchesSigns (V : ZFCModel.{0}) (A π z a b c d : V.obj) (α : Plate V) (l : List Formula) :=
  ∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
    (V.atPair A x y ↔ β) ↔ digitSign V π z a b c d α l x y β

theorem calibrated.diagnose [Countable V.obj] {α : Plate V}
    (k : calibrated N' r A π z a b c d)
    (h : signedPanel V fullQueries π S N'.carrier N'.edges (refArgs V r π z) α)
    (u : exposedTape sys c₀ N' r) (f : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (w : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (b' : testsAt N' r π z l) :
    (∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
      (V.atPair A x y ↔ β) → digitSign V π z a b c d α l x y β) ∧
    (matchesSigns V A π z a b c d α l ∨
      ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ ¬ pairReal V π a x y ∧ ¬ pairReal V π c x y ∧
        ∃ β : Prop, ¬ (V.atPair A x y ↔ β) ∧ codedPossible N' r π z x y (¬ β) ∧
        obstructionAt sys c₀ N' r S π z x y β l) := by
  obtain ⟨g,n,_,_,_,_,z₀⟩ := k
  have step (x y) (i : V.mem x (C V)) (j' : V.mem y (C V)) (β : Prop) (t : V.atPair A x y ↔ β) :
      digitSign V π z a b c d α l x y β := by
    rcases (z₀ x y i j' β).mp t with k' | ⟨a',e|⟨b₀,t'⟩⟩
    · exact .inl k'
    · exact .inr ⟨a',.inl e⟩
    exact .inr ⟨a',.inr ⟨b₀,robust_needed h w g n i j' v b' t'⟩⟩
  refine ⟨step,or_iff_not_imp_right.mpr ?_⟩
  intro no x y i j' β
  refine ⟨step _ _ i j' β,?_⟩
  rintro (a'|⟨a',e|⟨b₀,t'⟩⟩)
  · exact (z₀ _ _ i j' _).mpr (.inl a')
  · exact (z₀ _ _ i j' _).mpr (.inr ⟨a',.inl e⟩)
  by_contra bad
  have neg : V.atPair A x y ↔ ¬ β := by
    exact ⟨fun y₀ n₀ => bad ⟨fun _ => n₀,fun _ => y₀⟩,fun n₀ => by
      by_contra k'
      exact bad ⟨fun z' => (k' z').elim,fun y₀ => (n₀ y₀).elim⟩⟩
  have q' := ((z₀ _ _ i j' _).mp neg).resolve_left (fun z' => a' z'.1)
  have m' := q'.2.resolve_left (fun z' => b₀ z'.1)
  exact no ⟨x,y,i,j',a',b₀,β,bad,m'.2,no_lift h u f v j w m g n i j' t'
    (fun y₀ => bad ((z₀ _ _ i j' β).mpr (.inr ⟨a',.inr ⟨b₀,y₀⟩⟩)))⟩

end IU13B2.Dyadic.InternalTree.Loom
