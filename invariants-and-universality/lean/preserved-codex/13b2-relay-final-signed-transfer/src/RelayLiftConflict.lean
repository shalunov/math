import RelayLiftTables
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

theorem Reindex.lift_conflict [Countable V.obj]
    {k' χ' H' D' σ : V.obj}
    (w : Reindex V P L k χ H A U f D forms)
    (w' : Reindex V P L k' χ' H' A₁ U₀ f₀ D' liftForms)
    (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    {U₂ : V.obj} (o : Mounted s N₀ Y₀ U₂ S₀)
    (cmp : ComparisonHull V P L H A U f forms footprint)
    (cmp' : ComparisonHull V P L H' A₁ U₀ f₀ liftForms footprint)
    (aux : ComparisonHull V P L H' A₁ U₀ f₀ liftForms [ciOffer.choose])
    (req : ∀ θ ∈ priorRequests, θ ∈ liftForms)
    (tables : cleanTables V P L A U f q K A₁) (slots : oldSlots V P L A U f A₁)
    (old : V.mem A A₁) (z : V.mem U A₁) (k₀ : V.mem K A₁)
    (j₀ : V.mem (V.app f V.omegaTwo) A₁) (j₁ : V.sub (V.app f V.omegaTwo) A₁)
    (cut : Cut V P (V.app f V.omegaTwo) Y)
    (data : Written (Cross.graph sys.iter.orderOn) A f Y K p q τ α σ X Z)
    (forward : ∀ I, Generic (internalOrder (cut_order sys.iter.orderOn cut)) I → q ∈ I →
      LocalFilter V P L A (projectedHit V K I) ∧ p ∈ projectedHit V K I)
    (rejected : rejectedBy (Cross.graph (cut_order sys.iter.orderOn cut)) Q₀ R₀ B b α q r x y)
    (r₀ : V.mem r A₁) (q₀ : V.mem q A₁) (a₀ : V.mem α A₁) (s₀ : V.mem σ A₁)
    (failure : ∀ I, LocalFilter V Y L A₁ I → r ∈ I → ∀ E : ZFCModel.{0}, ∀ e : Inclusion V E,
        ∀ G₀, Visible e G₀ (ownFilter V A₁ f₀ I) → failureIn V A₁ f₀ B b Q₀ R₀ x y α r I e G₀)
    (trace : TraceCondition (Cross.graph sys.iter.orderOn) Q₀ R₀ B b τ p) : False := by
  obtain ⟨ρ,d,K₁,ν,clock,_,inv,d₀,_,_,plan,h⟩ :=
    w.aligned_return sys w' req j₁ j₀ cut rejected.1.1 r₀
  obtain ⟨G,g,din⟩ := generate (internalOrder sys.iter.orderOn) d₀
  obtain ⟨l,rIn,v⟩ := h G g din
  have t := l.weak _ rIn _ q₀ data.start rejected.1.2.2
  have c := w'.pick.1.c
  have board := board_exists c w'.high liftRows (cut_order sys.iter.orderOn cut)
    (w'.pick.1.cuts _ _ j₀ cut).1 w'.pick.1.oldOrder l
  obtain ⟨oldG,eq,vis⟩ := w.composite w' sys cmp aux liftInter tables slots old z k₀ j₀ j₁ cut
    data.bounded g board t clock inv plan din σ data.name s₀ (fun _ g i => (forward _ g i).1) v
  have pOld := board.grab_one (c.hull.elements _ old w.pick.1.c.hull.count _ data.point)
    k₀ t (fun _ i h => (forward _ i h).2)
  have pG : p ∈ G := (show p ∈ Reading.Trace V A G from eq ▸ pOld).2
  have same := w.same_real w' sys cut j₀ g a₀ data l oldG eq pOld v vis
  obtain ⟨_,root,_,sign,_⟩ := failure _ l rIn _ _ _ v
  have root' := w'.returns_root cmp' s o liftInter (w.time_in w.height (.inr rfl)) j₀
    (own_height w.pick.1.c w.height).2.1 cut g l clock plan din root
  rw [same] at sign
  have normal := (trace.2 g pG).2 _ _ rejected.2.1 rejected.2.2.1 root'
  exact iff_not_self (normal.trans sign)

end IU13B2.Dyadic.InternalTree.Loom
