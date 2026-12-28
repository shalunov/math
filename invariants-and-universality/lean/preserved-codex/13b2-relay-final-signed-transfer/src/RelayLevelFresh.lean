import RelayLevelBounds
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

noncomputable def mountedSite (o : OrderOn V P L) : Presentation (internalOrder o) :=
  ⟨P,(Cross.graph o).edges,fun _ => Iff.rfl,(Cross.graph o).edge⟩

theorem site_edges (o : OrderOn V P L) (h : hasEdges V P L T D f) :
    hasEdges V (mountedSite o).carrier (mountedSite o).edges T D f := by
  intro p q x v m n k
  exact h p q x v m n (((mountedSite o).edge p q).mp k).2.2

theorem fresh_mov [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i X) (w : V.Map f V.omegaTwo V.omegaTwo) :
    MovingSide (mountedSite (cut_order sys.iter.orderOn c)) T D₀ f i := by
  refine ⟨⟨_,blank_at sys.iter c⟩,h.ord,fun p m => ((c _).mp m).2,?_,?_,
    site_edges _ (section_edges sys.iter c f)⟩
  · intro G b
    obtain ⟨I,t,rfl⟩ := extend_level sys.iter h c b
    exact actual_initial sys t c h.ord b (filter_mem _ b)
  intro G b p m
  exact full_passive _ (fun _ n => ⟨_,(w.2 _ (h.sub _ (((c p).mp m).2 _ n))).2⟩) _

theorem level_permit (it : Iteration V P L T D₀) (c : Cut V P i X) (d : Cut V P x Q)
    (o : V.Ordinal x) (m : V.mem p X) (k : V.atPair p x v) :
    ∃ t, V.mem t Q ∧ Bank13B2.Prefix V p x t ∧ V.atPair T t (V.ordered x v) := by
  have z := ((c p).mp m).1
  obtain ⟨r,_,n,rfl,l⟩ := ((it.conditions p).mp z).2 x v k
  exact ⟨r,(d _).mpr ⟨prefix_condition it z o n,prefix_early n⟩,n,l⟩

end IU13B2.Dyadic.InternalTree.Loom
