import RelayProbeRelation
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

def groundReader (M : Presentation O) (r : GraphReader V) (A : V.obj) :=
  ∃ π z a b s, Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    checkArgs M r π z s ∧
    ∀ β, ∃ R, V.Rel (C V) (C V) R (fun x y => markedGround V M.carrier M.edges π a b s x y β) ∧
      ∀ x y, V.mem x (C V) → V.mem y (C V) →
        (V.atPair R x y ↔ (V.atPair A x y ↔ β)) ∧
        (V.atPair R x y ↔ markedPossible M r π z a b x y β)

theorem ground_reader [Countable V.obj] (M : Presentation O) {r : GraphReader V}
    (h : readsGraph M r Q₀ R₀ p q τ) (d : definedByReader M r A) : groundReader M r A := by
  obtain ⟨π,z,a,b,l,w,i,j,e⟩ := d
  obtain ⟨s,c⟩ := check_args M r π z
  refine ⟨π,z,a,b,s,l,w,i,j,c,?_⟩
  intro β
  obtain ⟨R,m⟩ := marked_relation V M.carrier M.edges π a b s β
  refine ⟨R,m,?_⟩
  intro x y u v
  have q₀ := (m.2 _ _ u v).trans (marked_iff M r c h a b x y β).symm
  refine ⟨q₀.trans ?_,q₀⟩
  by_cases hit : β
  · rw [iff_true_intro hit,iff_true]
    exact (e x y u v).1.symm
  rw [eq_false hit,iff_false]
  exact (e x y u v).2.symm

theorem reader_ground [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (m : jointReader sys A D f Q₀ R₀) :
    ∃ J Q, V.mem J V.omegaOne ∧ V.mem V.empty J ∧ Count V J ∧
      ∃ c : Cut V P J Q, let M := Cross.graph (cut_order sys.iter.orderOn c)
      ∃ τ p r q, TraceCondition M Q₀ R₀ A f τ p ∧ readsGraph M r Q₀ R₀ p q τ ∧ groundReader M r A := by
  obtain ⟨J,Q,i,j,k,c,τ,p,r,q,h,g,n,_⟩ := m
  exact ⟨J,Q,i,j,k,c,τ,p,r,q,h,g,ground_reader _ g n⟩

end IU13B2.Dyadic.InternalTree.Loom
