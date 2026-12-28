import RelayProbeArgs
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

def groundProbe (V : ZFCModel.{0}) (P L o : V.obj) (s : Nat → V.obj) (φ : Formula) (x y : V.obj) :=
  ∃ p u v, V.mem p P ∧ Checked V P x u ∧ Checked V P y v ∧
    overNames V φ (push p (push L (push P (push o (putTest s u v)))))

def checkArgs (M : Presentation O) (r : GraphReader V) (π z : V.obj) (s : Nat → V.obj) :=
  ∀ i, Checked V M.carrier (readArgs V r π z i) (s i)

theorem check_args (M : Presentation O) (r : GraphReader V) (π z : V.obj) :
    ∃ s, checkArgs M r π z s := by
  choose s hs using fun i => labels_total V M.carrier (readArgs V r π z i)
  exact ⟨s,hs⟩

theorem checked_test (M : Presentation O) (g : Generic O G) (r : GraphReader V)
    {s : Nat → V.obj} (h : checkArgs M r π z s)
    (k : Checked V M.carrier x u) (l : Checked V M.carrier y v) :
    g.name ∘ putTest s u v = (checkInclusion M g).j ∘ putTest (readArgs V r π z) x y := by
  funext i
  change g.name (putTest s u v i) = (checkInclusion M g).j (putTest (readArgs V r π z) x y i)
  apply (check_eq M g _).symm
  unfold putTest
  split
  · exact k
  · exact l
  · exact h _

theorem checked_probe (M : Presentation O) (g : Generic O G) (r : GraphReader V)
    {s : Nat → V.obj} (h : checkArgs M r π z s)
    (k : Checked V M.carrier x u) (l : Checked V M.carrier y v)
    (a : ∃ K b w, runs r (checkInclusion M g) K b w) (β : Prop) :
    codedRun M g r π z x y β ↔ ∃ p ∈ G,
      overNames V (probe_formula β).choose (nameEnvironment M p V.omega (putTest s u v)) := by
  refine ((instant_iff M g r a π z x y β).trans (tested_probe _ _ _ _ _ _ _ _).symm).trans ?_
  apply Iff.trans ((probe_formula β).choose_spec _ _).symm
  have q := name_truth M g (probe_formula β).choose V.omega (putTest s u v)
  erw [checked_test M g r h k l] at q
  exact q

end IU13B2.Dyadic.InternalTree.Loom
