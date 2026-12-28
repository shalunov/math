import IU13BGapList

namespace IU13B1.Gap
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior


/-- Conditions can be reconstructed at a limit in both the order and the
    actual generic. The latter implication need not hold in a general order. -/
def ByEntries (ordr : OrderOn V P L) :=
  (∀ p q, V.mem p P → V.mem q P →
    (∀ x w, V.atPair q x w → ∃ r, V.mem r P ∧ V.atPair L p r ∧ V.atPair r x w) →
      V.atPair L p q) ∧
    ∀ {G}, Generic (internalOrder ordr) G → ∀ p, V.mem p P → ThroughSupport V G p → p ∈ G

theorem assemble (it : Iteration V P L T D)
    (p₀ : V.mem p P) (q₀ : V.mem q P)
    (all : ∀ x w, V.atPair q x w → ∃ r, V.mem r P ∧ V.atPair L p r ∧ V.atPair r x w) :
    V.atPair L p q := by
  apply (it.order _ _ p₀ q₀).mpr
  intro x w e
  obtain ⟨r,m,u,y⟩ := all _ _ e
  exact (it.order _ _ p₀ m).mp u _ _ y

theorem short_entries [Countable V.obj] (sys : System V P L T D φ ψ)
    (ct : Cut V P t J) (ht : V.mem t V.omegaTwo) :
    ByEntries (cut_order sys.iter.orderOn ct) := by
  constructor
  · intro p q mp mq all
    apply assemble sys.iter ((ct _).mp mp).1 ((ct _).mp mq).1
    intro x w e
    obtain ⟨r,m,u,y⟩ := all _ _ e
    exact ⟨r,((ct _).mp m).1,u,y⟩
  intro G g p m u
  obtain ⟨Z,z,rfl⟩ := enlarge_filter sys.iter ht ct g
  exact ⟨(support_test sys z ((ct _).mp m).1).mpr (fun i v x pr => (u _ v x pr).1),m⟩

end IU13B1.Gap
