import IU13BProjectionIndiscernibles

namespace IU13B1.Motion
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

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}


/-- One step in the internal recursion, with a single stem at the indicated row. -/
def Advance (V : ZFCModel.{0}) (P Q N w u v : V.obj) :=
  ∃ n p q s, u = V.ordered n p ∧ v = V.ordered (V.succ n) q ∧
    V.atPair w n s ∧ V.sub p q ∧ InternalTree.Resolved V P Q N s q

/-- The separation instances used below involve only the candidate's sets.
The union clause is countable union of a sequence of countable relations'
domains. Finite sets in the candidate have internal injections into omega. -/
structure Cuts (V : ZFCModel.{0}) (T : V.obj) : Prop where
  finite : ∀ {J}, V.mem J T → FiniteSet V J → SmallIn V T J
  domains : ∀ {f R}, V.mem f T → V.Map f V.omega R →
    (∀ n, V.mem n V.omega → ∃ X, SmallIn V T X ∧ ∀ x, V.mem x X ↔ Has V (V.app f n) x) →
    ∃ X, SmallIn V T X ∧ ∀ x, V.mem x X ↔ ∃ n, V.mem n V.omega ∧ Has V (V.app f n) x
  rows : ∀ {P f}, V.mem P T → V.mem f T →
    ∃ R, V.mem R T ∧ V.Rel V.omega P R (fun n p => V.atPair f n (V.ordered n p))
  rangeSet : ∀ {P f}, V.mem P T → V.mem f T →
    ∃ H, V.mem H T ∧ ∀ p, V.mem p H ↔ V.mem p P ∧ ∃ n, V.mem n V.omega ∧ V.atPair f n p
  moves : ∀ {P Q N w K}, V.mem P T → V.mem Q T → V.mem N T → V.mem w T → V.mem K T →
    ∃ R, V.mem R T ∧ V.Rel K K R (Advance V P Q N w)
  allRows : ∀ {P Q N S}, V.mem P T → V.mem Q T → V.mem N T → V.mem S T →
    ∃ R, V.mem R T ∧ ∀ a, V.mem a R ↔ V.mem a P ∧ ∀ s, V.mem s S →
      InternalTree.Resolved V P Q N s a
  heads : ∀ {P Q N a}, V.mem P T → V.mem Q T → V.mem N T → V.mem a T →
    ∃ B, V.mem B T ∧ ∀ q, V.mem q B ↔ V.mem q Q ∧ InternalTree.Support V P N a q
  flip : ∀ {P Q D}, V.mem P T → V.mem Q T → V.mem D T →
    ∃ N, V.mem N T ∧ V.Rel Q P N (fun q p => V.atPair D p q)
  asks : ∀ {P E D}, V.mem P T → V.mem E T → V.mem D T →
    ∃ L, V.mem L T ∧ ∀ p, V.mem p L ↔ V.mem p P ∧ (V.mem p D ∨ ∀ r, V.atPair E r p → ¬V.mem r D)

end IU13B1.Motion
