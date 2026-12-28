import IU13BPriorRegistry

namespace IU13B1.Prior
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


variable {h : V.obj}
def SupportsChoices (M : Presentation Ω) (g : Generic Ω G) (X h H F : V.obj) :=
  ∀ x y n, V.mem x X → V.mem y X → V.mem n V.omega →
    ∃ w, V.mem w X ∧ V.atPair h (V.ordered (V.ordered x y) n) w ∧
      ∀ z, Sole (extension M g) (g.name H) (g.name F) (g.name x) (g.name y)
        ((checkInclusion M g).j n) z → z = g.name w


theorem computed (M : Presentation Ω) (g : Generic Ω G)
    {S₂ f₂ A₂ : (extension M g).obj}
    (reg : Registry (extension M g) (g.name H) S₂ f₂ (g.name F))
    (ch : SupportsChoices M g X h H F) (n₀ : V.sub V.omega A)
    (pair : ∀ x y, V.mem x A → V.mem y A → V.mem (V.ordered x y) A)
    (cl : Under V A h) (names : LiftedNames M g X A A₂) :
    let E := extension M g
    ∀ x y z, E.mem x A₂ → E.mem y A₂ → E.mem x (g.name H) → E.mem y (g.name H) →
      E.mem z (g.name H) → (E.mem z S₂ ∨ E.atPair f₂ (E.ordered x y) z) → E.mem z A₂ := by
  intro E x y z hx hy i j k l
  obtain ⟨n,m,s⟩ := reg _ _ _ i j k l
  let e := checkInclusion M g
  rw [←e.natural] at m
  obtain ⟨r,t,rfl⟩ := (e.members _ _).mp m
  obtain ⟨u,mu,ua,rfl⟩ := (names _).mp hx
  obtain ⟨v,mv,va,rfl⟩ := (names _).mp hy
  obtain ⟨w,mw,a,b⟩ := ch u v r mu mv t
  exact (names _).mpr ⟨w,mw,cl _ _ (pair _ _ (pair _ _ ua va) (n₀ _ t)) a,(b z s).symm⟩

end IU13B1.Prior
