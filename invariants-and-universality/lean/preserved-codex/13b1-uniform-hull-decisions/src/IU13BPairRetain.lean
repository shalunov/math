import IU13BPairUnrestricted

namespace IU13B1.PairedCuts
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

open IU13B1.Gap


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)

variable {h f₀ : V.obj}

def Regraph (M : Presentation Ω) (f x y i : V.obj) :=
  ∀ {G Z}, ∀ g : Generic Ω G, ∀ k : Generic Ω Z,
    (∀ p, early V p i → (p ∈ G ↔ p ∈ Z)) →
    ((extension M g).atPair (g.name f) (check M g x) (check M g y) ↔
     (extension M k).atPair (k.name f) (check M k x) (check M k y))

theorem restricted_graph (gr : GraphName M a I R f₀)
    (earlySlot : ∀ p, V.mem p R → early V p (V.succ a)) (hx : real V x) (hy : real V y) :
    Regraph M f₀ x y (V.succ a) := by
  intro G Z g z same
  rw [gr g _ _ hx hy,gr z _ _ hx hy]
  constructor
  · rintro ⟨p,m,k⟩
    exact ⟨_,(same _ (earlySlot p k.1)).mp m,k⟩
  rintro ⟨p,m,k⟩
  exact ⟨_,(same _ (earlySlot p k.1)).mpr m,k⟩

theorem retain [Countable V.obj] (pro : Projections V P L)
    (ii : V.mem i V.omegaTwo) (hp : V.mem p P)
    (s : Bank13B2.Prefix V p i q)
    (z' : Generic (internalOrder ordr) Z) (qz : q ∈ Z) :
    ∃ G, Generic (internalOrder ordr) G ∧ p ∈ G ∧
      ∀ b, early V b i → (b ∈ G ↔ b ∈ Z) := by
  obtain ⟨Q,ct⟩ := cut_exists V P i
  have m := (pro.restrict _ ii _ _ hp s).1
  have v := cut_generic ordr pro ii ct z'
  obtain ⟨G,g,k,u⟩ := enlarge ordr pro ii ct v hp s
    ⟨qz,(ct _).mpr ⟨m,prefix_early s⟩⟩
  refine ⟨_,g,u,?_⟩
  intro b e
  have ev : b ∈ segment V G Q ↔ b ∈ segment V Z Q := by rw [k]
  exact ⟨fun a => (ev.mp ⟨a,(ct _).mpr ⟨g.valid _ a,e⟩⟩).1,
    fun a => (ev.mpr ⟨a,(ct _).mpr ⟨z'.valid _ a,e⟩⟩).1⟩

end IU13B1.PairedCuts
