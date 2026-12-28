import IU13BPriorEarlierTrace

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


/-- Support cuts can pass through gaps of W. Only entries of this row
    in W need to be tested, and no condition needs bounded support. -/
def Sections (V : ZFCModel.{0}) (P A W : V.obj) (Z : Set V.obj) :=
  ∀ p, V.mem p P → V.mem p A → ∀ cuts : V.obj → Prop,
    (∀ i, V.mem i W → support V p i → ∃ c, cuts c ∧ V.mem i c) →
    (∀ c, cuts c → ∀ r, Bank13B2.Prefix V p c r → V.mem r P ∧ V.mem r A) →
    (p ∈ Z ↔ ∀ c, cuts c → ∀ r, Bank13B2.Prefix V p c r → r ∈ Z)

theorem sections (M : Presentation Ω) (g : Generic Ω G) (P A W β : V.obj) :
    Sections V P A W (Rows M g P A W β) := by
  intro p mp ma cuts cover closed
  constructor
  · intro hp c hc r pr
    obtain ⟨rp,ra⟩ := closed _ hc _ pr
    refine ⟨ra,rp,(pass_iff (checkInclusion M g)).mpr ?_⟩
    intro i u iw e
    exact (pass_iff (checkInclusion M g)).mp hp.2.2 _ _ iw ((restrict_pair pr _ _).mp e).1
  intro all
  refine ⟨ma,mp,(pass_iff (checkInclusion M g)).mpr ?_⟩
  intro i u iw e
  obtain ⟨c,hc,ic⟩ := cover i iw ⟨u,e⟩
  obtain ⟨r,pr⟩ := prefix_exists V p c
  exact (pass_iff (checkInclusion M g)).mp (all _ hc _ pr).2.2 i u iw
    ((restrict_pair pr _ _).mpr ⟨e,ic⟩)

end IU13B1.Gap
