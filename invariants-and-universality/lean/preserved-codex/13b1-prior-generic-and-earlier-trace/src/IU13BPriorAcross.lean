import IU13BPriorVote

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


theorem across {Ω₂ : IU11121.Forcing.Order W'.toSets}
    (M : Presentation Ω) (g : Generic Ω G)
    (e : Inclusion V W') {G₂ : Set W'.obj} (B : Presentation Ω₂) (z₂ : Generic Ω₂ G₂)
    (ι : Inclusion (extension B z₂) (extension M g)) (s' : Function.Surjective ι.j)
    (j' : ∀ x, ι.j ((checkInclusion B z₂).j (e.j x)) = (checkInclusion M g).j x)
    (f' : ι.j (filterObj B z₂) = filterObj M g)
    {b' : Prop} (v' : Vote M g i u b') : Vote B z₂ (e.j i) (e.j u) b' := by
  intro F ini
  have ht := initial_up ι ini
  rw [f',j' i] at ht
  obtain ⟨k,l⟩ := v' _ ht
  constructor
  · intro stock
    obtain ⟨stock'⟩ := stock_exists (extension M g)
    apply (onto_valid ι s' stock stock' _).mpr
    rw [interpret_lift,j' u]
    exact k stock'
  refine Iff.trans (slot_up ι).symm ?_
  rw [f',j' i,j' u]
  exact l

def Verdict (M : Presentation Ω) (g : Generic Ω G) (a : V.obj) :=
  ∀ p, V.mem p M.carrier →
    (p ∈ G → ∀ i u, V.atPair p i u → Vote M g i u True) ∧
    (p ∉ G → ∃ i u, V.atPair p i u ∧ ¬V.mem i a ∧ Vote M g i u False)

end IU13B1.Prior
