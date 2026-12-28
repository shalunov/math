import IU13BGapEarlier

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

variable (ordr : OrderOn V P L) (pr : Projections V P L) (gl : ByEntries ordr)
    (sub : V.sub t V.omegaTwo) (lim : NoLast V t) (bound : ∀ p, V.mem p P → early V p t)


variable (inc : ∀ p ∈ G, V.mem p A ∧ V.mem p P)
    (down : ∀ p ∈ G, ∀ i, V.mem i t → ∀ x, Bank13B2.Prefix V p i x → x ∈ G)
    (ef : EarlierFilters V P L t A G)


include pr gl sub lim bound inc down ef in
theorem filter_limit [Countable V.obj] (old : V.mem P A)
    (cls : Reading.ClosedPrefixes V A) (all : V.sub t A)
    (tests : ContainsTests V P L t A)
    (up : ∀ p, V.mem p A → V.mem p P →
      (∀ i, V.mem i t → ∀ x, Bank13B2.Prefix V p i x → x ∈ G) → p ∈ G)
    (hits : Reading.Hits V P L A G) :
    Reading.LocalFilter V P L A G := by
  have al := together_below pr sub inc down ef
  obtain ⟨x,h,_,_⟩ := hits _ old ⟨fun _ u => u,fun _ u => ⟨_,u,ordr.refl _ u⟩⟩
  refine ⟨inc,⟨_,h⟩,?_,fun _ a _ b =>
    together ordr pr gl sub lim bound tests inc al hits a b,hits⟩
  intro p pg q qa qp le
  apply up q qa qp
  intro i m y qy
  obtain ⟨Q,ct⟩ := cut_exists V P i
  obtain ⟨x,px⟩ := prefix_exists V p i
  have mp := (inc _ pg).2
  have g := pr.restrict _ (sub _ m) _ _ mp px
  have a := pr.restrict _ (sub _ m) _ _ qp qy
  have hx : x ∈ segment V G Q :=
    ⟨down _ pg i m _ px,(ct _).mpr ⟨g.1,prefix_early px⟩⟩
  have yq := (ct _).mpr ⟨a.1,prefix_early qy⟩
  have xy := g.2.2.1 _ a.1 (prefix_early qy) (ordr.transitive _ _ _ mp qp a.1 le a.2.1)
  exact ((ef i m Q ct).weak _ hx _ (cls _ _ _ qa (all i m) qy) yq xy).1

end IU13B1.Gap
