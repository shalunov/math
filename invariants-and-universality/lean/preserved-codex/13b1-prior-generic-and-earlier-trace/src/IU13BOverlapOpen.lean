import IU13BOverlapForce

namespace IU13B1.Overlap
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


def Opens (Ω : IU11121.Forcing.Order V.toSets) (A₀ : Stock V)
    (Rel : Set V.obj → Set V.obj → Prop) (p : V.obj) :=
  ∃ c, Triple A₀ c ∧ ∀ {F}, Generic (tripleOrder A₀) F → c ∈ F →
    ∃ G, Generic Ω G ∧ p ∈ G ∧ Rel G F

def Insists (Ω : IU11121.Forcing.Order V.toSets) (A₀ : Stock V)
    (Rel : Set V.obj → Set V.obj → Prop) (p : V.obj) :=
  ∀ {Z F}, Generic Ω Z → p ∈ Z → Generic (tripleOrder A₀) F → Rel Z F →
    ∀ c ∈ F, ∃ q ∈ Z, Refines Ω q p ∧ ∀ {G}, Generic Ω G → q ∈ G →
      ∃ Y, Generic (tripleOrder A₀) Y ∧ c ∈ Y ∧ Rel G Y

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ V₀ ρ₀ p₀ c₀ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v' : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (m : Mounted s₀ X Y U H) (link : Link s₀ g A₀ V₀ ρ₀)
variable {Z' F' : Set (s₀.world g).obj}

include sys m link d₀ i v₀ in
theorem opened [Countable V.obj] (h : (s₀.world g).mem p₀ Y₀) :
    let K := s₀.world g
    let O := internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) v')
    let Rel := fun Z F => Pull K V₀ ρ₀ F = Motion.View K V₀ Z
    Opens O A₀ Rel p₀ ∧ Insists O A₀ Rel p₀ := by
  intro K O Rel
  exact ⟨wide_cone sys s₀ g A₀ k₀ d₀ i v' v₀ m link h,
    fun z hp y eq _ hc => fix_slot s₀ g A₀ k₀ d₀ i v' v₀ m link z hp y eq hc⟩

end IU13B1.Overlap
