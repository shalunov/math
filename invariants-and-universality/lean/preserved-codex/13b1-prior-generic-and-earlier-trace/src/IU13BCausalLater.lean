import IU13BCausalShort

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}

include tr in
theorem lift_tape (g : Generic Ω' G) (z : Generic Ω₁ Z) (m : Spells M₁ T ν)
    (r₀ : segment V Z B₀.carrier = G) :
    ∃ e : Inclusion (extension B₀ g) (extension M₁ z),
      (∀ x, e.j ((checkInclusion B₀ g).j x) = (checkInclusion M₁ z).j x) ∧
      e.j (g.name σ) = z.name ν := by
  subst G
  obtain ⟨e,r,_,_⟩ := segment_inclusion M₁ z B₀ g
  refine ⟨e,r,same_word B₀ M₁ g z e r (tr.realName.word g).1 (m z).1 ?_⟩
  intro i k
  refine ((tr.realName.word g).2 _ k).trans (Iff.trans ?_ ((m z).2 _ k).symm)
  constructor
  · rintro ⟨x,u,y⟩
    exact ⟨x,u.1,y⟩
  rintro ⟨x,u,y⟩
  obtain ⟨_,_,_,l,o⟩ := tr.realName.tape.1 _ y
  obtain ⟨rfl,rfl⟩ := ordered_inj o
  exact ⟨_,⟨u,l⟩,y⟩

theorem lower_generic [Countable V.obj] {T' D' : V.obj} (it : Iteration V P L T' D')
    (a₀ : V.mem a V.omegaTwo) (k₀ : V.mem k V.omegaTwo)
    (c : Cut V P a J) (y : Cut V P k Q) (e : V.sub a k)
    (g : Generic (internalOrder (cut_order it.orderOn y)) G) :
    Generic (internalOrder (cut_order it.orderOn c)) (segment V G J) := by
  obtain ⟨Z,z,rfl⟩ := enlarge_filter it k₀ y g
  rw [segment_twice c y e]
  exact segment_generic it a₀ c z

end IU13B1.Causal
