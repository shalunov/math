import IU13BPrefixRows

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
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {V' : ZFCModel.{0}} (e : Inclusion V V')
variable {x₁ y₂ c₁ z₂ E₂ : V'.obj}


include tr w₀ in
theorem independent (g : Generic Ω' G) (z : Generic Ω₁ Z)
    (ct : Cut V P k M₁.carrier) (valid : ∀ x ∈ G, V.mem x P) (seg : segment V G M₁.carrier = Z)
    (o : V.Ordinal d) (ok : V.Ordinal k) (sub : V.sub t k)
    (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
    (small : Translation M M₁ d A U f b π v W j K₁ ξ ν R₁ S₁ D₁ T₁ σ₀) :
    Rows M₁ z M.carrier A W ξ = Rows B₀ g M.carrier A W β ∧
    ∃ ι : Inclusion (extension M₁ z) (extension B₀ g),
      (∀ x, ι.j ((checkInclusion M₁ z).j x) = (checkInclusion B₀ g).j x) ∧
      ι.j (z.name σ₀) = g.name σ := by
  have eq := V.laws.ext K₁ K fun x => (small.space x).trans (tr.space x).symm
  have early' (x) (m : V.mem x M.carrier) (l : V.mem x A) : early V x d := by
    rintro i ⟨y,h⟩
    exact ((shape _ m l).location _ _ h).1
  have a' := all_rows w₀ tr g z ct valid seg o ok sub early' (ξ := ξ) (eq ▸ small.votes)
  obtain ⟨ι,q',_,_⟩ := align (B₀ := M₁) B₀ g ct valid z seg
  have s' := digits w₀ small z
  have b' := digits w₀ tr g
  refine ⟨a',ι,q',same_word M₁ B₀ z g ι q' s'.1 b'.1 ?_⟩
  intro i m
  rw [s'.2 i m,b'.2 i m,a']

end IU13B1.Causal
