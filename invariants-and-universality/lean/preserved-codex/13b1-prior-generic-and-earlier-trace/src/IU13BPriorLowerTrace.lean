import IU13BPriorLower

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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h f' U' : V.obj}
variable (z : Generic Ω Z) (g : Generic Ω' G)
    (j : Inclusion (extension B₀ g) (extension M z))
    (fix : ∀ x, j.j ((checkInclusion B₀ g).j x) = (checkInclusion M z).j x)
    (eq : j.j (g.name σ) = z.name τ)

include fix eq in
theorem lower_trace (pair : Pairing V h) (ev : Evaluator M h V.empty (V.succ V.one) V.empty U)
    (rel : Reliable M h p τ) (tr : Short.Trace M A f U τ p) (pz : p ∈ Z)
    (graph : ∀ x y, real V x → real V y →
      (extension B₀ g).atPair (g.name f') (check B₀ g x) (check B₀ g y) →
        (extension M z).atPair (z.name f) (check M z x) (check M z y)) :
    ∃ U' q, Evaluator B₀ h V.empty (V.succ V.one) V.empty U' ∧ q ∈ G ∧
      Reliable B₀ h q σ ∧ Short.Trace B₀ A f' U' σ q := by
  obtain ⟨adm,s⟩ := lower z g j fix eq pair (rel.2 z pz)
  obtain ⟨u',v⟩ := evaluator B₀ h V.empty (V.succ V.one) V.empty
  have sig : Signal B₀ g A f' u' σ := by
    refine ⟨adm.1,?_⟩
    intro x y hx hy mark
    exact (v g _ _ adm.1 (real_image (checkInclusion B₀ g) hx)).trans
      ((s _ hx).trans ((ev z _ _ (rel.2 z pz).1 (real_image (checkInclusion M z) hx)).symm.trans
        (tr _ z pz _ _ hx hy (graph _ _ hx hy mark))))
  obtain ⟨r,rg,t,_⟩ := TraceName.cone B₀ g sig
  obtain ⟨u,ug,w⟩ := Sparse.persistent B₀ g adm
  obtain ⟨q,qg,k,l⟩ := g.directed _ rg _ ug
  exact ⟨_,q,v,qg,⟨k.1,fun z m => w z (z.weaker _ m _ l)⟩,
    fun _ z m => t _ z (z.weaker _ m _ k)⟩

end IU13B1.Prior
