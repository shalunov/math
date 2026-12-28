import IU13BPriorCharge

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


theorem rise_iso {M' : ZFCModel.{0}} {P' : IU11121.Forcing.Order M'.toSets}
    (l : Inclusion V M') (s : Function.Surjective l.j)
    (M : Presentation Ω) (z : Generic Ω Z)
    (N : Presentation P') (z' : Generic P' (projected l Z)) :
    ∃ j : Inclusion (extension M z) (extension N z'), Function.Surjective j.j ∧
      (∀ t, j.j ((checkInclusion M z).j t) = (checkInclusion N z').j (l.j t)) ∧
      j.j (filterObj M z) = filterObj N z' ∧ ∀ t, j.j (z.name t) = z'.name (l.j t) := by
  obtain ⟨b,_,inv,_⟩ := invert l s
  let base := compose b (checkInclusion M z)
  have c (x) : base.j (l.j x) = (checkInclusion M z).j x :=
    congrArg (checkInclusion M z).j (inv x)
  obtain ⟨e,t,eq,k,f⟩ := factor_iso M z l base c N z'
  obtain ⟨j,u,r,_⟩ := invert e t
  refine ⟨j,u,fun x => ?_,?_,fun x => ?_⟩
  · exact (congrArg j.j ((eq _).trans (c x)).symm).trans (r _)
  · exact (congrArg j.j k.symm).trans (r _)
  exact ((congrArg j.j (f x).symm).trans (r _)).trans (interpret_name N z' _)


end IU13B1.Prior
