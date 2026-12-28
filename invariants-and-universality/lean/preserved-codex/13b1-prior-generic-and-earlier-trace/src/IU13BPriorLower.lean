import IU13BPriorDescend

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
theorem lower (pair : Pairing V h) (adm : Admits M z h τ) :
    Admits B₀ g h σ ∧ ∀ x, real V x →
    (Accepts (extension B₀ g) (check B₀ g h) (check B₀ g V.empty) (check B₀ g (V.succ V.one))
      (g.name σ) (check B₀ g x) ↔
      Accepts (extension M z) (check M z h) (check M z V.empty) (check M z (V.succ V.one))
        (z.name τ) (check M z x)) := by
  let e := checkInclusion B₀ g
  let N := extension B₀ g
  have d : e.j (V.succ V.one) = N.succ N.one := by
    unfold Sets.one
    rw [e.succ,e.succ,e.zero]
  have old : ValidCode N (e.j h) (e.j V.empty) (e.j (V.succ V.one)) (g.name σ) := by
    rw [d,e.zero]
    apply descend_code j (pairing_image e pair)
    rw [←d,←e.zero]
    change ValidCode _ (j.j ((checkInclusion B₀ g).j h)) _ _ _ 
    simp only [e,fix,eq]
    exact adm.2
  refine ⟨⟨descend_real j (eq.symm ▸ adm.1),old⟩,?_⟩
  intro x hx
  have t := (under_inclusion e j pair hx old).2
  simp only [e,compose,fix,eq] at t
  exact t.symm

end IU13B1.Prior
