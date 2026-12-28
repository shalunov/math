import IU13BPriorMirror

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


def Wing {E : ZFCModel.{0}} (M : Presentation Ω) (z : Generic Ω Z)
    (j : Inclusion V E) (F : E.obj) :=
  Visible j F Z ∧ ∃ ι : Inclusion (extension M z) E,
    Function.Surjective ι.j ∧ (∀ x, ι.j ((checkInclusion M z).j x) = j.j x) ∧
    ι.j (filterObj M z) = F

theorem synchronize {M' E₀ E₁ : ZFCModel.{0}} {P' : IU11121.Forcing.Order M'.toSets}
    {j₀ : Inclusion V E₀} {j₁ : Inclusion M' E₁} {F₀ : E₀.obj} {F₁ : E₁.obj}
    (l : Inclusion V M') (s : Function.Surjective l.j)
    (M : Presentation Ω) (z : Generic Ω Z)
    (N : Presentation P') (z' : Generic P' (projected l Z))
    (h : Wing M z j₀ F₀) (k : Wing N z' j₁ F₁) :
    ∃ j : Inclusion E₀ E₁, Function.Surjective j.j ∧
      (∀ t, j.j (j₀.j t) = j₁.j (l.j t)) ∧ j.j F₀ = F₁ ∧
      ∀ t, j.j (interpret E₀ F₀ (j₀.j t)) = interpret E₁ F₁ (j₁.j (l.j t)) := by
  obtain ⟨_,a,ta,ae,rfl⟩ := h
  obtain ⟨_,b,tb,be,rfl⟩ := k
  obtain ⟨i,_,ia,_⟩ := invert a ta
  obtain ⟨w,tw,wc,wf,_⟩ := rise_iso l s M z N z'
  let j := compose (compose i w) b
  have keeps (x) : j.j (a.j x) = b.j (w.j x) :=
    congrArg (fun y => b.j (w.j y)) (ia x)
  have med (x) : j.j (j₀.j x) = j₁.j (l.j x) :=
    (congrArg j.j (ae x).symm).trans ((keeps _).trans ((congrArg b.j (wc x)).trans (be _)))
  have e := (keeps (filterObj M z)).trans (congrArg b.j wf)
  refine ⟨j,?_,med,e,fun x => (interpret_lift j _ _).trans (congrArg₂ (interpret E₁) e (med x))⟩
  intro x
  obtain ⟨y,rfl⟩ := tb x
  obtain ⟨u,rfl⟩ := tw y
  exact ⟨_,keeps u⟩

end IU13B1.Prior
