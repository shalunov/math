import IU13BPriorLabels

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
variable {h : V.obj} {env : Env V}
variable {α : Property}

open IU13B1.Bound
variable {yes : Bool}

def Rejects (M : Presentation Ω) (h x p σ : V.obj) (yes : Bool) :=
  ∀ {G}, ∀ g : Generic Ω G, p ∈ G →
    let e := checkInclusion M g
    let N := extension M g
    Admits M g h σ → sign yes (SyntaxTree.Evaluates N N.omega (N.power N.omega)
      (e.j h) (e.j V.empty) (e.j (V.succ V.one)) (e.j V.empty) (g.name σ) (e.j x))

theorem rejects (m : real V x)
    (ev : Evaluator M h V.empty (V.succ V.one) V.empty u)
    (norm : ∀ {G}, ∀ g : Generic Ω G, Admits M g h σ → g.name ν = g.name σ)
    (bad : ∀ {G}, ∀ g : Generic Ω G, p ∈ G →
      ¬ ((extension M g).atPair (g.name u) (g.name ν) (check M g x) ↔ V.atPair B x y)) :
    ∃ yes, ¬ sign yes (V.atPair B x y) ∧ Rejects M h x p σ yes := by
  have mismatch {G} (g : Generic Ω G) (k : p ∈ G) (a : Admits M g h σ) :
      let e := checkInclusion M g
      let N := extension M g
      ¬(SyntaxTree.Evaluates N N.omega (N.power N.omega) (e.j h) (e.j V.empty)
        (e.j (V.succ V.one)) (e.j V.empty) (g.name σ) (e.j x) ↔ V.atPair B x y) := by
    intro e N b
    apply bad g k
    rw [norm g a]
    exact (ev g _ _ a.1 (real_image e m)).trans b
  by_cases i : V.atPair B x y
  · exact ⟨false,fun w => w i,fun g j a r => mismatch g j a (iff_of_true r i)⟩
  exact ⟨true,i,fun g j a => Classical.byContradiction fun n => mismatch g j a (iff_of_false n i)⟩

end IU13B1.Prior
