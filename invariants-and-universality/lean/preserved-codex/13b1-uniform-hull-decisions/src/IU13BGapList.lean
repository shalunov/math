import IU13BGapSup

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


/-- An internal record of all restrictions through a set of indices. -/
def Sheets (V : ZFCModel.{0}) (P A p h : V.obj) :=
  V.Map h A P ∧ ∀ x, V.mem x A → Bank13B2.Prefix V p x (V.app h x)

theorem sheets (pro : Projections V P L) (mp : V.mem p P) (h : V.sub A V.omegaTwo) :
    ∃ f, Sheets V P A p f := by
  obtain ⟨R,e⟩ := V.relate A P (V.env p)
    (fun s => Bank13B2.Prefix V (s 2) (s 0) (s 1)) (by unfold Bank13B2.Prefix; int16410)
  change V.Rel A P R (fun x y => Bank13B2.Prefix V p x y) at e
  exact select e (by
    intro x m
    obtain ⟨y,pr⟩ := prefix_exists V p x
    exact ⟨_,(pro.restrict _ (h _ m) _ _ mp pr).1,pr⟩)

theorem nested_sheets (sh : Sheets V P A p f) (sub : V.sub A V.omegaTwo) (pro : Projections V P L)
    (h : V.mem x A) (u : V.mem y A) (l : V.sub x y) :
    Bank13B2.Prefix V (V.app f y) x (V.app f x) ∧ V.atPair L (V.app f y) (V.app f x) := by
  have r := (Bank13B2.shorten (sh.2 _ u) l).mpr (sh.2 _ h)
  exact ⟨r,(pro.restrict _ (sub _ h) _ _ (sh.1.2 _ u).1 r).2.1⟩

end IU13B1.Gap
