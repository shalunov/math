import IU13BHDecLeast

namespace IU13B1.HullDecisions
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

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

variable (it : Iteration V P L T D₀) (cj : Cut V P j R)
    (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaTwo)
    (sub : V.sub i j) (ci : Cut V P i Q)
    (cl : Reading.ClosedPrefixes V A)
    (nw : V.Map w V.omega A) (ont : V.Onto w V.omega A)
    (ja : V.mem j A) (de : DenseOn V P L D)

include it cj hj cl ja de nw in
theorem separates_pair (x₀ : V.mem x R) (y₀ : V.mem y R)
    (u : FirstAt V R L j w d D x p)
    (v : FirstAt V R L j w d D y r) (ne : p ≠ r) :
    SplitBy V P L A j x y ∨ SplitBy V P L A j y x := by
  obtain ⟨k,km,g,o,a⟩ := u
  obtain ⟨l,lm,h,n,b⟩ := v
  rcases V.omega_ord.2.2 _ _ km lm with e|e|e
  · subst l
    exact (ne ((map_at nw g).symm.trans (map_at nw h))).elim
  · exact .inl (separates it cj hj cl ja de y₀ g b (pair_domain nw g).2 o e)
  exact .inr (separates it cj hj cl ja de x₀ h a (pair_domain nw h).2 n e)

include it cj hj cl ja de nw ci sub in
theorem chooses_unique (fr : Front V P Q L A i b F) (sep : Distinguishes V P L A i F)
    (x₀ : V.mem x R) (y₀ : V.mem y R)
    (u : Selects V R L j w F D x p)
    (v : Selects V R L j w F D y r) (ne : p ≠ r) :
    SplitBy V P L A j x y ∨ SplitBy V P L A j y x := by
  obtain ⟨u,d,f,xu,o⟩ := u
  obtain ⟨v,d',g,yv,n⟩ := v
  by_cases h : d = d'
  · subst d'
    exact separates_pair it cj hj cl nw ja de x₀ y₀ o n ne
  have a := cut_inside ci cj sub _ (fr.1 _ _ f).1
  have b' := cut_inside ci cj sub _ (fr.1 _ _ g).1
  exact (sep _ _ _ _ f g h).imp
    (fun k => split_below it cj sub k a b' x₀ y₀ xu yv)
    (fun k => split_below it cj sub k b' a y₀ x₀ yv xu)

end IU13B1.HullDecisions
