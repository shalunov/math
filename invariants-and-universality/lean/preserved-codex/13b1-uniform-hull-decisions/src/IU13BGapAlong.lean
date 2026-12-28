import IU13BGapDense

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


def Along (V : ZFCModel.{0}) (P L t : V.obj) (F : Set V.obj) :=
  ∀ p ∈ F, ∀ q ∈ F, ∀ i, V.mem i t →
    ∀ x y, Bank13B2.Prefix V p i x → Bank13B2.Prefix V q i y → Bank13B2.common V P L x y

theorem consistent (ordr : OrderOn V P L) (pr : Projections V P L) (top : V.sub t V.omegaTwo)
    (inc : ∀ p ∈ G, V.mem p P) (l : Along V P L t G)
    (rg : r ∈ G) (pg : p ∈ G) : ¬ApartEarlier V P L t r p := by
  rintro ⟨i,x,h,e,k⟩
  obtain ⟨y,b⟩ := prefix_exists V r i
  obtain ⟨w,m,u,v⟩ := l _ rg _ pg i h _ _ b e
  obtain ⟨z,c⟩ := prefix_exists V w i
  have i₀ := top _ h
  have a := pr.restrict _ i₀ _ _ (inc _ rg) b
  have t := pr.restrict _ i₀ _ _ (inc _ pg) e
  have d := pr.restrict _ i₀ _ _ m c
  obtain ⟨s,hs,sr,sz⟩ := a.2.2.2 z d.1 (prefix_early c)
    (d.2.2.1 y a.1 (prefix_early b) u)
  exact k ⟨s,hs,sr,ordr.transitive _ _ _ hs d.1 t.1 sz (d.2.2.1 x t.1 (prefix_early e) v)⟩

end IU13B1.Gap
