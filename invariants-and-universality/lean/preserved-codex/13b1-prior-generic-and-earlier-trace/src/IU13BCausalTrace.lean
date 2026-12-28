import IU13BCausalEvery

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

include w₀ tr nxt in
theorem through (i : V.mem S A₁) (u : V.mem T A₁)
    (g : Generic Ω' G) (hit : Hits V B₀.carrier B₀.edges A₁ G) :
    let F := Collected V A₁ f₁ G
    Inner V A S f₁ F = Rows B₀ g M.carrier A W β ∧
      ∀ n, V.mem n V.omega → (g.mem (check B₀ g n) (g.name σ) ↔
        Bank13B2.read V F (V.app f₁ T) n) := by
  intro F
  have r := restrict_rows tr.realName.cones tr.realName.covers g nxt.covers.2.2.2 hit
  rw [←tr.realName.cones.canonical g,rows w₀ tr g] at r
  refine ⟨(unfold_inner nxt i G).trans r,?_⟩
  intro n m
  refine ((digits w₀ tr g).2 _ m).trans ?_
  rw [collapse_bits nxt u G m,←r]
  exact (table_read w₀.main.read.domain tr.realName.tape
    (fun _ l => (to_meets B₀ g).inside _ l.2) m).symm

include w₀ tr in
theorem collapse_read (g : Generic Ω' G) (z : Generic Ω Z)
    (hit : Hits V M.carrier M.edges A Z)
    (e : Rows B₀ g M.carrier A W β = Reading.Trace V A Z) :
    ∀ n, V.mem n V.omega →
      (g.mem (check B₀ g n) (g.name σ) ↔ z.mem (check M z n) (z.name τ)) := by
  intro n m
  refine ((digits w₀ tr g).2 _ m).trans ?_
  rw [e,stream_sub w₀.main.read.domain]
  exact (w₀.main.read.digit z ((w₀.main.read.test _).mpr hit) n m).symm

end IU13B1.Causal
