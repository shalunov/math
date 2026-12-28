import IU13BPrefixPrior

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
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


def Basal (M : Presentation Ω) (N : Presentation Ω') (g : Generic Ω' G) (I a A f W β : V.obj) :=
  let E := extension N g
  let e := checkInclusion N g
  (∀ {Z}, Generic Ω Z → ∀ x, early V x a →
    (x ∈ Rows N g M.carrier A W β ↔ x ∈ Reading.Trace V A Z)) ∧
  History E (e.j M.carrier) (e.j W) (e.j f) (g.name β) (e.j a) (e.j (V.app f I)) ∧
  ∀ u, V.mem u A →
    (E.atPair (g.name β) (e.j a) (e.j u) ↔
      Slot E (filterObj N g) E.omega (e.j V.empty) (e.j (V.app f I)) (e.j (V.app f u)))

include tr w₀ in
theorem basal (g : Generic Ω' G)
    (pre : ∀ x, V.mem x I ↔ V.mem x M.carrier ∧ early V x a)
    (fix : ∀ {Z}, Generic Ω Z → ∀ x, V.mem x I ↔ x ∈ Z ∧ early V x a)
    (l : V.mem I A) :
    Basal M B₀ g I a A f W β := by
  have wa := (w₀.spine.coords _).mpr ⟨w₀.low,w₀.position,not_self⟩
  obtain ⟨I',h,y⟩ := past (B₀ := B₀) w₀ g a β
  obtain rfl := prior_induced w₀ g pre y l
  refine ⟨?_,h,?_⟩
  · intro Z z x hx
    rw [prior_rows w₀ g β hx]
    refine and_congr_right fun _ => ?_
    exact ⟨fun m => ((fix z x).mp ((pre x).mpr ⟨m,hx⟩)).1,
      fun m => ((pre x).mp ((fix z x).mpr ⟨m,hx⟩)).1⟩
  intro u h₀
  obtain ⟨I',x,eq⟩ := entry w₀ tr g wa h₀
  rw [prior_induced w₀ g pre x l,w₀.spine.first] at eq
  exact eq

end IU13B1.Causal
