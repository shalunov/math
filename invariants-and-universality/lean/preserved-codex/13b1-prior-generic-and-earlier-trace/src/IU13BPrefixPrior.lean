import IU13BPrefixForced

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


include w₀ in
theorem prior_rows (g : Generic Ω' G) (β : V.obj) (ep : early V q a) :
    q ∈ Rows B₀ g M.carrier A W β ↔ V.mem q A ∧ V.mem q M.carrier := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  apply (pass_iff (checkInclusion B₀ g)).mpr
  exact fun i u hi m => (((w₀.spine.coords i).mp hi).2.2 (ep _ ⟨u,m⟩)).elim

include w₀ in
theorem prior_induced (g : Generic Ω' G) {I' : (extension B₀ g).obj}
    (pre : ∀ x, V.mem x I ↔ V.mem x M.carrier ∧ early V x a)
    (past' : InducedBelow B₀ g M.carrier A W f β a I') (l : V.mem I A) :
    I' = (checkInclusion B₀ g).j (V.app f I) := by
  let e := checkInclusion B₀ g
  apply (extension B₀ g).laws.ext
  intro z
  rw [past',e.members]
  constructor
  · rintro ⟨x,h,k,rfl⟩
    exact ⟨_,(w₀.main.collapse.graph.image l).mpr ⟨x,h.1,(pre _).mpr ⟨h.2.1,k⟩,rfl⟩,rfl⟩
  rintro ⟨u,m,rfl⟩
  obtain ⟨x,b,c,rfl⟩ := (w₀.main.collapse.graph.image l).mp m
  obtain ⟨d',k⟩ := (pre _).mp c
  exact ⟨_,(prior_rows w₀ g β k).mpr ⟨b,d'⟩,k,rfl⟩

end IU13B1.Causal
