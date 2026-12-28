import IU13BPrefixFixed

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


def missed : Formula :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 1)
    (.imp (.all (.imp (.mem 0 1) (.eq 0 4))) .bot))))

theorem lookup (w : Collapse V H A U f l₀) (high : V.isTrans H) (i : missed ∈ l₀)
    (m : V.Map v T R) (g : V.mem v A) (a : V.mem x A) (n : V.mem x T) :
    V.mem (V.app v x) A := by
  have r := (m.2 _ n).2
  let miss (B : V.obj) :=
    ∀ t, V.mem t B → V.mem t v → ∀ u, V.mem u B → V.mem u t →
      (∀ y, V.mem y B → V.mem y u → y = x) → False
  have h : miss A ↔ miss H := by
    apply w.hull.agreement _ i (push v (V.env x))
    rintro (_|_)
    · exact g
    exact a
  have no : ¬miss H := by
    intro d
    have tt := high _ (w.hull.inside _ g) _ r
    have b := (V.laws.pair_spec _ _ _).mpr
      (show V.pair x x = V.pair x x ∨ V.pair x x = V.pair x (V.app v x) from .inl rfl)
    exact d _ tt r _ (high _ tt _ b) b fun y _ p => ((V.laws.pair_spec _ _ _).mp p).elim id id
  by_contra k
  apply no
  apply h.mp
  intro t mt tv u _ ut un
  obtain ⟨z,_,rfl⟩ := m.1 t tv
  have c : V.mem z u := by
    rcases (V.laws.pair_spec _ _ _).mp ut with rfl|rfl <;>
      exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨j,o⟩ := w.unpack mt
  exact k (un _ j c ▸ o)

end IU13B1.Causal
