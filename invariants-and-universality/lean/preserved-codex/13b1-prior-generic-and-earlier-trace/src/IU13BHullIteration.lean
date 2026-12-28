import IU13BHullSecond
import IU13BHullRetention

namespace IU13B1.Hulls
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


variable (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
    (c : CopyName B₀ A f b π v μ R₁ S₁ D₁ K₁ σ)
    (h₂ : Next B₀ A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

include w h₂ in
theorem rectifies (i : V.mem f A₁) (e : V.mem j A₁) (m : V.mem t A₁) :
    V.app f₁ U = U ∧ V.app f₁ t = t ∧
    (∀ x, V.mem x A → V.app (V.app f₁ f) (V.app f₁ x) = V.app f x) ∧
    (∀ x, V.mem x W → V.app (V.app f₁ j) (V.app f₁ x) = V.app j x) ∧
    V.app (V.app f₁ j) (V.app f₁ a) = V.empty := by
  have q := w.main.collapse
  have u := h₂.data.collapse
  obtain ⟨k,h⟩ := retained_map u q.count q.transitive h₂.covers.2.1 h₂.contains.2.1
    q.maps.1 i h₂.covers.1
  have o := ord_mem V.laws.omegaOne_spec.1.1 w.spine.short
  obtain ⟨l,y⟩ := retained_map u (below_one w.spine.short) o.1 h₂.data.coords m
    w.spine.onto.1 e h₂.covers.2.2.1
  exact ⟨k,l,fun x g => (h x g).2,fun x g => (y x g).2,
    (y _ ((w.spine.coords _).mpr ⟨w.low,w.position,not_self V _⟩)).2.trans w.spine.first⟩

def Inner (V : ZFCModel.{0}) (A S₁ f₁ : V.obj) (G₀ : Set V.obj) : Set V.obj :=
  {x | V.mem x A ∧ ∃ y ∈ G₀, V.atPair (V.app f₁ S₁) (V.app f₁ x) y}

def Collected (V : ZFCModel.{0}) (A₁ f₁ : V.obj) (G₀ : Set V.obj) : Set V.obj :=
  {y | ∃ p ∈ G₀, V.mem p A₁ ∧ V.app f₁ p = y}

include h₂ in
theorem unfold_inner (i : V.mem S₁ A₁) (G₀ : Set V.obj) :
    Inner V A S₁ f₁ (Collected V A₁ f₁ G₀) =
      Pull V A S₁ (Reading.Trace V A₁ G₀) := by
  ext x
  constructor
  · rintro ⟨u,y,⟨p,m,j,rfl⟩,e⟩
    exact ⟨u,p,⟨j,m⟩,(h₂.data.collapse.graph_entry i (h₂.covers.1 _ u) j).mp e⟩
  rintro ⟨u,p,⟨j,m⟩,e⟩
  exact ⟨u,_,⟨p,m,j,rfl⟩,(h₂.data.collapse.graph_entry i (h₂.covers.1 _ u) j).mpr e⟩

end IU13B1.Hulls
