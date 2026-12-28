import IU13BOverlapRegister

namespace IU13B1.Overlap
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


variable {A₀ : Stock V}
variable (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable {U₀ ρ₀ : V.obj}

structure Scans (M : Presentation Ω) (B₀ : Presentation Ω') (Z : Set V.obj)
    (g : Generic Ω' G) (A A₁ b π v U₀ S₁ K₁ f₁ τ σ : V.obj) : Prop where
  local_trace : LocalFilter V B₀.carrier B₀.edges A₁ (Reading.Trace V A₁ G)
  inputs : Inner V A S₁ f₁ (Collected V A₁ f₁ G) = Reading.Trace V A (Motion.View V U₀ Z)
  compatible : ∀ x ∈ Inner V A S₁ f₁ (Collected V A₁ f₁ G), ∀ q ∈ Z,
    Bank13B2.common V M.carrier M.edges x q
  word : real (extension B₀ g) (g.name σ)
  labels : ∀ i, V.mem i V.omega → (g.mem (check B₀ g i) (g.name σ) ↔
    Bank13B2.read V (Collected V A₁ f₁ G) (V.app f₁ K₁) i)
  decoded : ∀ i, V.mem i V.omega → (g.mem (check B₀ g i) (g.name σ) ↔
    Scan V π v (Stream V b (Reading.Trace V A (Motion.View V U₀ Z))) i)
  exact_digits : LocalFilter V M.carrier M.edges A (Reading.Trace V A (Motion.View V U₀ Z)) →
    ∀ z : Generic Ω Z, ∀ i, V.mem i V.omega → 
      (g.mem (check B₀ g i) (g.name σ) ↔ z.mem (check M z i) (z.name τ))

include w in
theorem readings (c : CopyName B₀ A f b π v μ R₁ S₁ D₁ K₁ σ)
    (feed : Feeds B₀ A₀ Q R A f U₀ ρ₀ μ)
    (h₂ : Next B₀ A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
    (i : V.mem S₁ A₁) (k' : V.mem K₁ A₁)
    (z : Generic Ω Z) (y : Generic (tripleOrder A₀) G₀)
    (eq : Pull V U₀ ρ₀ G₀ = Motion.View V U₀ Z)
    (g : Generic Ω' G) (st : Starts V Q R G G₀) (h : Hits V B₀.carrier B₀.edges A₁ G) :
    Scans M B₀ Z g A A₁ b π v U₀ S₁ K₁ f₁ τ σ := by
  obtain ⟨mem,lab⟩ := Hulls.through w c h₂ i k' g h
  have e : Inner V A S₁ f₁ (Collected V A₁ f₁ G) = Reading.Trace V A (Motion.View V U₀ Z) := by
    ext x
    rw [mem,←eq]
    exact and_congr_right (feed g y st x)
  have cp : ∀ x ∈ Inner V A S₁ f₁ (Collected V A₁ f₁ G), ∀ q ∈ Z,
      Bank13B2.common V M.carrier M.edges x q := by
    rw [e]
    intro x hx q hq
    obtain ⟨p,hp,a',b'⟩ := (to_meets M z).directed _ _ hx.2.2 hq
    exact ⟨_,(to_meets M z).inside _ hp,a',b'⟩
  refine ⟨trace_filter (graph_order B₀) h₂.data.tests h₂.data.old (to_meets B₀ g) h,
    e,cp,(c.word g).1,lab,?_,?_⟩
  · intro n hn
    rw [←e]
    exact (lab n hn).trans (transitivity w c h₂ i k' (to_meets B₀ g).inside hn)
  intro local' z' n hn
  rw [←e] at local'
  exact (lab n hn).trans ((simultaneous w c h₂ i k' z' (to_meets B₀ g).inside
    local' cp).2.2 n hn).symm

end IU13B1.Overlap
