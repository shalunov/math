import IU13BHullIteration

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

include h₂ in
theorem collapse_bits (k : V.mem K₁ A₁) (G₀ : Set V.obj) (i : V.mem n V.omega) :
    Bank13B2.read V (Collected V A₁ f₁ G₀) (V.app f₁ K₁) n ↔
      Bank13B2.read V (Reading.Trace V A₁ G₀) K₁ n := by
  have d₁ := h₂.data.collapse
  have row (x) (m : V.mem x A₁) :
      V.atPair (V.app f₁ K₁) n (V.app f₁ x) ↔ V.atPair K₁ n x := by
    have e := d₁.graph_entry k (d₁.hull.digits _ i) m
    rw [d₁.digit i] at e
    exact e
  constructor
  · rintro ⟨y,⟨x,a,m,rfl⟩,v⟩
    exact ⟨x,⟨m,a⟩,(row _ m).mp v⟩
  rintro ⟨x,⟨m,a⟩,v⟩
  exact ⟨_,⟨x,a,m,rfl⟩,(row _ m).mpr v⟩

include w c h₂ in
theorem transitivity (i : V.mem S₁ A₁) (k : V.mem K₁ A₁)
    (g : ∀ p ∈ G₀, V.mem p B₀.carrier) (m : V.mem n V.omega) :
    Bank13B2.read V (Collected V A₁ f₁ G₀) (V.app f₁ K₁) n ↔
      Scan V π v (Stream V b (Inner V A S₁ f₁ (Collected V A₁ f₁ G₀))) n := by
  rw [unfold_inner h₂ i,collapse_bits h₂ k G₀ m]
  exact table_read w.main.read.domain c.tape (fun _ u => g _ u.2) m

include w c h₂ in
theorem through (i : V.mem S₁ A₁) (k : V.mem K₁ A₁)
    (g : Generic Ω' G₀) (l : Hits V B₀.carrier B₀.edges A₁ G₀) :
    let F := Collected V A₁ f₁ G₀
    (∀ x, x ∈ Inner V A S₁ f₁ F ↔ V.mem x A ∧
      g.mem (check B₀ g (V.app f x)) (g.name μ)) ∧
      ∀ n, V.mem n V.omega → (g.mem (check B₀ g n) (g.name σ) ↔
        Bank13B2.read V F (V.app f₁ K₁) n) := by
  intro F
  have e : Inner V A S₁ f₁ F = Pull V A R₁ G₀ :=
    (unfold_inner h₂ i G₀).trans (restrict_rows c.cones c.covers g h₂.covers.2.2.2 l)
  refine ⟨fun x => by rw [e]; exact c.inputs g x,?_⟩
  intro n m
  have y := (to_meets B₀ g).inside
  refine ((c.word g).2 n m).trans ?_
  rw [transitivity w c h₂ i k y m,table_read w.main.read.domain c.tape y m,
    c.cones.canonical g]
  exact (congrArg (fun X => Scan V π v (Stream V b X) n) e.symm).to_iff

end IU13B1.Hulls
