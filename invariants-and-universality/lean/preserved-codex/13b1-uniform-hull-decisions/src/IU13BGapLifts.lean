import IU13BGapLocalEdges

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


theorem lift_forms :
    ∃ rules : List Formula, ∀ {V : ZFCModel.{0}} {k χ H A P L : V.obj} {ls : List Formula},
      Universe V k χ H → Hull V H A ls → (∀ p ∈ rules, p ∈ ls) →
      V.mem P A → V.mem L A → Lifts V P L A := by
  obtain ⟨p,q,h⟩ := select_forms (δ := fun V s x => Lifted V (s 0) (s 1) (s 2) x) lifted_local
  obtain ⟨r,t,h'⟩ := select_forms
    (δ := fun V s x => V.mem x (s 0) ∧ V.atPair (s 1) (s 2) x)
    (both (atom 0 1) (graphLocal 2 3 0))
  refine ⟨[p,q,r,t],?_⟩
  intro V k χ H A P L ls hi hu sub m n D d _
  have u := h hi.transitive hu (sub p (by simp)) (sub q (by simp))
  have v := h' hi.transitive hu (sub r (by simp)) (sub t (by simp))
  obtain ⟨B,b⟩ := V.cut P (push D (V.env L)) (fun s => ∃ w,
    V.mem w (s 1) ∧ V.atPair (s 2) (s 0) w) (by int16410)
  obtain ⟨X,xa,z⟩ := u (push P (push L (V.env D))) (bind (bind (fun _ => d) n) m)
    ⟨B,hi.subset (hu.inside _ m) (fun _ i => ((b _).mp i).1),b⟩
  change Lifted V P L D X at z
  refine ⟨X,xa,z,?_⟩
  intro x kx ax
  obtain ⟨y,dy,xy⟩ := ((z _).mp kx).2
  obtain ⟨w,aw,i,j⟩ := v (push D (push L (V.env x))) (bind (bind (fun _ => ax) n) d)
    ⟨y,hi.transitive _ (hu.inside _ d) _ dy,dy,xy⟩
  exact ⟨w,i,aw,j⟩

theorem source_lifts :
    ∃ rules : List Formula, ∀ {V : ZFCModel.{0}} {Ω : IU11121.Forcing.Order V.toSets}
      {M : Presentation Ω} {a d p τ H A U f b π s r v X Y Z₀ W t j : V.obj} {ls : List Formula},
      Source M a d p τ H A U f b π s r v X Y Z₀ W t j ls →
      (∀ p ∈ rules, p ∈ ls) → Lifts V M.carrier M.edges A := by
  obtain ⟨rules,h⟩ := lift_forms
  refine ⟨rules,?_⟩
  intro V Ω M a d p τ H A U f b π s r v X Y Z₀ W t j ls w sub
  obtain ⟨_,_,u⟩ := w.high
  exact h u w.main.collapse.hull sub w.main.old w.main.edges

end IU13B1.Gap
