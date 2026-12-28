import IU13BCausalInitial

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

theorem align {Z' : Set V.obj} (N : Presentation Ω) (g : Generic Ω G)
    (c : Cut V P k Q) (m : ∀ p ∈ G, V.mem p P)
    (z : Generic Ω' Z') (u : segment V G Q = Z') :
    let E := extension N g
    let e := checkInclusion N g
    ∃ ι : Inclusion (extension B₀ z) E,
      (∀ x, ι.j ((checkInclusion B₀ z).j x) = e.j x) ∧
      Initial E (filterObj N g) (e.j k) (ι.j (filterObj B₀ z)) ∧
      ∀ x, ι.j (z.name x) = interpret E (ι.j (filterObj B₀ z)) (e.j x) := by
  intro E e
  subst Z'
  obtain ⟨ι,w,r,y⟩ := segment_inclusion N g B₀ z
  exact ⟨ι,w,initial_cut N g m c r,y⟩

variable (s' : Cross.Stage V P L T D Q R k)
    (g : Generic (internalOrder s'.it.orderOn) G)
    (A' : Stock (s'.world g)) (mt : Mounted s' X Y U H)

include mt in
theorem active_iff {E₁ : ZFCModel.{0}} (e : Inclusion (s'.world g) E₁)
    {x : (s'.world g).obj} (z : Triple A' x) :
    x ∈ s'.active g A' ↔ ∃ p ∈ segment V G R, ∃ u, V.atPair p k u ∧
      StepBelow E₁ E₁.omega (C E₁) (e.j ((s'.before g).name u)) (e.j x) := by
  obtain ⟨_,_,_,tab,_⟩ := mt.evaluated g A'
  constructor
  · rintro ⟨p,hp,u,n,b⟩
    exact ⟨p,hp,u,n,(step_iff e (tab.names _ (s'.slot g hp n)) z).mpr b.2.2⟩
  rintro ⟨p,hp,u,n,b⟩
  have i := tab.names _ (s'.slot g hp n)
  exact ⟨p,hp,u,n,i,z,(step_iff e i z).mp b⟩

end IU13B1.Causal
