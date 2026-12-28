import IU13BCausalLink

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

variable (s' : Cross.Stage V P L T D Q R k)
    (g : Generic (internalOrder s'.it.orderOn) G)
    (A' : Stock (s'.world g)) (mt : Mounted s' X Y U H)
    (ct : Cut V P t J) (ht : V.mem t V.omegaTwo) (kt : V.mem k t)

include kt mt in
theorem at_stage :
    let N := Cross.graph (cut_order s'.it.orderOn ct)
    let h := segment_generic s'.it ht ct g
    let E := extension N h
    let e := checkInclusion N h
    ∃ ι : Inclusion (s'.world g) E,
      (∀ x, ι.j ((checkInclusion s'.site (s'.before g)).j x) = e.j x) ∧
      ∀ Y₀ v₀, ∀ x, Triple A' x → ι.j x = interpret E Y₀ v₀ →
        (Slot E (filterObj N h) E.omega (e.j k) Y₀ v₀ ↔ x ∈ s'.active g A') := by
  intro N h E e
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ht
  have sub : V.sub (V.succ k) t := fun i u =>
    ((V.mem_succ _ _).mp u).elim (o.1 _ kt _) (fun a => a.symm ▸ kt)
  have valid (p) (l : p ∈ segment V G J) : V.mem p P := g.valid _ l.1
  obtain ⟨ι,b,y,r⟩ := align (B₀ := s'.site) N h s'.left valid (s'.before g)
    (segment_twice s'.left ct (o.1 _ kt))
  refine ⟨ι,b,?_⟩
  intro Y₀ v₀ x m l
  refine (read_active N h valid s'.right y).trans ?_
  rw [segment_twice s'.right ct sub,active_iff s' g A' mt ι m]
  refine exists_congr fun _ => and_congr Iff.rfl (exists_congr fun u => and_congr Iff.rfl ?_)
  rw [l,r u]

end IU13B1.Causal
