import IU13BPriorReturn

namespace IU13B1.Prior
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


theorem position (s' : Cross.Stage V P L T D Q R i)
    (gen : Generic (internalOrder s'.it.orderOn) G)
    (mt' : Mounted s' X Y U H) (B : Stock (s'.world gen))
    (ct : Cut V P d J) (hd : V.mem d V.omegaTwo) (hi : V.mem i d) :
    let N := Cross.graph (cut_order s'.it.orderOn ct)
    let h := segment_generic s'.it hd ct gen
    let E := extension N h
    let e := checkInclusion N h
    ∃ ι : Inclusion (s'.world gen) E,
      ∀ F, Initial E (filterObj N h) (e.j i) F →
        (∀ u, ι.j ((s'.before gen).name u) = interpret E F (e.j u)) ∧
        ∀ u, Triple B ((s'.before gen).name u) →
          (Causal.Slot E (filterObj N h) E.omega (e.j i) F (e.j u) ↔
            (s'.before gen).name u ∈ s'.active gen B) := by
  intro N h E e
  have o := ord_mem V.laws.omegaTwo_spec.1.1 hd
  have valid (p) (l : p ∈ segment V G J) : V.mem p P := gen.valid _ l.1
  obtain ⟨ι,_,y,r⟩ := Causal.align (B₀ := s'.site) N h s'.left valid (s'.before gen)
    (segment_twice s'.left ct (o.1 _ hi))
  refine ⟨ι,?_⟩
  intro F ini
  obtain rfl := initial_eq ini y
  refine ⟨r,?_⟩
  intro u m
  refine (read_active N h valid s'.right y).trans ?_
  rw [segment_twice s'.right ct (Wadge.sub_succ o hi)]
  refine Iff.trans ?_ (active_iff s' gen B mt' ι m).symm
  refine exists_congr fun _ => and_congr Iff.rfl (exists_congr fun v => and_congr Iff.rfl ?_)
  rw [r u,r v]

end IU13B1.Prior
