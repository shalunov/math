import IU13BPriorCollapse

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

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)

include dd ai in
theorem exchange [Countable V.obj] :
    let e := checkInclusion s₀.site (s₀.before g)
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)
    let N := Cross.graph (cut_order s₀.it.orderOn k₀)
    ∃ G', ∃ gen : Generic (internalOrder s₀.it.orderOn) G',
      segment V G Q = segment V G' Q ∧ Z₂ = projected e (segment V G' J) ∧
      ∃ ι : Inclusion (extension B z₂) (extension N (segment_generic s₀.it dd k₀ gen)),
        Function.Surjective ι.j ∧
        (∀ x, ι.j ((checkInclusion B z₂).j (e.j x)) =
          (checkInclusion N (segment_generic s₀.it dd k₀ gen)).j x) ∧
        ι.j (filterObj B z₂) = filterObj N (segment_generic s₀.it dd k₀ gen) := by
  intro e B N
  have o := ord_mem V.laws.omegaTwo_spec.1.1 dd
  have c : Cut V J a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left k₀ (o.1 _ ai) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((k₀ _).mp j.1).1,j.2⟩⟩
  obtain ⟨Y,y,e₀,e₁⟩ := Tail.reverse (cut_order s₀.it.orderOn k₀)
    (cut_projection s₀.it o k₀) s₀.here c (s₀.before g) e car z₂
  obtain ⟨G',gen,rfl⟩ := enlarge_filter s₀.it dd k₀ y
  refine ⟨_,gen,e₀.trans (segment_twice s₀.left k₀ (o.1 _ ai)),e₁,?_⟩
  subst Z₂
  let h := segment_generic s₀.it dd k₀ gen
  obtain ⟨j₀,c₀,_,_⟩ := RealRun.below_compose N h s₀.site (s₀.before g) e₀
  obtain ⟨ι,u,l,m,_⟩ := factor_iso N h e j₀ c₀ B z₂
  exact ⟨ι,u,fun x => (l _).trans (c₀ x),m⟩

end IU13B1.Prior
