import IU13BOverlapRejoin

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


open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ V₀ ρ₀ p₀ c₀ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v' : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (m : Mounted s₀ X Y U H) (link : Link s₀ g A₀ V₀ ρ₀)
variable {Z' F' : Set (s₀.world g).obj}

include sys m link d₀ i v₀ in
theorem wide_cone [Countable V.obj] (h : (s₀.world g).mem p₀ Y₀) :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    ∃ c, Triple A₀ c ∧ ∀ {F}, Generic (tripleOrder A₀) F → c ∈ F →
      ∃ Z, Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k₀) v')) Z ∧
        p₀ ∈ Z ∧ Pull K V₀ ρ₀ F = Motion.View K V₀ Z := by
  intro e K
  obtain ⟨p,hp,rfl⟩ := (v' _).mp h
  obtain ⟨F,u,eq,pf⟩ := Tail.through s₀ g (p := p) ⟨((k₀ _).mp hp.1).1,hp.2⟩
  obtain ⟨b,w⟩ := prefix_exists V p (V.succ a)
  have mem := at_prefix s₀.it ((meeting_iff _).mp u) s₀.next s₀.right pf w
  obtain ⟨Y,y,_,j,_⟩ := rebase s₀ u m (s₀.before g) eq.symm A₀ v₀ link
  have l : e.j b ∈ Pull K V₀ ρ₀ Y := by rw [j]; exact ⟨b,mem,rfl⟩
  obtain ⟨b',c,hc,t⟩ := l
  refine ⟨c,y.valid _ hc,?_⟩
  intro F' z r
  exact rejoin sys s₀ g A₀ k₀ d₀ i v' v₀ m link hp.1 w z ⟨b',c,r,t⟩

end IU13B1.Overlap
