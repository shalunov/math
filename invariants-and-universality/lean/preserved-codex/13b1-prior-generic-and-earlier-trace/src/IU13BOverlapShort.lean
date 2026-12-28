import IU13BOverlapCone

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


variable (sys : System V P L T D φ ψ) (s₀ : Cross.Stage V P L T D Q R V.empty)
    (m₀ : Mounted s₀ X Y U H) (A₀ : Stock V)

include sys m₀ in
theorem short_cone [Countable V.obj] (h : V.mem p P) :
    ∃ c, Triple A₀ c ∧ ∀ {Z}, Generic (tripleOrder A₀) Z → c ∈ Z →
    ∃ F, Generic (internalOrder s₀.it.orderOn) F ∧ p ∈ F ∧ Starts V Q R F Z := by
  obtain ⟨r,w⟩ := prefix_exists V p (V.succ V.empty)
  have hr := (s₀.right _).mpr ⟨(s₀.it.projections.restrict _ s₀.next _ _ h w).1,prefix_early w⟩
  obtain ⟨c,ct,t₀⟩ := root_cone s₀ m₀ A₀ hr
  obtain ⟨R',e⟩ := cut_exists V P (V.succ (V.succ V.empty))
  obtain ⟨s',_,_,_,_,_⟩ := mount sys s₀.next s₀.right e
  refine ⟨c,ct,?_⟩
  intro Z z hc
  obtain ⟨F,g,h'⟩ := root_run s₀ m₀ z
  have a : r ∈ F := (h' _ hr).mpr (t₀ z hc)
  obtain ⟨F',g',eq,u⟩ := Tail.through s' g (p := p) ⟨h,r,⟨a,hr⟩,w⟩
  refine ⟨F',g',u,?_⟩
  intro x hx
  have same : x ∈ F' ↔ x ∈ F := by
    have e₀ : x ∈ segment V F' R ↔ x ∈ segment V F R := by rw [eq]
    exact (and_iff_left hx).symm.trans (e₀.trans (and_iff_left hx))
  exact same.trans (h' _ hx)

end IU13B1.Overlap
