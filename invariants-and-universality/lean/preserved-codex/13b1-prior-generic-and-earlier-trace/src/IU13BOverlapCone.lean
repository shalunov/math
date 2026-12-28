import IU13BOverlapSource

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


variable (s₀ : Cross.Stage V P L T D Q R V.empty)
    (m₀ : Mounted s₀ X Y U H) (A₀ : Stock V)

include m₀ in
theorem root_cone [Countable V.obj] (h : V.mem r R) :
    ∃ c, Triple A₀ c ∧ ∀ {Z}, Generic (tripleOrder A₀) Z → c ∈ Z →
      ∀ u, V.atPair r V.empty u → interpret V Q u ∈ Z := by
  obtain ⟨_,g,l'⟩ := generate (internalOrder s₀.it.orderOn) (p := r) ((s₀.right _).mp h).1
  obtain ⟨B⟩ := stock_exists (s₀.world g)
  obtain ⟨_,_,_,tab,_,z,_⟩ := m₀.evaluated g B
  obtain ⟨val,onto⟩ := root_name s₀ g
  let e := checkInclusion s₀.site (s₀.before g)
  by_cases b' : ∃ u, V.atPair r V.empty u
  · obtain ⟨u,j⟩ := b'
    have a' := z.valid _ (s₀.active_name g B tab ⟨l',h⟩ j)
    rw [←val] at a'
    refine ⟨_,(onto_valid e onto A₀ B _).mpr a',?_⟩
    intro Z _ h' v k
    obtain rfl := ((s₀.it.conditions _).mp ((s₀.right _).mp h).1).1.2.1 _ _ _ j k
    exact h'
  obtain ⟨x,l⟩ := z.nonempty
  obtain ⟨c,eq⟩ := onto x
  exact ⟨_,(onto_valid e onto A₀ B c).mpr (eq.symm ▸ z.valid _ l),fun _ _ _ h =>
    (b' ⟨_,h⟩).elim⟩

end IU13B1.Overlap
