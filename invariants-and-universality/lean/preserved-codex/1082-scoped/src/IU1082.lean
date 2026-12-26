import IUStatement
import IURead

/-!
# §10.8.2. Reading the reals of the source model

The random model specifies the presentation by ground Borel codes. Here
we add the common finite real and forcing fragment. Its ground and extension
parts are separated explicitly. No reduction, individual real, generic
filter or decoder is a parameter of this fragment.
-/
namespace IU1082

open IUActualGroundForcing MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

variable {M N : ZFSet.{0}}

structure Fragment (A : RandomModel M) : Prop where
  ground : ModelsGround M
  symmetry : Symmetry M
  ordinals : OrdinalFragment A
  finite : ∀ x ∈ R M, FiniteFragment (A.ext x)

variable {A : RandomModel M} {B : RandomModel N}

/-- The inclusion on the original input, with all source reals quantified
inside a single fair-almost-everywhere statement. -/
theorem reading_reals (hN : Fragment B) (hM : Fragment A)
    (f : R N → R M) (hf : Weak B A f) :
    ∀ᵐ z ∂fairHaar, ∀ hz : z ∈ R N, ∀ b : Cantor, real b ∈ N →
      real b ∈ extension A.P (A.G (f ⟨z,hz⟩)) :=
  read_source B A f hf (truth_of_models _ hM.ground) hN.symmetry hM.finite

theorem omitted_real (hN : Fragment B) (hM : Fragment A)
    (b : Cantor) (hb : real b ∈ N) (hmiss : ∀ x ∈ R M, real b ∉ A.ext x) :
    ¬ ∃ f : R N → R M, Weak B A f :=
  omission B A (truth_of_models _ hM.ground) hN.symmetry hM.finite b hb hmiss

/-- Random preservation applies to every random point, independently of f. -/
theorem preserves (hM : Fragment A) {a : ZFSet.{0}} (ha : FirstUncountable M a)
    {x : Cantor} (hx : x ∈ R M) : FirstUncountable (A.ext x) a :=
  random_preserves_omegaOne hM.ordinals (truth_of_models _ hM.ground) ha hx

theorem ordinal_obstruction (hN : Fragment B) (hM : Fragment A)
    (f : R N → R M) (hf : Weak B A f) {a b : ZFSet.{0}}
    (ha : FirstUncountable M a) (hb : FirstUncountable N b) :
    b ⊆ a ∧ b.rank ≤ a.rank := by
  have hincl : SourceInclusion A f := reading_reals hN hM f hf
  obtain ⟨x,hx,h⟩ := hincl.witness B
  have e := omegaOne_le hM.ordinals hN.ordinals (truth_of_models _ hM.ground) ha hb hx h
  exact ⟨e,(hb.ord.rank_le_iff_subset ha.ord).mpr e⟩

/-- The full printed proposition. All four truth/table clauses come from the
checked producer on the identical carrier. -/
theorem printed_10_8_2 (hN : Fragment B) (hM : Fragment A) : Printed B A := by
  refine ⟨fun f hf => reading_reals hN hM f hf,omitted_real hN hM,?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨a,ha⟩ := hM.ordinals.omega_one
  obtain ⟨b,hb⟩ := hN.ordinals.omega_one
  exact ⟨⟨a,b,ha,hb⟩,fun _ _ u v => ordinal_obstruction hN hM f hf u v⟩

end IU1082
