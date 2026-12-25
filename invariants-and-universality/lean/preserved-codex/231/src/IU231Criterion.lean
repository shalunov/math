import IU231ProbabilityRealization

/-! Least-Supports.tex 553–555. In each converse regime this is an
equivalence with erasure of every observation into any Polish target.
The universe lift allows the same Cantor counterexample in each such
universe. -/
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology
namespace InvariantsUniversality.Resampling

universe u v
def NoProperExtension (I : BitIdeal ℕ) (Γ : RankClass) (α : Ordinal.{0}) : Prop :=
  ¬ ∃ K : BitIdeal ℕ, I.sets ⊆ K.sets ∧ HasRank Γ α K.codes ∧ K.Proper

variable {I K : BitIdeal ℕ} {Γ : RankClass} {α : Ordinal.{0}}

theorem NoProperExtension.all (h : NoProperExtension I Γ α) (s : I.sets ⊆ K.sets)
    (rk : HasRank Γ α K.codes) : K.sets = univ := by
  have hu : univ ∈ K.sets := by_contra fun bad => h ⟨K,s,rk,bad⟩
  exact eq_univ_of_forall fun a => K.mono_mem (subset_univ a) hu

private def upRel (K : BitIdeal ℕ) (x y : ULift.{v} Cantor) : Prop := K.Rel x.down y.down

private theorem up_equiv (K : BitIdeal ℕ) : Equivalence (upRel.{v} K) :=
  ⟨fun x => K.rel_refl x.down,fun h => K.rel_symm h,fun h k => K.rel_trans h k⟩

private theorem up_rank (rk : HasRank Γ α K.codes) :
    HasRank Γ α {p : ULift.{v} Cantor × ULift.{v} Cantor | upRel K p.1 p.2} :=
  (target_rank rk).preimage (Homeomorph.ulift.continuous.prodMap Homeomorph.ulift.continuous)

private theorem cantor_polish : PolishSpace Cantor := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  exact PolishSpace.mk

variable {X : ℕ → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

theorem probability_criterion (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (fin : I.ContainsFinite) (sep : Separated μ) :
    (∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (f : Bank X → Y) (F : Y → Y → Prop), NullMeasurable f (Measure.infinitePi μ) →
      Observes I f F → Equivalence F → HasRank Γ α {p : Y × Y | F p.1 p.2} →
      OneClass (ae (Measure.infinitePi μ)) f F) ↔ NoProperExtension I Γ α := by
  constructor
  · rintro erase ⟨K,sub,rk,hp⟩
    let : PolishSpace Cantor := cantor_polish
    let : PolishSpace (ULift.{v} Cantor) := Homeomorph.ulift.isClosedEmbedding.polishSpace
    obtain ⟨he,hr,f,mf,obs,e⟩ := probability_converse μ sep sub rk
    have mu : Measurable (ULift.up.{v} ∘ f) := Homeomorph.ulift.symm.continuous.measurable.comp mf
    obtain ⟨z,hz⟩ := erase (ULift.{v} Cantor) _ (upRel K) mu.nullMeasurable obs
      (up_equiv K) (up_rank rk)
    obtain ⟨R,r,_,iffR⟩ := probability_ideal μ mf.nullMeasurable obs he hr.measurableSet
    have all : K.sets = univ := e.symm.trans (r.symm.trans (iffR.mpr ⟨z.down,hz⟩))
    exact hp (by rw [all]; trivial)
  · intro no Y _ _ _ _ f F mf obs he hr
    obtain ⟨K,_,s,rk,iffK⟩ := probability_forward μ fin mf obs he hr
    exact iffK.mp (no.all s rk)

theorem category_criterion (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, Nontrivial (X i)] (fin : I.ContainsFinite) :
    (∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (f : Bank X → Y) (F : Y → Y → Prop), BaireMap f →
      Observes I f F → Equivalence F → HasRank Γ α {p : Y × Y | F p.1 p.2} →
      OneClass (residual (Bank X)) f F) ↔ NoProperExtension I Γ α := by
  constructor
  · rintro erase ⟨K,sub,rk,hp⟩
    let : PolishSpace Cantor := cantor_polish
    let : PolishSpace (ULift.{v} Cantor) := Homeomorph.ulift.isClosedEmbedding.polishSpace
    obtain ⟨he,hr,f,mf,obs,e⟩ := category_converse X fin sub rk
    have mu : Measurable (ULift.up.{v} ∘ f) := Homeomorph.ulift.symm.continuous.measurable.comp mf
    have bu : BaireMap (ULift.up.{v} ∘ f) := fun _ ho => (mu ho.measurableSet).baireMeasurableSet
    have bf : BaireMap f := fun _ ho => (mf ho.measurableSet).baireMeasurableSet
    obtain ⟨z,hz⟩ := erase (ULift.{v} Cantor) _ (upRel K) bu obs (up_equiv K) (up_rank rk)
    obtain ⟨R,r,_,iffR⟩ := category_ideal bf obs he hr.measurableSet
    have all : K.sets = univ := e.symm.trans (r.symm.trans (iffR.mpr ⟨z.down,hz⟩))
    exact hp (by rw [all]; trivial)
  · intro no Y _ _ _ _ f F mf obs he hr
    obtain ⟨K,_,s,rk,iffK⟩ := category_forward fin mf obs he hr
    exact iffK.mp (no.all s rk)

#check probability_criterion
#check category_criterion
#print axioms NoProperExtension.all
#print axioms probability_criterion
#print axioms category_criterion

end InvariantsUniversality.Resampling
