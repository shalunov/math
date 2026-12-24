import IUMarkedSoleckiDichotomyStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open MarkedRoster (Base Row)
open ExhaustionRoster
open scoped Classical Topology
noncomputable section
universe u v

/-- The P branch of 9.4.1(iii) builds the explicit Polish CLI roster action
and proves the complexity of the original graph in the original topology. -/
theorem idealHead_exhaustion_of_pIdeal (I : BorelNatIdeal) (hI : PIdeal I) :
    ∃ M : Submeasure.ExhaustionMass,
      (∀ g x y : CLI M,dist (g*x) (g*y)=dist x y) ∧
      (∀ a b : Base, IdealHead I a b ↔ ∃ g : CLI M,g • a=b) ∧
      IsPi03 {z : Base×Base | IdealHead I z.1 z.2} := by
  obtain ⟨P,_,hExact⟩ := rawExhaustion_of_pIdeal I hI
  let M := Submeasure.regularize P
  have hRep : ∀ s : Set ℕ,I.small s↔M.Exh s :=
    fun s=>(hExact s).trans (Submeasure.regularize_preserves_exh P s).symm
  exact ⟨M,representedIdeal_exhaustion_orbit M I hRep⟩

/-- The non-P branch is not reducible to any Borel Polish group action,
even when the target orbit relation is not itself Borel. -/
theorem idealHead_not_polish_orbit_of_not_pIdeal (I : BorelNatIdeal) (hI : ¬PIdeal I)
    {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {Y : Type v}
    [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y]
    (mact : Measurable (fun z : G×Y => z.1 • z.2)) :
    ¬ BorelRed (IdealHead I) (fun a b : Y=>∃ g : G,g • a=b) := by
  obtain ⟨_r,hr⟩ := exists_RK_of_not_pIdeal I hI
  intro h
  exact PolishOrbitObstruction.eOne_not_borel_polish_orbit mact
    ((eOne_RK_idealHead I hr).trans h)

theorem not_eOne_idealHead_of_pIdeal (I : BorelNatIdeal) (hI : PIdeal I) :
    ¬ BorelRed EOne (IdealHead I) := by
  obtain ⟨P,_,hP⟩ := rawExhaustion_of_pIdeal I hI
  exact PolishOrbitObstruction.idealHead_not_eOne_of_rawExhaustion P I hP

theorem eOneThree_idealHead_of_not_pIdeal (I : BorelNatIdeal) (hI : ¬PIdeal I) :
    BorelRed EOneThree (IdealHead I) := by
  obtain ⟨_r,hr⟩ := exists_RK_of_not_pIdeal I hI
  exact eOneThree_RK_idealHead I hr

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.idealHead_exhaustion_of_pIdeal
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.idealHead_not_polish_orbit_of_not_pIdeal
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.not_eOne_idealHead_of_pIdeal
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.eOneThree_idealHead_of_not_pIdeal
