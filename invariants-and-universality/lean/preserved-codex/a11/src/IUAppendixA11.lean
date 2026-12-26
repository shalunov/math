import IUGHCompleteness
import IUGHCodedPhi
import IUGHUniversal
import IUBadForestChromatic
import IUChoiceNice

/-!
# Appendix A.1.1 — Grebík–Higgins Question 6.1

The first two clauses concern graph codes on any one fixed uncountable
standard Borel carrier Y. The last clause concerns arbitrary fixed locally
finite hyperfinite Borel forests on X. A common degree bound on X is
unnecessary. Reduction.degree transports every bound when there is one.
-/
open Set MeasureTheory GH
namespace IUA11
set_option synthInstance.maxSize 4096

/-- The general clause, including the literal identity with a union of
induced graphs after the one fixed change of coordinates. -/
def GeneralClause : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (G : SimpleGraph X) [G.LocallyFinite] (K : Exhaust G),
    Borels G K → G.IsAcyclic → (¬ ∃ d, Dim G d) →
    ∀ (T : Type) [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
      (A : Set T), Sigma12 A →
      ∃ (e : X ≃ᵐ Par × X) (C : T → Set (Par × X)) (f : T → Code),
        Reduction G A e C f ∧
        (∀ t, t ∈ A ↔ ∃ d, Dim (graph X (f t)) d) ∧
        ∀ k : ℕ, (∀ v, (G.neighborSet v).ncard ≤ k) →
          (∀ t v, ((graph X (f t)).neighborSet v).ncard ≤ k) ∧
          ∀ t, t ∈ A ↔ f t ∈ Target X

theorem general_clause : GeneralClause := by
  intro X _ _ G _ K h acyc bad T _ _ _ _ A hA
  obtain ⟨e,C,f,hr⟩ := fixed_forest_reduction h acyc bad hA
  exact ⟨e,C,f,hr,hr.dim_iff,fun k hk => ⟨hr.degree k hk,hr.target_iff hk⟩⟩

/-- All three printed clauses. No forest, choice principle or dimension
transfer theorem is required as an input to the completeness result. -/
theorem appendix_A_1_1 (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    [Uncountable Y] :
    Sigma12Complete (Target Y) ∧ ForestHardness Y 3 ∧ GeneralClause := by
  obtain ⟨complete,hard⟩ := target_complete_of_forest Y Shift.borels Shift.acyclic
    Shift.bad Shift.degree_bound
  exact ⟨complete,hard,general_clause⟩

/-- One Borel family suffices, independently of the input space and subset.
The family is built from the explicit shift witness. -/
theorem degree_three_family (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    [Uncountable Y] :
    ∃ (U : Set Par) (e : Y ≃ᵐ Par × Shift.Vertex)
      (C : Par → Set (Par × Shift.Vertex)) (f : Par → Code),
      CompleteIndex U ∧ Reduction Shift.graph U e C f ∧
      (∀ t v, ((graph Y (f t)).neighborSet v).ncard ≤ 3) ∧
      (∀ t, Dim (graph Y (f t)) 1 ∨ ¬ ∃ d, Dim (graph Y (f t)) d) ∧
      U = f ⁻¹' Target Y := by
  obtain ⟨U,e,C,f,hu,hr⟩ :=
    single_family_of_forest Y Shift.borels Shift.acyclic Shift.bad
  exact ⟨U,e,C,f,hu,hr,hr.degree 3 Shift.degree_bound,hr.dichotomy,
    Set.ext (hr.target_iff Shift.degree_bound)⟩

/-- The analytic hardness witness family for these same certificates. -/
theorem nice_phi {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} [G.LocallyFinite] {K : Exhaust G} (h : Borels G K)
    (acyc : G.IsAcyclic) (bad : ¬ ∃ d, Dim G d) {A : Set Par} (hA : AnalyticSet A) :
    ∃ (B : Par → Set X) (D : Set (Par × Certificate)), Joint B ∧ AnalyticSet D ∧
      (∀ p y, (p,y) ∈ D → y ∈ Phi G (B p)) ∧
      ∀ p, (p ∈ A ↔ ∃ y, (p,y) ∈ D) ∧ (p ∈ A ↔ (Phi G (B p)).Nonempty) := by
  have empty : Phi G univ = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun _ hc => bad ⟨1,forestDim h.adj acyc (phi_full hc)⟩
  obtain ⟨a,ha,c,hc,hgood⟩ := profile_codes G K h
  exact Choice.nice_hard (Phi G) empty a ha c hc hgood hA

#print axioms appendix_A_1_1
#print axioms general_clause
#print axioms nice_phi
end IUA11
