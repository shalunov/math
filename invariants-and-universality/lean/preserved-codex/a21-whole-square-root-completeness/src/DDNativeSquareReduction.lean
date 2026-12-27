import IUA21Analytic
import A21WeakPolishHomeo
import DDNativePhysicalConjugacy
import A21WeakV10

noncomputable section
open Set Filter MeasureTheory Function A21Weak
open ToralAbC.Symbolic.Branch
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration ToralAbC.Nested.Descent.Shift
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem quotient_eq_of_ae_forward {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (P Q : AEPair μ) (h : P.f =ᵐ[μ] Q.f) :
    Quotient.mk (aeAutSetoid μ) P = Quotient.mk (aeAutSetoid μ) Q := by
  apply Quotient.sound
  refine ⟨h,?_⟩
  filter_upwards [Q.mg.quasiMeasurePreserving.ae h,
    Q.mg.quasiMeasurePreserving.ae P.left, Q.right] with x h₁ h₂ h₃
  change P.f (Q.g x) = Q.f (Q.g x) at h₁
  change P.g (P.f (Q.g x)) = Q.g x at h₂
  change Q.f (Q.g x) = x at h₃
  rwa [h₁,h₃] at h₂

theorem quotient_in_square_range (P : AEPair intervalVol) :
    Quotient.mk (aeAutSetoid intervalVol) P ∈
      Set.range (fun q : AeAut intervalVol => aeComp q q) ↔
      ∃ S : AEPair intervalVol, (fun x => S.f (S.f x)) =ᵐ[intervalVol] P.f := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨S,rfl⟩ := Quotient.exists_rep q
    change aeComp (Quotient.mk _ S) (Quotient.mk _ S) = Quotient.mk _ P at hq
    rw [aeComp_mk] at hq
    exact ⟨S,(Quotient.exact hq).1⟩
  · rintro ⟨S,hS⟩
    exact ⟨Quotient.mk _ S, (aeComp_mk S S).trans
      (quotient_eq_of_ae_forward (S.comp S) P hS)⟩

theorem branch_hard_on_exact_trees (A : Set IU.A21.Baire) (hA : AnalyticSet A) :
    ∃ F : IU.A21.Baire → Trees, Continuous F ∧ (∀ y, HasBranch (F y) ↔ y ∈ A) := by
  obtain ⟨f,hf,htr,hun,hbr⟩ := IU.A21.paddedIF_hard A hA
  let F : IU.A21.Baire → Trees := fun y => ⟨f y, fun u v h => htr y ⟨v,rfl⟩ h, fun n => by
    obtain ⟨s,hs,hf⟩ := hun y n
    refine ⟨s.take n, by simp [List.length_take, Nat.min_eq_left hs], ?_⟩
    exact htr y ⟨s.drop n, List.take_append_drop n s⟩ hf⟩
  exact ⟨F, hf.subtype_mk _, hbr⟩

theorem actual_square_reduction (e : Tolerances)
    (hcode : ∀ T : Trees, ∃ S : Set Torus, MeasurableSet S ∧ (∀ᵐ x ∂area, x ∈ S) ∧
      Set.InjOn (torusItinerary T e) S)
    (hpos : ∀ T : Trees, HasBranch T → Nonempty (Paired.Reversal (torusItineraryLaw T e))) :
    ∃ F : Trees → AeAut intervalVol,
      @Continuous Trees (AeAut intervalVol) inferInstance (weakTopology intervalVol) F ∧
      (∀ T, F T ∈ Set.range (fun q : AeAut intervalVol => aeComp q q) ↔ HasBranch T) := by
  have hf (T : Trees) : Ergodic (realized e T).torus area := by
    obtain ⟨S,hS,hfull,hinj⟩ := hcode T
    exact physical_ergodic_of_conull_injOn T e hS hfull hinj
  have hg (T : Trees) : Ergodic (realized e T).torus.symm area :=
    Ergodic.symm (e := (realized e T).torus.toMeasurableEquiv) (hf T)
  obtain ⟨p,q,hp,hq,hpq,hqp,hcont,hroot⟩ := realized_lebesgue_square_iff e hf hg
  refine ⟨_,hcont,fun T => ?_⟩
  obtain ⟨S,hS,hfull,hinj⟩ := hcode T
  exact (quotient_in_square_range _).trans ((hroot T).trans
    (physical_conjugacy_iff_symbolic_branch T e hS hfull hinj (hpos T)))

theorem analytic_complete_interval_squares_of_actual_coding (e : Tolerances)
    (hcode : ∀ T : Trees, ∃ S : Set Torus, MeasurableSet S ∧ (∀ᵐ x ∂area, x ∈ S) ∧
      Set.InjOn (torusItinerary T e) S)
    (hpos : ∀ T : Trees, HasBranch T → Nonempty (Paired.Reversal (torusItineraryLaw T e))) :
    let μ := intervalVol
    let S : Set (AeAut μ) := Set.range (fun q : AeAut μ => aeComp q q)
    @PolishSpace (AeAut μ) (weakTopology μ) ∧
    @AnalyticSet (AeAut μ) (weakTopology μ) S ∧
    ∀ (A : Set IU.A21.Baire), AnalyticSet A →
      ∃ F : IU.A21.Baire → AeAut μ,
        @Continuous IU.A21.Baire (AeAut μ) inferInstance (weakTopology μ) F ∧ F ⁻¹' S = A := by
  change _ ∧ _ ∧ _
  refine ⟨interval_weak_polish, analytic_interval_quotient_squares, ?_⟩
  intro A hA
  obtain ⟨G,hG,hbranch⟩ := branch_hard_on_exact_trees A hA
  obtain ⟨F,hF,hroot⟩ := actual_square_reduction e hcode hpos
  let _ := weakTopology intervalVol
  exact ⟨F ∘ G, hF.comp hG, Set.ext fun x => (hroot (G x)).trans (hbranch x)⟩

#print axioms analytic_complete_interval_squares_of_actual_coding
#print axioms actual_square_reduction
#print axioms branch_hard_on_exact_trees
end ToralAbC.Nested.DualGauge.Native
