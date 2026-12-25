module
public import IU1183Lifts
public import IU1183ChargeTV
public import IU1183Countable
public import IU1183Complete
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1200000
universe u
variable {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
open ProbabilityAlgebra Filter
open scoped symmDiff
variable {m : FinitePositiveEventCharge A} {h : A.events ⊆ B.events}

/-- Keep the same extension in the signed norm model. -/
def normPoint (x : WeakBoundary m h) : normBoundary (liftLaw m h) :=
  let i : Extensions m h := ⟨x.law,x.extreme.1⟩
  ⟨_,i,(charge_affine_iff m h i).mp x.extreme,rfl⟩

theorem normPoint_onto : Surjective (normPoint (m := m) (h := h)) := by
  rintro ⟨_,i,hi,rfl⟩
  exact ⟨⟨i.1,(charge_affine_iff m h i).mpr hi⟩,rfl⟩

theorem normPoint_dist (x y : WeakBoundary m h) :
    dist (normPoint x) (normPoint y) = 2 * eventTV x.law y.law := by
  let i : Extensions m h := ⟨x.law,x.extreme.1⟩
  let j : Extensions m h := ⟨y.law,y.extreme.1⟩
  have hm := (x.extreme.1 ⟨univ,A.univ_mem⟩).trans (y.extreme.1 ⟨univ,A.univ_mem⟩).symm
  rw [eventTV_eq_overlapDistance _ _ hm]
  exact signedPhysicalRow_dist_twice_overlap
    (rawStoneRestrict A h).continuous.measurable (lift_marginal m h) i j

variable {M I : Type*} [CompleteBooleanAlgebra M] [MetricSpace M]

@[instance_reducible] def probabilityOfContinuousBelow (p : M → ℝ) (p0 : p ⊥ = 0) (p1 : p ⊤ = 1)
    (hs : StrictMono p) (add : ∀ a b, p (a ⊔ b) + p (a ⊓ b) = p a + p b)
    (d : ∀ a b, dist a b = p (a ∆ b))
    (hc : ∀ u : ℕ → M, Monotone u → Tendsto (fun n => p (u n)) atTop (𝓝 (p (⨆ n, u n)))) :
    ProbabilityAlgebra M :=
  ⟨p,p0,p1,hs,add,d,finiteApproximates p hs hc⟩

variable [ProbabilityAlgebra M] [DenselyOrdered M]
open Representation

theorem closed_pasting_realization (K : Set (I → M)) (hne : K.Nonempty)
    (hc : IsClosed K) (hp : Stable K) :
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ∃ e : K ≃ₜ WeakBoundary m (inclusion K),
        (∀ u t, (e u).values (event K t) = mass (t.eval u.1)) ∧
        ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1) := by
  let : CompleteSpace M := abstractComplete M
  exact weakStar_converse K hne hc hp

abbrev binary (M : Type*) := (univ : Set (Unit → M))

/-- Constants and a single Boolean generator. Every cut occurs. -/
theorem binary_boundary (M : Type*) [CompleteBooleanAlgebra M] [MetricSpace M]
    [ProbabilityAlgebra M] [DenselyOrdered M] :
    let K := binary M
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ∃ e : M ≃ₜ normBoundary (liftLaw m (inclusion K)),
        (∀ a b, dist (e a) (e b) = 2 * dist a b) ∧
        Nonempty (M ≃ₜ weakBoundary (liftLaw m (inclusion K))) := by
  classical
  let K := binary M
  let F (a : M) : K := ⟨fun _ => a,mem_univ _⟩
  have onto : Surjective F := fun v => ⟨v.1 (),Subtype.ext (funext fun i => by cases i; rfl)⟩
  obtain ⟨c,hc,hn,e,_,he⟩ := closed_pasting_realization K
    ⟨_,(F ⊥).2⟩ isClosed_univ (fun _ _ _ _ _ => mem_univ _)
  let T (a : M) := normPoint (e (F a))
  have ds (a b : M) : dist (T a) (T b) = 2 * dist a b := by
    rw [show dist (T a) (T b) = _ from normPoint_dist (e (F a)) (e (F b)),he,dist_eq]
    have eq : disagreement (F a).1 (F b).1 = a ∆ b :=
      le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun _ : Unit => a ∆ b) ())
    rw [eq]
    rfl
  have inj : Injective T := by
    intro a b h
    have d := ds a b
    rw [h,dist_self] at d
    exact dist_eq_zero.mp (by linarith)
  let f := Equiv.ofBijective T ⟨inj,normPoint_onto.comp (e.surjective.comp onto)⟩
  have cf : Continuous f := by
    apply LipschitzWith.continuous (K := 2)
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    change dist (T a) (T b) ≤ _
    rw [ds]
    simp
  have ci : Continuous f.symm := by
    apply LipschitzWith.continuous (K := 1)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hr : dist (f (f.symm x)) (f (f.symm y)) = 2 * dist (f.symm x) (f.symm y) := ds _ _
    rw [f.apply_symm_apply,f.apply_symm_apply] at hr
    rw [NNReal.coe_one,one_mul]
    linarith [dist_nonneg (x := x) (y := y)]
  let g : M ≃ₜ normBoundary (liftLaw c (inclusion K)) := ⟨f,cf,ci⟩
  exact ⟨c,hc,hn,g,ds,⟨g.trans (normWeakHomeomorph
    (rawStoneRestrict (base K) (inclusion K)).continuous.measurable
    (lift_marginal c (inclusion K)) (lift_complete c (inclusion K)))⟩⟩

#print axioms closed_pasting_realization
#print axioms normPoint_dist
#print axioms binary_boundary
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
