import AnalyticQuotaStandard
import CommonSolutions
import QuotaFeas
import IUChapter4HeadlineFiberTests
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.Convex.Basic

open Set Function TopologicalSpace MeasureTheory MeasurableSpace
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.AnalyticQuota
open InvariantsUniversality.Chapter1.Common
open InvariantsUniversality.HKLColoring

namespace InvariantsUniversality.AnalyticQuotas
noncomputable section
universe d i x y z

structure System (X : Type x) (D : Type d) where
  A : CompactAnswerSpace.{d}
  value : A.carrier ↪ D
  V : Type d
  [group : AddCommGroup V]
  [space : Module ℝ V]
  coord : A.carrier ↪ V
  convex : Convex ℝ (range coord)
  J : X → Type d
  g : ∀ t, J t → A.carrier → ℝ
  c : ∀ t, J t → ℝ
  usc : ∀ t j, UpperSemicontinuous (g t j)
  bounded : ∀ t j, ∃ M : ℝ, ∀ v, |g t j v| ≤ M
  affine : ∀ t j v w u (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    coord u = a • coord v + b • coord w →
    g t j u = a * g t j v + b * g t j w

variable {X : Type x} {D : Type d} (S : System X D) (P : Setoid X) (E : Set X)

def level (t : X) (j : S.J t) : Compacts S.A.carrier :=
  ⟨{v | S.c t j ≤ S.g t j v}, ((S.usc t j).isClosed_preimage _).isCompact⟩

def incidence : Set (X × Compacts S.A.carrier) :=
  {p | p.1 ∈ E ∧ ∃ j, p.2 = level S p.1 j}

abbrev Slots (t : X) := {p : Σ s, S.J s // P t p.1 ∧ p.1 ∈ E}

def Prices : Prop :=
  ∀ t, ∀ q : Slots S P E t →₀ ℚ, (∀ j, 0 ≤ q j) → quotaMass q = 1 →
    quotaWeight q (fun j => S.c j.1.1 j.1.2) ≤
      quotaSupport (fun v => quotaWeight q (fun j => S.g j.1.1 j.1.2 v))

theorem prices_iff : Prices S P E ↔
    ∀ t, ∃ v, ∀ j : Slots S P E t, S.c j.1.1 j.1.2 ≤ S.g j.1.1 j.1.2 v := by
  apply forall_congr'
  intro t
  refine (compact_quotas_iff_rational_support_tests
    (fun j : Slots S P E t => S.g j.1.1 j.1.2) (fun j => S.c j.1.1 j.1.2)
    (fun j => S.usc _ _) ?_).symm
  intro v w a b ha hb h
  obtain ⟨u,hu⟩ := S.convex (mem_range_self v) (mem_range_self w) ha hb h
  exact ⟨u,fun j => (S.affine _ _ v w u a b ha hb h hu).ge⟩

theorem finite_tests (hp : Prices S P E) (t : X) (n : ℕ)
    (k : Fin n → X × Compacts S.A.carrier)
    (hk : ∀ j, P t (k j).1 ∧ k j ∈ incidence S E) :
    (⋂ j, ((k j).2 : Set S.A.carrier)).Nonempty := by
  obtain ⟨v,hv⟩ := (prices_iff S P E).mp hp t
  refine ⟨v,mem_iInter.mpr fun j => ?_⟩
  obtain ⟨h,e,l,r⟩ := hk j
  rw [r]
  exact hv ⟨⟨_,l⟩,h,e⟩

abbrev UnitAnswer := ULift.{d} (Icc (0 : ℝ) 1)

def pin (X : Type x) (l : UnitAnswer.{d}) : System X UnitAnswer.{d} where
  A := ⟨UnitAnswer, inferInstance, inferInstance, inferInstance⟩
  value := Embedding.refl _
  V := UnitAnswer.{d} → ℝ
  coord := ⟨fun v _ => v.down.val,fun _ _ h => ULift.ext (Subtype.ext (congrFun h l))⟩
  convex := by
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ a b ha hb h
    exact ⟨⟨⟨_,convex_Icc _ _ v.down.property w.down.property ha hb h⟩⟩,rfl⟩
  J := fun _ => ULift.{d} Bool
  g := fun _ j v => if j.down then -v.down.val else v.down.val
  c := fun _ j => if j.down then -l.down.val else l.down.val
  usc := by
    rintro _ ⟨j⟩
    have hc : Continuous (fun v : UnitAnswer.{d} => v.down.val) :=
      continuous_subtype_val.comp continuous_uliftDown
    cases j
    · exact hc.upperSemicontinuous
    · exact hc.neg.upperSemicontinuous
  bounded := by
    rintro _ ⟨j⟩
    refine ⟨1,fun v => ?_⟩
    cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_neg,
      abs_of_nonneg v.down.property.1] <;> exact v.down.property.2
  affine := by
    rintro _ ⟨j⟩ v w u a b _ _ _ h
    have e : u.down.val = a * v.down.val + b * w.down.val := congrFun h l
    cases j
    · exact e
    · simp only [ite_true,e,mul_neg,neg_add]

theorem pin_valid [TopologicalSpace X] [Nonempty X] (l : UnitAnswer.{d})
    (hE : AnalyticSet E) :
    AnalyticSet (incidence (pin X l) E) ∧ Prices (pin X l) P E := by
  let t := Classical.choice (inferInstance : Nonempty X)
  constructor
  · have e : incidence (pin X l) E = E ×ˢ range (level (pin X l) t) := by
      ext p
      exact and_congr_right fun _ => exists_congr fun _ => eq_comm
    rw [e]
    apply analytic_prod hE
    change AnalyticSet (range (fun j : ULift.{d} Bool => level (pin X l) t j))
    exact analyticSet_range_of_polishSpace continuous_of_discreteTopology
  · exact (prices_iff _ _ _).mpr fun _ => ⟨l,fun _ => le_rfl⟩

theorem pin_unique (t : X) (l : UnitAnswer.{d}) (v : (pin X l).A.carrier)
    (h : ∀ j, (pin X l).c t j ≤ (pin X l).g t j v) :
    (pin X l).value v = l :=
  ULift.ext (Subtype.ext (le_antisymm (neg_le_neg_iff.mp (h ⟨true⟩)) (h ⟨false⟩)))

theorem labels {W : Type*} [MeasurableSpace W] [StandardBorelSpace W] (H : Setoid W) :
    Nonempty (Quotient H ↪ UnitAnswer.{d}) := by
  obtain ⟨e,_,hi⟩ := measurable_injection_nat_bool_of_countablySeparated (α := W)
  let c (u : Quotient H) := cantorSetEquivNatToBool.symm (e u.out)
  refine ⟨⟨fun u => ⟨⟨(c u).val,cantorSet_subset_unitInterval (c u).property⟩⟩,?_⟩⟩
  intro u v h
  have hv := congrArg (fun z : UnitAnswer.{d} => z.down.val) h
  have hc : c u = c v := Subtype.ext hv
  exact Quotient.out_injective (hi (cantorSetEquivNatToBool.symm.injective hc))

open Chapter4.FiberTests
variable {I : Type i} {Y : I → Type y} {Z : Type z}
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z]
  [∀ j, MeasurableSpace (Y j)] (L : Setoid Z) (H : ∀ j, Setoid (Y j))

abbrev joint (v w : ∀ j, Y j) : Prop := ∀ j, H j (v j) (w j)

def AllSystems : Prop :=
  let := upgradeStandardBorel X
  ∀ f : X → ∀ j, Y j, Homomorphism P.r (joint H) f →
    ∀ (D : I → Type d) (B : ∀ j, Quotient (H j) → System X (D j)),
    (∀ j u, let F := {t | Quotient.mk (H j) (f t j) = u}
            AnalyticSet (incidence (B j u) F) ∧ Prices (B j u) P F) →
    ∃ r, IsReduction L.r P.r r ∧ ∃ a : ∀ j, D j,
      ∀ j z u, Quotient.mk (H j) (f (r z) j) = u →
        ∃ v, (B j u).value v = a j ∧ ∀ k,
          (B j u).c (r z) k ≤ (B j u).g (r z) k v

variable [Nonempty Z] [StandardBorelSpace Z] [Countable I]

theorem solve (hL : MeasurableSet {p : Z × Z | L p.1 p.2})
    (hp : PrimeToEquality L.r) (hf : AllHomomorphismsForce P.r (joint H) L.r) :
    AllSystems.{d} P L H := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Z
  intro f h D B hB
  obtain ⟨x,g,hg,he⟩ := hf f h
  let r (z : Z) := (g z).val
  have hr : IsReduction L.r P.r r := ⟨measurable_subtype_coe.comp hg, he⟩
  let u (j : I) := Quotient.mk (H j) (f x j)
  have hu (j : I) (z : Z) : Quotient.mk (H j) (f (r z) j) = u j :=
    Quotient.sound ((H j).symm ((g z).property j))
  have hs (j : I) := analytic_constraints_local_solutions_on_copy P L hL.analyticSet
    r hr.1 (fun z w => (hr.2 z w).mp) _ (hB j (u j)).1
    (finite_tests _ _ _ (hB j (u j)).2)
  choose s hm hi hv using hs
  obtain ⟨t,ht,eq⟩ := prime_countable_tuple hp (fun j => (B j (u j)).A.carrier) s hm hi
  let o := Classical.choice (inferInstance : Nonempty Z)
  refine ⟨r ∘ t,hr.comp ht,fun j => (B j (u j)).value (s j (t o)),?_⟩
  intro j z q hq
  have e := hq.symm.trans (hu j (t z))
  rw [e]
  exact ⟨s j (t z),congrArg _ (eq j z o),fun k => hv j (t z) (level _ _ k) ⟨hu j (t z),k,rfl⟩⟩

variable [∀ j, StandardBorelSpace (Y j)] [Nonempty X]

omit [Countable I] [StandardBorelSpace Z] in
theorem force (hH : ∀ j, AnalyticBorelGraph (H j).r) (h : AllSystems.{d} P L H) :
    AllHomomorphismsForce P.r (joint H) L.r := by
  let := upgradeStandardBorel X
  intro f hf
  let e (j : I) := Classical.choice (labels.{d} (H j))
  have ha (j : I) (u : Quotient (H j)) :
      AnalyticSet {t | Quotient.mk (H j) (f t j) = u} := by
    let := upgradeStandardBorel (Y j)
    have he : {t | Quotient.mk (H j) (f t j) = u} =
        (fun t => (f t j,u.out)) ⁻¹' {p : Y j × Y j | H j p.1 p.2} := by
      ext t
      exact ⟨fun hq => Quotient.exact (hq.trans (Quotient.out_eq u).symm),
        fun hq => (Quotient.sound hq).trans (Quotient.out_eq u)⟩
    rw [he]
    exact Chapter1.analytic_preimage_measurable (hH j)
      (((measurable_pi_apply j).comp hf.1).prodMk measurable_const)
  obtain ⟨r,hr,a,hv⟩ := h f hf (fun _ => UnitAnswer.{d}) (fun j u => pin X (e j u))
    (fun j u => pin_valid P _ _ (ha j u))
  let o := Classical.choice (inferInstance : Nonempty Z)
  have eq (j : I) (z : Z) : e j (Quotient.mk (H j) (f (r z) j)) = a j := by
    obtain ⟨v,he,hq⟩ := hv j z _ rfl
    exact (pin_unique _ _ v hq).symm.trans he
  have hj (z : Z) : joint H (f (r o)) (f (r z)) :=
    fun j => Quotient.exact ((e j).injective ((eq j o).trans (eq j z).symm))
  exact ⟨r o,fun z => ⟨r z,hj z⟩,hr.1.subtype_mk,hr.2⟩

end
end InvariantsUniversality.AnalyticQuotas
