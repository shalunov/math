module
public import IU1183BoundaryMotion
import all IU1183Localized
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology Filter
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra Representation
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1800000
universe w u v

/-- Simultaneous point swaps depending continuously on both endpoints.
When the endpoints are close, the whole swap is small for the required
diagonal neighborhood. -/
def PairMotion (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) →
    ∃ (D : Set (Y × Y)) (M : Y → Y → Y → Y), (∀ y, D ∈ 𝓝 (y,y)) ∧
      Continuous (fun p : Y × Y × Y => M p.1 p.2.1 p.2.2) ∧
      (∀ x y, Involutive (M x y)) ∧ (∀ x y, M x y x = y) ∧
      ∀ x y z, (x,y) ∈ D → (z,M x y z) ∈ R

theorem SwapData.pairMotion {Y : Type u} [MetricSpace Y] (h : SwapData Y) : PairMotion Y := by
  obtain ⟨P,S,hP,hS,ps,pd,pi,si,st,sb,sd⟩ := h
  intro R hR
  obtain ⟨r,hr,rp,close⟩ := move_radius R hR
  have ho : IsOpen {p : Y × Y | dist p.1 p.2 < r p.1} :=
    isOpen_lt (continuous_fst.dist continuous_snd) (hr.comp continuous_fst)
  let L := fun x y z => 1 - dist (P x y z) x / r x
  let M := fun x y z => S x y (L x y z) z
  refine ⟨_,M,fun y => ho.mem_nhds (show dist y y < r y by rw [dist_self]; exact rp y),?_,?_,?_,?_⟩
  · have cL : Continuous fun p : Y × Y × Y => L p.1 p.2.1 p.2.2 :=
      continuous_const.sub ((hP.dist continuous_fst).div (hr.comp continuous_fst)
        (fun _ => (rp _).ne'))
    exact hS.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (cL.prodMk continuous_snd.snd)))
  · intro x y z
    have eq : L x y (M x y z) = L x y z := by unfold M L; rw [pi]
    change S x y (L x y (M x y z)) (M x y z) = z
    rw [eq]
    exact si x y _ z
  · intro x y
    have h' : L x y x = 1 := by simp [L,ps]
    unfold M
    rw [h',st]
  · intro x y z hd
    by_cases h0 : L x y z ≤ 0
    · unfold M
      rw [sb _ _ _ _ h0]
      exact mem_of_mem_nhds (hR z)
    change dist x y < r x at hd
    have hg : 0 < 1 - dist (P x y z) x / r x := lt_of_not_ge h0
    have hp : dist (P x y z) x < r x := (div_lt_one (rp x)).mp (by linarith)
    have hz : dist x z < 2 * r x := by
      rw [dist_comm]
      linarith [dist_triangle z (P x y z) x,pd x y z]
    have hm : dist (M x y z) z ≤ dist x y := sd _ _ _ _
    rw [dist_comm] at hm
    exact close x z _ (by linarith [rp x]) (by linarith [dist_triangle x z (M x y z)])

theorem PairMotion.of_homeomorph {Y : Type u} {Z : Type v} [TopologicalSpace Y]
    [TopologicalSpace Z] (h : PairMotion Y) (e : Y ≃ₜ Z) : PairMotion Z := by
  intro R hR
  obtain ⟨D,M,hD,hM,hin,he,hc⟩ := h (Prod.map e e ⁻¹' R) (fun y =>
    (e.continuous.prodMap e.continuous).continuousAt (hR (e y)))
  refine ⟨Prod.map e.symm e.symm ⁻¹' D, fun x y z => e (M (e.symm x) (e.symm y) (e.symm z)),
    fun z => (e.symm.continuous.prodMap e.symm.continuous).continuousAt (hD (e.symm z)),
    ?_,?_,?_,?_⟩
  · exact e.continuous.comp (hM.comp ((e.symm.continuous.comp continuous_fst).prodMk
      ((e.symm.continuous.comp continuous_snd.fst).prodMk
        (e.symm.continuous.comp continuous_snd.snd))))
  · intro x y z
    simp only [Homeomorph.symm_apply_apply,hin _ _ _,Homeomorph.apply_symm_apply]
  · intro x y
    exact (congrArg e (he (e.symm x) (e.symm y))).trans (e.apply_symm_apply _)
  · intro x y z hd
    have hh : (e (e.symm z),e (M (e.symm x) (e.symm y) (e.symm z))) ∈ R :=
      hc (e.symm x) (e.symm y) (e.symm z) hd
    rwa [e.apply_symm_apply] at hh

variable {X : Type v} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {b : X → Cardinal.{u}}

theorem reducedProduct_pairMotion (hc : Countable (Varying μ b))
    (hs : ∀ i : Varying μ b, Splittable (μ.restrict {x | b x = i.1.1})) :
    PairMotion (ReducedProduct μ b) := by
  let : Encodable (Varying μ b) := Encodable.ofCountable _
  let : MetricSpace (ReducedProduct μ b) := PiCountable.metricSpace
  exact SwapData.pairMotion (reducedProduct_swapData hs)

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

theorem BoundaryCriteria.pairMotion (h : BoundaryCriteria.{w} P p μ) :
    PairMotion (normBoundary P) ∧ PairMotion (ambientWeakBoundary P) := by
  obtain ⟨b,_,hc,hs,⟨e,f,_⟩,_⟩ := h
  have m := reducedProduct_pairMotion hc (fun i => (hs i).2.1)
  exact ⟨m.of_homeomorph e,m.of_homeomorph f⟩

#print axioms SwapData.pairMotion
#print axioms PairMotion.of_homeomorph
#print axioms reducedProduct_pairMotion
#print axioms BoundaryCriteria.pairMotion
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
