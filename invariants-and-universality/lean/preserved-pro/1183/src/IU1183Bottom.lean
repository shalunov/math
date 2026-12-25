module
public import IU1183BottomShear
import Mathlib.Topology.UrysohnsLemma
@[expose] public section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1600000
variable {Y : Type u} [TopologicalSpace Y] {X : Type v} [MetricSpace X]

/-- Compress the bottom section into a prescribed open neighborhood
over K, fixing the chosen point in each fiber and the fibers off O. -/
theorem bottom (h : ControlledCollapse.{w} Y) (y₀ : Y)
    (U : Set (X × Y × MetricCone (BoundaryHilbert Y))) (hu : IsOpen U)
    (hu0 : ∀ x, (x,y₀,coneVertex _) ∈ U) (K O : Set X)
    (hk : IsClosed K) (ho : IsOpen O) (ko : K ⊆ O) :
    let E := BoundaryHilbert Y
    ∃ T : (X × Y × MetricCone E) ≃ₜ (X × Y × MetricCone E),
      (∀ p, (T p).1 = p.1) ∧
      (∀ x, T (x,y₀,coneVertex E) = (x,y₀,coneVertex E)) ∧
      (∀ p, p.1 ∉ O → T p = p) ∧
      ∀ x ∈ K, ∀ y, T (x,y,coneVertex E) ∈ U := by
  let I := (metricDensity Y).ord.ToType
  let E := BoundaryHilbert Y
  let V := E × E
  let : Infinite I := Cardinal.infinite_iff.mpr
    (h.1.2.2.2.1.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨L,_⟩ := global_split I
  obtain ⟨σ⟩ := sphere_homeo I
  obtain ⟨b,hb,nb⟩ := h.1.unit_code σ
  obtain ⟨r,cr,rb⟩ := MetricExtensor.retraction (HilbertCriteria.domains.{w,u} h.1.1).2.2 hb
  let C : MetricCone E ≃ₜ V := L.trans (Homeomorph.addRight (-(L (coneVertex E))))
  have cz : C (coneVertex E) = 0 := add_neg_cancel _
  let W := (fun z : X × V => (z.1,y₀,C.symm z.2)) ⁻¹' U
  have hw : IsOpen W := hu.preimage (continuous_fst.prodMk
    (continuous_const.prodMk (C.symm.continuous.comp continuous_snd)))
  have hw0 (x : X) : (x,0) ∈ W := by
    change (x,y₀,C.symm 0) ∈ U
    rw [← cz,C.symm_apply_apply]
    exact hu0 _
  obtain ⟨a,ca,pa,small⟩ := Bottom.tolerance W hw hw0
  obtain ⟨χ,hχ0,hχ1,_⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl hk
    (disjoint_left.mpr (fun _ h k => h (ko k)))
  let B (y : Y) : V := (b y - b y₀,0)
  have cB : Continuous B := (hb.continuous.sub continuous_const).prodMk continuous_const
  have bz : B y₀ = 0 := Prod.ext (sub_self _) rfl
  have bn (y : Y) : ‖B y‖ ≤ 2 := by
    change ‖(b y - b y₀,(0:E))‖ ≤ 2
    rw [Prod.norm_def,norm_zero]
    refine max_le ((norm_sub_le _ _).trans ?_) (by norm_num)
    rw [nb,nb]
    norm_num
  let R (k : V) := r (k.1 + b y₀)
  have cR : Continuous R := cr.comp (continuous_fst.add continuous_const)
  have re (y : Y) : R (B y) = y := by
    change r (b y - b y₀ + b y₀) = y
    rw [sub_add_cancel,rb]
  obtain ⟨T,base,fix0,off,sh⟩ := Bottom.shear h.2.2.1 y₀ B cB bz bn R cR re a ca pa χ χ.continuous
  let A := (Homeomorph.refl X).prodCongr ((Homeomorph.refl Y).prodCongr C)
  have az (x : X) (y : Y) : A (x,y,coneVertex E) = (x,y,0) :=
    Prod.ext rfl (Prod.ext rfl cz)
  refine ⟨(A.trans T).trans A.symm,fun p => base (A p),?_,?_,?_⟩
  · intro x
    apply A.symm_apply_eq.mpr
    change T (A (x,y₀,coneVertex E)) = A (x,y₀,coneVertex E)
    rw [az,fix0]
  · intro p hp
    exact A.symm_apply_eq.mpr (off (A p) (hχ0 hp))
  · intro x hx y
    obtain ⟨k,hk',he⟩ := sh x (hχ1 hx) y
    change A.symm (T (A (x,y,coneVertex E))) ∈ U
    rw [az,he]
    exact small x k hk'

#check bottom
#print axioms bottom
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
