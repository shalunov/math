module
public import IU1183Motion
import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

private theorem move_radius {Y : Type u} [MetricSpace Y]
    (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ r : Y → ℝ, Continuous r ∧ (∀ y, 0 < r y) ∧
      ∀ y z w, dist y z < 3*r y → dist y w < 3*r y → (z,w) ∈ R := by
  let B := (interior R)ᶜ
  by_cases he : B.Nonempty
  · let d (y : Y) := infDist (y,y) B
    have hd : Continuous d := (continuous_infDist_pt B).comp (continuous_id.prodMk continuous_id)
    have hp (y : Y) : 0 < d y :=
      (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos he).mp
        (fun h => h (mem_interior_iff_mem_nhds.mpr (hR y)))
    refine ⟨fun y => d y / 3, hd.div_const _, fun y => div_pos (hp y) (by norm_num),?_⟩
    intro y z w h k
    by_contra hc
    have q : d y ≤ dist (y,y) (z,w) :=
      infDist_le_dist_of_mem (show (z,w) ∈ B from fun t => hc (interior_subset t))
    exact (max_lt (show dist y z < d y by linarith) (show dist y w < d y by linarith)).not_ge q
  · exact ⟨fun _ => 1,continuous_const,fun _ => zero_lt_one,fun _ z w _ _ =>
      interior_subset (Classical.byContradiction fun h => he ⟨(z,w),h⟩)⟩

/-- A proxy ignoring the possible support of the transposition makes the
cut size invariant under a second application, even with local control. -/
theorem SwapData.localMotion {Y : Type u} [MetricSpace Y] (h : SwapData Y) :
    LocalMotion Y := by
  obtain ⟨P,S,hP,hS,ps,pd,pi,si,st,sb,sd⟩ := h
  intro R hR
  obtain ⟨r,hr,rp,close⟩ := move_radius R hR
  have ho : IsOpen {p : Y × Y | dist p.1 p.2 < r p.1} :=
    isOpen_lt (continuous_fst.dist continuous_snd) (hr.comp continuous_fst)
  refine ⟨_,fun y => ho.mem_nhds (show dist y y < r y by rw [dist_self]; exact rp y),?_⟩
  intro a ha hd
  let L := fun y t z => min t (1 - dist (P y (a y) z) y / r y)
  let M := fun y t z => S y (a y) (L y t z) z
  have hi (y t) : Involutive (M y t) := by
    intro z
    have eq : L y t (M y t z) = L y t z := by unfold M L; rw [pi]
    change S y (a y) (L y t (M y t z)) (M y t z) = z
    rw [eq]
    exact si y (a y) _ z
  refine ⟨M,?_,hi,?_,?_,?_⟩
  · have cP : Continuous fun p : Y × ℝ × Y => P p.1 (a p.1) p.2.2 :=
      hP.comp (continuous_fst.prodMk ((ha.comp continuous_fst).prodMk continuous_snd.snd))
    have cL : Continuous fun p : Y × ℝ × Y => L p.1 p.2.1 p.2.2 :=
      continuous_snd.fst.min (continuous_const.sub ((cP.dist continuous_fst).div
        (hr.comp continuous_fst) (fun p => (rp _).ne')))
    exact hS.comp (continuous_fst.prodMk ((ha.comp continuous_fst).prodMk
      (cL.prodMk continuous_snd.snd)))
  · intro y
    have h' : L y 1 y = 1 := by simp [L,ps]
    have hz : M y 1 y = a y := by unfold M; rw [h',st]
    exact (congrArg (M y 1) hz.symm).trans (hi y 1 y)
  · intro y t z ht
    exact sb _ _ _ _ ((min_le_left _ _).trans ht)
  · intro y t z
    by_cases h0 : L y t z ≤ 0
    · unfold M
      rw [sb _ _ _ _ h0]
      exact mem_of_mem_nhds (hR z)
    have hd' : dist y (a y) < r y := hd y
    have hg : 0 < 1 - dist (P y (a y) z) y / r y :=
      (lt_of_not_ge h0).trans_le (min_le_right _ _)
    have hp : dist (P y (a y) z) y < r y := (div_lt_one (rp y)).mp (by linarith)
    have hz : dist y z < 2 * r y := by
      rw [dist_comm]
      linarith [dist_triangle z (P y (a y) z) y,pd y (a y) z]
    have hm : dist (M y t z) z ≤ dist y (a y) := sd _ _ _ _
    rw [dist_comm] at hm
    exact close y z _ (by linarith [rp y]) (by linarith [dist_triangle y z (M y t z)])

theorem LocalMotion.of_homeomorph {Y : Type u} {Z : Type v} [TopologicalSpace Y]
    [TopologicalSpace Z] (h : LocalMotion Y) (e : Y ≃ₜ Z) : LocalMotion Z := by
  intro R hR
  obtain ⟨D,hD,f⟩ := h (Prod.map e e ⁻¹' R) (fun y =>
    (e.continuous.prodMap e.continuous).continuousAt (hR (e y)))
  refine ⟨Prod.map e.symm e.symm ⁻¹' D,fun z =>
    (e.symm.continuous.prodMap e.symm.continuous).continuousAt (hD (e.symm z)),?_⟩
  intro a ha hd
  obtain ⟨M,hM,hin,he,hz,hc⟩ := f (e.symm ∘ a ∘ e)
    (e.symm.continuous.comp (ha.comp e.continuous)) (fun y => by
      have hh : (e.symm (e y),e.symm (a (e y))) ∈ D := hd (e y)
      rwa [e.symm_apply_apply] at hh)
  refine ⟨fun y t z => e (M (e.symm y) t (e.symm z)),?_,?_,?_,?_,?_⟩
  · exact e.continuous.comp (hM.comp ((e.symm.continuous.comp continuous_fst).prodMk
      (continuous_snd.fst.prodMk (e.symm.continuous.comp continuous_snd.snd))))
  · intro y t z
    simp only [Homeomorph.symm_apply_apply,hin _ _ _,Homeomorph.apply_symm_apply]
  · intro y
    have hh := he (e.symm y)
    simp only [Function.comp_apply,Homeomorph.apply_symm_apply] at hh
    exact (congrArg e hh).trans (e.apply_symm_apply _)
  · intro y t z ht
    exact (congrArg e (hz (e.symm y) _ (e.symm z) ht)).trans (e.apply_symm_apply _)
  · intro y t z
    have hh : (e (e.symm z),e (M (e.symm y) t (e.symm z))) ∈ R :=
      hc (e.symm y) t (e.symm z)
    rwa [e.apply_symm_apply] at hh

#print axioms SwapData.localMotion
#print axioms LocalMotion.of_homeomorph
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

