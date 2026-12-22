module
public import FibreCertificate14
public import RegularFormula14
public import VectorSample14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14 ManyCapture14
variable {I : Type} {p : ℕ} {b : Bool}
def VertLip (f : Space (p+1) → ℝ) (t M : ℝ) :=
  ∀ y, cube y → ∀ y', cube y' → dist (f (Local.put t y)) (f (Local.put t y')) ≤ M*dist y y'

theorem track_cont {f : Space (p+1) → ℝ} {g : ℝ → Space p} {t M : ℝ} (ht : unit t)
    (hv : cube (g t)) (hg : ContinuousAt g t) (hf : ContinuousAt (fun s => f (Local.put s (g s))) t)
    (lip : ∀ᶠ s in 𝓝 t, VertLip f s M) : ContinuousAt f (Local.put t (g t)) := by
  let z := Local.put t (g t)
  have cc : ContinuousAt (fun v : Space (p+1) => v 0) z := (continuous_apply 0).continuousAt
  have tail : ContinuousAt (fun v : Space (p+1) => Fin.tail v) z :=
    (continuous_pi (fun j => continuous_apply (j.succ : Fin (p+1)))).continuousAt
  have c1 : ContinuousAt (fun v : Space (p+1) => g (v 0)) z := hg.comp cc
  have c2 : ContinuousAt (fun v : Space (p+1) => f (Local.put (v 0) (g (v 0)))) z := ContinuousAt.comp (g := fun s => f (Local.put s (g s))) (f := fun v : Space (p+1) => v 0) hf cc
  have val : Fin.tail z = g t := Fin.tail_cons _ _
  have bound : ContinuousAt (fun v : Space (p+1) =>
      M*dist (Fin.tail v) (g (v 0)) + dist (f (Local.put (v 0) (g (v 0)))) (f z)) z :=
    (continuousAt_const.mul (tail.dist c1)).add (c2.dist continuousAt_const)
  have B0 : M*dist (Fin.tail z) (g (z 0)) + dist (f (Local.put (z 0) (g (z 0)))) (f z) = 0 := by
    simp only [z,Local.put,Fin.tail_cons,Fin.cons_zero,dist_self,mul_zero,add_zero]
  have ev : ∀ᶠ v in 𝓝 z, cube (Fin.tail v) ∧ cube (g (v 0)) ∧ VertLip f (v 0) M :=
    (tail.tendsto.eventually ((cube_open p).mem_nhds (val.symm ▸ hv))).and
      ((c1.tendsto.eventually ((cube_open p).mem_nhds hv)).and (cc.tendsto.eventually lip))
  rw [Metric.continuousAt_iff']
  intro ε he
  have e := bound.tendsto.eventually (gt_mem_nhds (B0.symm ▸ he))
  filter_upwards [ev,e] with v hs less
  apply (dist_triangle _ (f (Local.put (v 0) (g (v 0)))) _).trans_lt
  apply lt_of_le_of_lt _ less
  apply add_le_add_left
  simpa only [put_tail] using hs.2.2 (Fin.tail v) hs.1 (g (v 0)) hs.2.1

theorem track_form {f : (I → ℝ) → Space (p+1) → ℝ} (hf : SliceGraph b f)
    {g : (I → ℝ) → ℝ → Space p} (hg : Curve b g) :
    MapR b (fun x t => f x (Local.put t (g x t))) := by
  intro α U x t y hx ht hy
  apply Ruled.plug_curve hg hx ht (fun a v => f (x a) (Local.put (t a) v) = y a)
  exact hf (fun j => old (hx j) p) (putTerms (old ht p) (freshV b U p)) (old hy p)

/-- Uniformly finitely many horizontal coordinates contain any failure of
joint continuity whatsoever. Crucially the section point ranges over the whole
open transverse cube, not merely a preselected dense subset. -/
theorem continuous_fibres [Fintype I] (un : Scalar b) {f : (I → ℝ) → Space (p+1) → ℝ}
    (hf : SliceGraph b f) {P : (I → ℝ) → ℝ → Prop} (hp : Test b P) (M : ℝ)
    (hl : ∀ x t, P x t → unit t → VertLip (f x) t M) :
    Away (fun x t => P x t → unit t → ∀ y, cube y → ContinuousAt (f x) (Local.put t y)) := by
  let R := fun x t (y : Space p) => cube y ∧ ¬ ContinuousAt (f x) (Local.put t y)
  have hR : VectorRel b R := by
    intro α U x t y hx ht hy
    exact (ManyCapture14.cube_formula hy).conj (evalFormat (Tame14.cont_format hf) hx (putTerms ht hy)).neg
  obtain ⟨g,hg,choice⟩ := sample_vector un p hR
  have regG : Away (fun x t => ∀ j, DifferentiableAt ℝ (fun s => g x s j) t) :=
    Away.all (fun j => Uniform.regular un (hg j))
  obtain ⟨K,H⟩ := ((cuts un hp).both regG).both (Uniform.regular (F := fun x t => f x (Local.put t (g x t))) un (track_form hf hg))
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,out⟩ := H x
  refine ⟨s,hs,?_⟩
  intro t ht active hu y hy
  by_contra bad
  have ⟨_,hgy,hbad⟩ := choice x t ⟨y,cube_box hy,hy,bad⟩
  obtain ⟨⟨split,der⟩,dt⟩ := out t ht
  have localP : ∀ᶠ t' in 𝓝 t, P x t' := by
    rcases split with a|a
    · exact mem_interior_iff_mem_nhds.mp a
    exact (interior_subset (s := {t | ¬ P x t}) a active).elim
  apply hbad
  apply track_cont hu hgy (continuousAt_pi.mpr fun j => (der j).continuousAt) dt.continuousAt
  filter_upwards [localP,isOpen_Ioo.mem_nhds hu] with t' ht' hu';exact hl x t' ht' hu'

end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
