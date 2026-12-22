module
public import GenericJoint14
public import RegularFormula14
public import VectorSample14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14 ManyCapture14
variable {I : Type} {p : ℕ} {b : Bool}
theorem continuous_local [Fintype I] (un : Scalar b) {f : (I → ℝ) → Space (p+1) → ℝ}
    (hf : SliceGraph b f) :
    Away (fun x t => unit t → (∃ M, ∀ᶠ s in 𝓝 t, VertLip (f x) s M) →
      ∀ y, cube y → ContinuousAt (f x) (Local.put t y)) := by
  let R := fun x t (y : Space p) => cube y ∧ ¬ ContinuousAt (f x) (Local.put t y)
  have hR : VectorRel b R := by
    intro α U x t y hx ht hy
    exact (ManyCapture14.cube_formula hy).conj (evalFormat (Tame14.cont_format hf) hx (putTerms ht hy)).neg
  obtain ⟨g,hg,choice⟩ := sample_vector un p hR
  have regG : Away (fun x t => ∀ j, DifferentiableAt ℝ (fun s => g x s j) t) :=
    Away.all (fun j => Uniform.regular un (hg j))
  obtain ⟨K,H⟩ := regG.both (Uniform.regular (F := fun x t => f x (Local.put t (g x t))) un (track_form hf hg))
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,out⟩ := H x
  refine ⟨s,hs,?_⟩
  rintro t ht hu ⟨M,lip⟩ y hy
  by_contra bad
  have ⟨_,hgy,hbad⟩ := choice x t ⟨y,cube_box hy,hy,bad⟩
  obtain ⟨der,dt⟩ := out t ht
  apply hbad
  apply track_cont hu hgy (continuousAt_pi.mpr fun j => (der j).continuousAt) dt.continuousAt
  exact lip

theorem horizontal_local [Fintype I] (un : Scalar b) {f : (I → ℝ) → Space (p+1) → ℝ}
    (hf : SliceGraph b f) :
    Away (fun x t => unit t → (∃ B:ℝ, 0≤B ∧ ∀ᶠ s in 𝓝 t, Leaf2 (f x) s B) →
      ∀ y, cube y → partialGood f 0 x (Local.put t y)) := by
  let R := fun x t (y : Space p) => cube y ∧ ¬ partialGood f 0 x (Local.put t y)
  have hR : VectorRel b R := by
    intro α U x t y hx ht hy
    exact (ManyCapture14.cube_formula hy).conj (evalFormat (partial_good_form hf 0) hx (putTerms ht hy)).neg
  obtain ⟨g,hg,choice⟩ := sample_vector un p hR
  have regG : Away (fun x t => ∀ j, DifferentiableAt ℝ (fun s => g x s j) t) := Away.all (fun j => Uniform.regular un (hg j))
  have regF := Uniform.regular (F := fun x t => f x (Local.put t (g x t))) un (track_form hf hg)
  have regA : Away (fun x t => ∀j : Fin p, DifferentiableAt ℝ (fun s => delta j.succ (f x) (Local.put s (g x s))) t) :=
    Away.all fun j => Uniform.regular (F:=fun x t => delta j.succ (f x) (Local.put t (g x t))) un
      (track_form (f:=fun x => delta j.succ (f x)) (deltaForm hf _) hg)
  obtain ⟨K,H⟩ := (regG.both regF).both regA
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,out⟩ := H x
  refine ⟨s,hs,?_⟩
  rintro t ht hu ⟨B,hB,ev⟩ y hy
  by_contra bad
  obtain ⟨_,hgy,hbad⟩ := choice x t ⟨y,cube_box hy,hy,bad⟩
  obtain ⟨⟨dg,df⟩,da⟩ := out t ht
  have jf := along_track hu hgy hB ev (differentiableAt_pi.mpr dg) df (fun j => (da j).continuousAt)
  have funD := (update_deriv (Local.put t (g x t)) 0 t).differentiableAt
  apply hbad
  apply DifferentiableAt.comp (g := f x) _ _ funD
  rwa [head_update]

theorem diff_local [Fintype I] (un : Scalar b) {f : (I → ℝ) → Space (p+1) → ℝ}
    (hf : SliceGraph b f) :
    Away (fun x t => unit t → (∃ B:ℝ, 0≤B ∧ ∀ᶠ s in 𝓝 t, Leaf2 (f x) s B) →
      ∀ y, cube y → DifferentiableAt ℝ (f x) (Local.put t y)) := by
  have cg (j : Fin p) := continuous_local un (f := fun x => delta j.succ (f x)) (deltaForm hf _)
  obtain ⟨K,H⟩ := (horizontal_local un hf).both (Away.all cg)
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,out⟩ := H x
  refine ⟨s,hs,?_⟩
  rintro t ht hu hyp y hy
  obtain ⟨B,hB,ev⟩ := hyp
  obtain ⟨dh,da⟩ := out t ht
  apply along_track (g := fun _ => y) hu hy hB ev (differentiableAt_const y)
  · have h := dh hu ⟨B,hB,ev⟩ y hy
    unfold partialGood at h
    simp_rw [head_update] at h
    exact h
  intro j
  have lips : ∀ᶠ s in 𝓝 t, VertLip (delta j.succ (f x)) s (p*B) := by
    filter_upwards [ev] with s hs
    intro y hy z hz;rw [delta_leaf,delta_leaf]
    exact lip_partials hB (hs.2.1 j) (fun i => hs.2.2 i j) y hy z hz
  have A := da j hu ⟨_,lips⟩ y hy
  have path : ContinuousAt (fun s : ℝ => Local.put s y) t :=
    (Continuous.finCons (A := fun _ : Fin (p+1) => ℝ) continuous_id continuous_const).continuousAt
  exact A.comp (f := fun s => Local.put s y) path

end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
