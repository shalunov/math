module
public import TrackingTaylor14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14 ManyCapture14
variable {I : Type} {p : ℕ} {b : Bool}
def leaf (f : Space (p+1) → ℝ) (t : ℝ) (y : Space p) := f (Local.put t y)
def Leaf2 (f : Space (p+1) → ℝ) (t B : ℝ) := (∀ y,cube y → DifferentiableAt ℝ (leaf f t) y) ∧
  (∀ j y, cube y → DifferentiableAt ℝ (delta j (leaf f t)) y) ∧ ∀ i j y,cube y → |delta i (delta j (leaf f t)) y| ≤ B

theorem tail_update (j : Fin p) (t v : ℝ) (y : Space p) :
    Function.update (Local.put t y) j.succ v = Local.put t (Function.update y j v) := by
  funext i;cases i using Fin.cases with
  | zero => simp [Local.put,Function.update_of_ne (Fin.succ_ne_zero _).symm]
  | succ i => by_cases e : i=j
              · subst i;simp [Local.put]
              simp [Local.put,Function.update_of_ne e,Function.update_of_ne ((Fin.succ_injective _).ne e)]
theorem delta_leaf (j : Fin p) (f : Space (p+1) → ℝ) (t : ℝ) (y : Space p) :
    delta j.succ f (Local.put t y) = delta j (leaf f t) y := by
  unfold delta leaf
  simp_rw [tail_update]
  rfl

theorem head_update (t v : ℝ) (y : Space p) :
    Function.update (Local.put t y) 0 v = Local.put v y := by
  funext i;cases i using Fin.cases with
  | zero => simp [Local.put]
  | succ i => simp [Local.put,Function.update_of_ne (Fin.succ_ne_zero _)]

theorem along_track {f : Space (p+1) → ℝ} {g : ℝ → Space p} {t B : ℝ} (hu : unit t) (hy : cube (g t))
    (hB : 0 ≤ B) (leafs : ∀ᶠ s in 𝓝 t, Leaf2 f s B) (hg : DifferentiableAt ℝ g t)
    (hf : DifferentiableAt ℝ (fun s => f (Local.put s (g s))) t)
    (hgrad : ∀ j : Fin p, ContinuousAt (fun s => delta j.succ f (Local.put s (g s))) t) :
    DifferentiableAt ℝ f (Local.put t (g t)) := by
  let z := Local.put t (g t)
  have cc : ContinuousAt (fun v : Space (p+1) => v 0) z := (continuous_apply 0).continuousAt
  have ct : ContinuousAt (fun v : Space (p+1) => Fin.tail v) z :=
    (continuous_pi fun j => continuous_apply (j.succ : Fin (p+1))).continuousAt
  have cg : ContinuousAt (fun v : Space (p+1) => g (v 0)) z := hg.continuousAt.comp cc
  refine track_diff (C:=(p:ℝ)*p*B) (by positivity) hg hf hgrad ?_
  filter_upwards [cc.tendsto.eventually leafs, cg.tendsto.eventually ((cube_open p).mem_nhds hy),
    ct.tendsto.eventually ((cube_open p).mem_nhds (by simpa [z,Local.put] using hy))] with v hs hw hv
  have H := taylor_leaf hB hs.1 hs.2.1 hs.2.2 hw hv
  simpa only [←delta_leaf,leaf,ManyCapture14.put_tail,Fin.tail] using H

theorem local_active {P : (I → ℝ) → ℝ → Prop} {x t} (hs : Split P x t) (ha : P x t) :
    ∀ᶠ s in 𝓝 t, P x s := by
  rcases hs with e|e
  · exact mem_interior_iff_mem_nhds.mp e
  exact (interior_subset (s := {t | ¬ P x t}) e ha).elim

theorem horizontal_fibres [Fintype I] (un : Scalar b) {f : (I → ℝ) → Space (p+1) → ℝ}
    (hf : SliceGraph b f) {P : (I → ℝ) → ℝ → Prop} (hp : Test b P) {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ x t, P x t → unit t → Leaf2 (f x) t B) :
    Away (fun x t => P x t → unit t → ∀ y, cube y → partialGood f 0 x (Local.put t y)) := by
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
  obtain ⟨K,H⟩ := (((cuts un hp).both regG).both regF).both regA
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,out⟩ := H x
  refine ⟨s,hs,?_⟩
  intro t ht act hu y hy
  by_contra bad
  obtain ⟨_,hgy,hbad⟩ := choice x t ⟨y,cube_box hy,hy,bad⟩
  obtain ⟨⟨⟨split,dg⟩,df⟩,da⟩ := out t ht
  have ev : ∀ᶠ s in 𝓝 t, Leaf2 (f x) s B := by
    filter_upwards [local_active split act,isOpen_Ioo.mem_nhds hu] with s h1 h2
    exact hl x s h1 h2
  have jf := along_track hu hgy hB ev (differentiableAt_pi.mpr dg) df (fun j => (da j).continuousAt)
  have funD := (update_deriv (Local.put t (g x t)) 0 t).differentiableAt
  apply hbad
  apply DifferentiableAt.comp (g := f x) _ _ funD
  rwa [head_update]

/-- Joint first Fréchet differentiability on every point of the full
transverse fibre outside a uniformly finite number of horizontal values. -/
theorem diff_fibres [Fintype I] (un : Scalar b) {f : (I → ℝ) → Space (p+1) → ℝ}
    (hf : SliceGraph b f) {P : (I → ℝ) → ℝ → Prop} (hp : Test b P) {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ x t, P x t → unit t → Leaf2 (f x) t B) :
    Away (fun x t => P x t → unit t → ∀ y,cube y → DifferentiableAt ℝ (f x) (Local.put t y)) := by
  have cg (j : Fin p) := continuous_fibres un (f := fun x => delta j.succ (f x)) (deltaForm hf _) hp (p*B)
    (by intro x t a ht y hy z hz;rw [delta_leaf,delta_leaf];exact lip_partials hB ((hl x t a ht).2.1 j) (fun i => (hl x t a ht).2.2 i j) y hy z hz)
  obtain ⟨K,H⟩ := ((cuts un hp).both (horizontal_fibres un hf hp hB hl)).both (Away.all cg)
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs,out⟩ := H x
  refine ⟨s,hs,?_⟩
  intro t ht act hu y hy
  obtain ⟨⟨sp,dh⟩,da⟩ := out t ht
  apply along_track (g := fun _ => y) hu hy hB _ (differentiableAt_const y)
  · have h := dh act hu y hy
    unfold partialGood at h
    simp_rw [head_update] at h
    exact h
  · intro j
    have A := da j act hu y hy
    have path : ContinuousAt (fun s : ℝ => Local.put s y) t :=
      (Continuous.finCons (A := fun _ : Fin (p+1) => ℝ) continuous_id continuous_const).continuousAt
    exact A.comp (f := fun s => Local.put s y) path
  filter_upwards [local_active sp act,isOpen_Ioo.mem_nhds hu] with s h1 h2
  exact hl x s h1 h2
end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
