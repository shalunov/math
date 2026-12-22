module
public import PfaffArcCount14
public import ProjectedComponents14
public import AffineCuts14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Geo Uniform.AffineCuts14 Uniform.Capture14
variable {I J : Type}
def curveHits (P : (I→ℝ)→ℝ→Prop) (g : (I→ℝ)→ℝ→ℝ) (F : J→(I→ℝ)→ℝ→ℝ) (x : I→ℝ) :=
  {y | ∃t,unit t ∧ P x t ∧ (∀j,F j x t=0) ∧ g x t=y}
def Flat (F : (I→ℝ)→ℝ→ℝ) (x : I→ℝ) (t : ℝ) := deriv (F x) t=0
def GoodCurve (g : (I→ℝ)→ℝ→ℝ) (F : J→(I→ℝ)→ℝ→ℝ) (x : I→ℝ) (t : ℝ) :=
  ContinuousAt (g x) t ∧ ∀j,DifferentiableAt ℝ (F j x) t ∧ Split (Flat (F j)) x t

theorem leaf_cell {P : (I→ℝ)→ℝ→Prop} {g : (I→ℝ)→ℝ→ℝ} {F : J→(I→ℝ)→ℝ→ℝ}
    {x : I→ℝ} {a d : ℝ} (good : GoodTime (P x) (GoodCurve g F x) a d)
    (empty : interior (curveHits P g F x)=∅) :
    ({z | ∃t, unit t ∧ (∀j,F j x (AffineCuts14.affine a d t)=0) ∧ g x (AffineCuts14.affine a d t)=z} : Set ℝ).Subsingleton := by
  rintro y ⟨s,hs,Fs,rfl⟩ z ⟨t,ht,Ft,rfl⟩
  rcases good with ⟨e,_⟩|⟨ha,ad,hd,C⟩
  · simp [e,AffineCuts14.affine]
  let u := AffineCuts14.affine a d s
  let v := AffineCuts14.affine a d t
  have hu : u ∈ Ioo a d := affine_inside ad hs
  have hv : v ∈ Ioo a d := affine_inside ad ht
  have same {u v : ℝ} (hu : u∈Ioo a d) (hv : v∈Ioo a d) (uv:u<v)
      (Fu : ∀j,F j x u=0) (Fv : ∀j,F j x v=0) : g x u=g x v := by
    have sub : Icc u v ⊆ Ioo a d := fun w hw=>⟨hu.1.trans_le hw.1,hw.2.trans_lt hv.2⟩
    have all_zero (j) (w) (hw : w∈Ioo a d) : F j x w=0 := by
      have dif z (hz:z∈Ioo a d) := ((C z hz).2.2 j).1
      obtain ⟨z,hz,zero⟩ := exists_hasDerivAt_eq_zero uv
        (fun z hz=>(dif z (sub hz)).continuousAt.continuousWithinAt) ((Fu j).trans (Fv j).symm)
        (fun z hz=>(dif z (sub (Ioo_subset_Icc_self hz))).hasDerivAt)
      have split := Uniform.fixed (P:=Flat (F j)) (x:=x) (fun z hz=>((C z hz).2.2 j).2)
      have flat := split.resolve_right (fun no => no z (sub (Ioo_subset_Icc_self hz)) zero)
      exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz=>(dif z hz).differentiableWithinAt) (fun z hz=>flat z hz) hw hu).trans (Fu j)
    have G : g x '' Ioo a d ⊆ curveHits P g F x := by
      rintro y ⟨z,hz,rfl⟩
      exact ⟨z,⟨ha.trans_lt hz.1,hz.2.trans_le hd⟩,(C z hz).1,fun j=>all_zero j z hz,rfl⟩
    apply thin_const empty (isPreconnected_Ioo.image (g x) (fun z hz=>(C z hz).2.1.continuousWithinAt)) G
      (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
  rcases lt_trichotomy u v with lt|e|gt
  · exact same hu hv lt Fs Ft
  · exact congrArg (g x) e
  exact (same hv hu gt Ft Fs).symm

/-- A lower-dimensional semialgebraic witness chart may carry any fixed
finite list of graph equations. Their primitives need not be definable:
differentiability and generic local constancy of the *zero tests for the
derivatives* suffice. The bound is uniform before all real parameters. -/
theorem projected_curve [Fintype I] (un : Scalar b)
    {P : (I→ℝ)→ℝ→Prop} (hp : Uniform.Test b P) {g : (I→ℝ)→ℝ→ℝ} {F : J→(I→ℝ)→ℝ→ℝ}
    (good : Away (GoodCurve g F)) :
    ∃K,∀x,interior (curveHits P g F x)=∅ → Size (· ∈ curveHits P g F x) K := by
  obtain ⟨N,H⟩ := good
  have hq : Away (fun x t=> P x t → unit t → GoodCurve g F x t) := by
    refine ⟨N,fun x=>?_⟩
    obtain ⟨s,hs,he⟩ := H x
    exact ⟨s,hs,fun t ht _ _=>he t ht⟩
  obtain ⟨L,C⟩ := time_cells un hp hq
  refine ⟨L,fun x empty=>?_⟩
  obtain ⟨a,d,cov⟩ := C x
  let Z (i : Fin L) (z : ℝ) := GoodTime (P x) (GoodCurve g F x) (a i) (d i) ∧
    ∃s,unit s ∧ (∀j,F j x (AffineCuts14.affine (a i) (d i) s)=0) ∧ g x (AffineCuts14.affine (a i) (d i) s)=z
  have h : Size (·∈curveHits P g F x) (Fintype.card (Fin L)*1) := by
    apply Size.cover Z
    · rintro z ⟨t,ut,pt,fz,rfl⟩
      obtain ⟨i,good,s,hs,he⟩ := cov t ut pt
      exact ⟨i,good,s,hs,he.symm ▸ fz,congrArg (g x) he⟩
    intro i
    apply Size.singleton
    rintro y z ⟨good,hy⟩ ⟨_,hz⟩
    exact leaf_cell good empty hy hz
  simpa using h
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
