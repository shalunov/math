module
public import FiniteSmoothLocus14
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open SurfaceSigns
variable {m p n : ℕ}

abbrev Index (p n : ℕ) := Fin p → Fin p ⊕ Fin n
def extend (f : Space p → Space n) (j : Fin p ⊕ Fin n) (z : Space p) : ℝ :=
  j.elim (fun i => z i) (fun i => f z i)
def minorMap (f : Space p → Space n) (s : Index p n) (z : Space p) : Space p :=
  fun i => extend f (s i) z
def matrixAt (f : Space p → Space n) (z : Space p) (s : Index p n) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => delta j (extend f (s i)) z
def Wins (f : Space p → Space n) (z : Space p) (s : Index p n) :=
  ∀ t, |(matrixAt f z t).det| ≤ |(matrixAt f z s).det|

theorem max_exists (f : Space p → Space n) (z : Space p) : ∃ s, Wins f z s := by
  classical
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun t => |(matrixAt f z t).det|) ⟨(Sum.inl : Index p n),Finset.mem_univ _⟩
  exact ⟨s,fun t => hs t (Finset.mem_univ _)⟩

theorem id_minor (f : Space p → Space n) (z : Space p) :
    matrixAt f z Sum.inl = 1 := by
  classical
  ext i j
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i
  change delta j L z = _
  rw [delta_eq_part L.differentiableAt,SurfaceSigns.part,L.fderiv,Matrix.one_apply]
  by_cases h : i = j
  · subst j;simp [L,axis]
  simp [L,axis,h]

theorem det_pos {f : Space p → Space n} {s z} (h : Wins f z s) : 0 < |(matrixAt f z s).det| := by
  have hh := h Sum.inl
  rw [id_minor,Matrix.det_one,abs_one] at hh
  linarith

theorem expand (L : Space p →L[ℝ] ℝ) (v : Space p) :
    L v = ∑ i, v i * L (axis i) := by
  have h : (∑ i, v i • axis i) = v := by
    funext j
    simp [axis,Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [← h]
  simp [map_sum,map_smul]

theorem lin_minor {f : Space p → Space n} {s : Index p n} {z : Space p} {N : ℕ}
    (hN : 0<N) (h : ContDiffAt ℝ N f z) :
    ContDiffAt ℝ N (minorMap f s) z ∧
      ∀ v, fderiv ℝ (minorMap f s) z v = (matrixAt f z s).mulVec v := by
  let F := minorMap f s
  have cs (j : Fin p ⊕ Fin n) : ContDiffAt ℝ N (extend f j) z := by
    rcases j with i|i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).contDiff.contDiffAt
    exact contDiffAt_pi.mp h i
  have hF : ContDiffAt ℝ N F z := contDiffAt_pi.mpr fun i => cs (s i)
  have hn : (N:WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨hF,?_⟩
  intro v
  funext i
  have d := (hF.differentiableAt hn).hasFDerivAt
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i
  have hh := P.hasFDerivAt.comp z d
  have eqv := congrArg (fun L : Space p →L[ℝ] ℝ => L v) hh.fderiv
  change _ = ((fderiv ℝ F z) v) i at eqv
  rw [← eqv]
  change (fderiv ℝ (extend f (s i)) z) v = ∑ j, delta j (extend f (s i)) z * v j
  rw [expand]
  apply Finset.sum_congr rfl
  intro j _
  rw [delta_eq_part ((cs _).differentiableAt hn),mul_comm]
  rfl

theorem bounded_coeff {f : Space p → Space n} {s z} (h : Wins f z s)
    (row : Fin p ⊕ Fin n) (c : Fin p → ℝ)
    (e : (fun i => delta i (extend f row) z) = ∑ k, c k • matrixAt f z s k) (j : Fin p) :
    |c j| ≤ 1 := by
  classical
  let A := matrixAt f z s
  have eqM : matrixAt f z (Function.update s j row) = A.updateRow j (fun t => delta t (extend f row) z) := by
    ext a k
    change delta k (extend f (Function.update s j row a)) z = A.updateRow j (fun t => delta t (extend f row) z) a k
    by_cases hh : a=j
    · subst a;rw [Function.update_self,Matrix.updateRow_self]
    rw [Function.update_of_ne hh,Matrix.updateRow_ne hh];rfl
  have hdet := h (Function.update s j row)
  rw [eqM,e,Matrix.det_updateRow_sum,smul_eq_mul,abs_mul] at hdet
  have hp := det_pos h
  change 0 < |A.det| at hp
  change |c j| * |A.det| ≤ |A.det| at hdet
  exact le_of_mul_le_mul_right (hdet.trans_eq (one_mul _).symm) hp

end EAC.ResultI.Count.HP.Uniform.Minor14
end
