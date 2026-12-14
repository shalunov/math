module
public import Steiner.Count
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

def vec (a b c : ℝ) : V := WithLp.toLp 2 ![a,b,c]

lemma dot (x y z a b c : ℝ) : ⟪vec x y z, vec a b c⟫ = x*a+y*b+z*c := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_three]
  ring

lemma unit_of_dot {v : V} (h : ⟪v,v⟫ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

/-- First pair of vertices in the plane z=s; second pair in z=-t. -/
structure Family where
  s : ℝ
  t : ℝ
  p : ℝ
  q : ℝ
  S : 1 < s
  T : 1 < t
  P : 0 < p
  Q : 0 < q
  psq : p^2 = t^2-1
  qsq : q^2 = s^2-1

namespace Family
variable (w : Family)

def u := (w.s+w.t)/w.p
def v := (w.s+w.t)/w.q

lemma sp : 0 < w.s := by linarith [w.S]
lemma tp : 0 < w.t := by linarith [w.T]
lemma stp : 0 < w.s+w.t := add_pos w.sp w.tp
lemma up : 0 < w.u := div_pos w.stp w.P
lemma vp : 0 < w.v := div_pos w.stp w.Q

def verts : I → V :=
  ![vec w.u 0 w.s, vec (-w.u) 0 w.s, vec 0 w.v (-w.t), vec 0 (-w.v) (-w.t)]

def normals : I → V :=
  ![vec (-w.p/w.t) 0 (-1/w.t), vec (w.p/w.t) 0 (-1/w.t),
    vec 0 (-w.q/w.s) (1/w.s), vec 0 (w.q/w.s) (1/w.s)]

lemma unit (i : I) : ‖w.normals i‖ = 1 := by
  have hs := w.sp
  have ht := w.tp
  apply unit_of_dot
  fin_cases i <;> dsimp [normals] <;> rw [dot] <;> field_simp <;>
    linarith only [w.psq,w.qsq]

lemma incident {i j : I} (h : i ≠ j) : ⟪w.normals i,w.verts j⟫ = 1 := by
  have hs := w.sp
  have ht := w.tp
  have hp := w.P
  have hq := w.Q
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals simp [normals,verts,dot,u,v]; field_simp
  all_goals ring

lemma inside (i : I) : ⟪w.normals i,w.verts i⟫ < 1 := by
  have hs := w.sp
  have ht := w.tp
  have hp := w.P
  have hq := w.Q
  fin_cases i <;> simp [normals,verts,dot,u,v] <;> field_simp <;> linarith

lemma spans (x : V) : ∃ a : I → ℝ, (∑ i, a i) = 1 ∧ (∑ i, a i • w.verts i) = x := by
  let a := (x 2+w.t)/(w.s+w.t)
  let b := (w.s-x 2)/(w.s+w.t)
  have hd := w.stp
  have hu := w.up
  have hv := w.vp
  refine ⟨![(a+x 0/w.u)/2,(a-x 0/w.u)/2,(b+x 1/w.v)/2,(b-x 1/w.v)/2], ?_, ?_⟩
  · simp [Fin.sum_univ_four,a,b]; field_simp; ring
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four,verts,vec,a,b] <;> field_simp <;> ring

def frame : Frame := ⟨w.verts,w.normals,w.unit,w.incident,w.inside,w.spans⟩

end Family
end Steiner
