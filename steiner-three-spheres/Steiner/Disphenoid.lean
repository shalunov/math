module
public import Steiner.Family
public import Steiner.Eliminate

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


namespace Disphenoid
open Elim

/-! The integer disphenoid scaled by 13/12, so that the inradius is one. -/
def verts : I → V :=
  ![vec (13/3) (13/4) (13/12), vec (13/3) (-13/4) (-13/12),
    vec (-13/3) (13/4) (-13/12), vec (-13/3) (-13/4) (13/12)]

def normals : I → V :=
  ![vec (-3/13) (-4/13) (-12/13), vec (-3/13) (4/13) (12/13),
    vec (3/13) (-4/13) (12/13), vec (3/13) (4/13) (-12/13)]

theorem unit (i : I) : ‖normals i‖ = 1 := by
  apply unit_of_dot
  fin_cases i <;> dsimp [normals] <;> rw [dot] <;> norm_num

theorem incident {i j : I} (h : i ≠ j) : ⟪normals i,verts j⟫ = 1 := by
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals dsimp [normals,verts]; rw [dot]; norm_num

theorem inside (i : I) : ⟪normals i,verts i⟫ < 1 := by
  fin_cases i <;> dsimp [normals,verts] <;> rw [dot] <;> norm_num

lemma spans (x : V) : ∃ a : I → ℝ, (∑ i, a i) = 1 ∧ (∑ i, a i • verts i) = x := by
  let u := x 0*3/13
  let v := x 1*4/13
  let w := x 2*12/13
  refine ⟨![(1+u+v+w)/4,(1+u-v-w)/4,(1-u+v-w)/4,(1-u-v+w)/4],?_,?_⟩
  · simp [Fin.sum_univ_four]; ring
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four,verts,vec,u,v,w] <;> ring

def T : Frame := ⟨verts,normals,unit,incident,inside,spans⟩

lemma sq (i : I) : T.A i ^ 2 = 2197/72 := by
  rw [← Frame.c_diag]
  fin_cases i <;> dsimp [Frame.c,T,verts] <;> rw [dot] <;> norm_num

lemma small_dot {i j : I} (h : i ≠ j) : T.c i j ≤ 169/24 := by
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals dsimp [Frame.c,T,verts]; rw [dot]; norm_num

lemma separation {i j : I} (h : i ≠ j) : 0 < T.δ i j := by
  have eq := (sq_eq_sq₀ (show 0 ≤ T.A i by linarith [T.A_gt i])
    (show 0 ≤ T.A j by linarith [T.A_gt j])).mp ((sq i).trans (sq j).symm)
  unfold Frame.δ gap
  rw [eq]
  nlinarith [T.A_gt j,sq j,small_dot h]

theorem counts : T.h = 0 ∧ Nat.card T.Strict = 4 ∧ Nat.card T.Inclusive = 4 := by
  have hh : T.h = 0 := by
    rw [T.h_sum]
    simp [(separation (i:=0) (j:=1) (by decide)).ne',
      (separation (i:=0) (j:=2) (by decide)).ne',
      (separation (i:=0) (j:=3) (by decide)).ne',
      (separation (i:=1) (j:=2) (by decide)).ne',
      (separation (i:=1) (j:=3) (by decide)).ne',
      (separation (i:=2) (j:=3) (by decide)).ne']
  obtain ⟨_,_,_,hs,hi,_⟩ := T.steiner_count
  rw [hh] at hs hi
  exact ⟨hh,hs,hi⟩

lemma contactEquation {i j : I} {x y h : ℝ}
    (hh : -144 * (T.c i j + 1) = h)
    (e : Q (T.A i) (T.A j) (T.c i j) x y = 0) :
    E 2125 2125 h 288 x y = 0 := by
  unfold Q at e
  rw [sq i,sq j] at e
  unfold E
  rw [← hh]
  linear_combination 72*e

lemma dot01 : -144 * (T.c 0 1 + 1) = -1158 := by
  change -144 * (⟪vec (13/3) (13/4) (13/12),
    vec (13/3) (-13/4) (-13/12)⟫ + 1) = _
  rw [dot]; norm_num

lemma dot02 : -144 * (T.c 0 2 + 1) = 1208 := by
  change -144 * (⟪vec (13/3) (13/4) (13/12),
    vec (-13/3) (13/4) (-13/12)⟫ + 1) = _
  rw [dot]; norm_num

lemma dot03 : -144 * (T.c 0 3 + 1) = 3912 := by
  change -144 * (⟪vec (13/3) (13/4) (13/12),
    vec (-13/3) (-13/4) (13/12)⟫ + 1) = _
  rw [dot]; norm_num

lemma dot12 : -144 * (T.c 1 2 + 1) = 3912 := by
  change -144 * (⟪vec (13/3) (-13/4) (-13/12),
    vec (-13/3) (13/4) (-13/12)⟫ + 1) = _
  rw [dot]; norm_num

lemma dot13 : -144 * (T.c 1 3 + 1) = 1208 := by
  change -144 * (⟪vec (13/3) (-13/4) (-13/12),
    vec (-13/3) (-13/4) (13/12)⟫ + 1) = _
  rw [dot]; norm_num

lemma dot23 : -144 * (T.c 2 3 + 1) = -1158 := by
  change -144 * (⟪vec (-13/3) (13/4) (-13/12),
    vec (-13/3) (-13/4) (13/12)⟫ + 1) = _
  rw [dot]; norm_num

end Disphenoid
end Steiner
