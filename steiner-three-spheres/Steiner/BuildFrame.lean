module
public import Steiner.Construct

@[expose] public section

open scoped RealInnerProductSpace Classical

noncomputable section
namespace Steiner.Frame
variable (T : Frame)

def squareRootBall (b : Ball) := Build T.v b.radius ∧ ∀ j, Build T.v (b.center j)

lemma corner_build (i : I) {x : ℝ} (hx : Build T.v x) :
    T.squareRootBall (T.corner i x) := by
  refine ⟨Build.one.sub hx,?_⟩
  intro j
  change Build T.v ((x • T.v i) j)
  rw [PiLp.smul_apply,smul_eq_mul]
  exact hx.mul (Build.coord _ _)

lemma A_build (i : I) : Build T.v (T.A i) := Build.length (Build.coord i)
lemma c_build (i j : I) : Build T.v (T.c i j) :=
  Build.inner (Build.coord i) (Build.coord j)

lemma test_build (i : I) : T.squareRootBall (T.testBall i) := by
  have ha := T.A_gt i
  exact T.corner_build _ (Build.two.div ((T.A_build i).add Build.one) (by linarith))

lemma from_touch {i j : I} (hij : i < j) (h : T.δ i j = 0) :
    ∃ S : T.Inclusive, ∀ b ∈ S.val, T.squareRootBall b := by
  refine ⟨T.with_in ⟨(i,j),hij,h⟩,?_⟩
  intro b hb
  change b ∈ ({insphere,T.testBall i,T.testBall j} : Finset Ball) at hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact ⟨Build.one,fun _ => Build.zero⟩
  · exact T.test_build _
  exact T.test_build _

lemma from_overlap {i j : I} (hij : i ≠ j) (h : T.δ i j < 0) :
    ∃ S : T.Inclusive, ∀ b ∈ S.val, T.squareRootBall b := by
  obtain ⟨⟨x,y,z⟩,hh⟩ := (T.twice_corners hij).exists_iff.mpr h
  obtain ⟨hx,hy,hz⟩ := Build.twiceBuild (T.A_build i) (T.A_build j) (T.c_build i j) (T.A_gt i) hh
  have hv : T.valid (i,i,j) (x,y,z) := by
    refine ⟨Or.inr ⟨⟨rfl,hij⟩,hh.1⟩,?_⟩
    change T.distinct i i j (x,y,z)
    unfold distinct
    rw [T.c_diag]
    exact hh.2
  obtain ⟨p,hp⟩ := T.assign_of_valid hv
  refine ⟨T.without_in p,?_⟩
  intro b hb
  change b ∈ (T.assign p).val at hb
  rw [hp] at hb
  simp only [place,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact T.corner_build _ hx
  · exact T.corner_build _ hy
  exact T.corner_build _ hz

/-- A non-disjoint pair of test balls guarantees a solution whose every
center coordinate and radius is constructible by field operations and
real square roots from the normalized vertex coordinates. -/
theorem squareRoots (h : ¬ T.disjointTests) :
    ∃ S : T.Inclusive, ∀ b ∈ S.val, T.squareRootBall b := by
  unfold disjointTests at h
  push Not at h
  obtain ⟨i,j,ne,h⟩ := h
  rw [T.apart_iff] at h
  rcases (le_of_not_gt h).lt_or_eq with he|he
  · exact T.from_overlap ne he
  rcases ne.lt_or_gt with hi|hi
  · exact T.from_touch hi he
  exact T.from_touch hi ((T.δ_sym _ _).trans he)

end Steiner.Frame
