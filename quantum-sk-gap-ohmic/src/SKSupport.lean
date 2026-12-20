module
public import SKColors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix

inductive Supported (S : Finset (Fin n)) : Mat (Cube n) → Prop
  | one : Supported S 1
  | x {i} : i ∈ S → Supported S (X i)
  | z {i} : i ∈ S → Supported S (Z i)
  | mul {A B} : Supported S A → Supported S B → Supported S (A * B)
  | phase {c : ℂ} {A} : ‖c‖ = 1 → Supported S A → Supported S (c • A)

variable {S T : Finset (Fin n)} {A B : Mat (Cube n)}

theorem support_y {i : Fin n} (h : i ∈ S) : Supported S (Y i) :=
  .phase (by simp) (.mul (.z h) (.x h))

theorem support_star (h : Supported S A) : Supported S (star A) := by
  induction h with
  | one => rw [star_one];exact .one
  | x m => rw [X_star];exact .x m
  | z m => rw [Z_star];exact .z m
  | mul _ _ u v => rw [star_mul];exact .mul v u
  | phase w _ u =>
    rw [star_smul]
    exact .phase (by simpa using w) u

theorem support_string (h : Supported S A) : stringUnit A := by
  induction h with
  | one => exact string_one
  | x => exact string_X _
  | z => exact string_Z _
  | mul _ _ u v => exact string_prod u v
  | phase w _ u => exact string_phase u w

theorem xz_separate {i j : Fin n} (h : i ≠ j) : Commute (X i) (Z j) := by
  change X i * Z j = Z j * X i
  ext x y
  rw [X_left,X_right]
  by_cases w : Micro.flip i x = y
  · subst y
    simp [Z,Micro.sign,Micro.flip,h.symm]
  · have v : x ≠ Micro.flip i y := fun q => w (by rw [q,twice])
    simp [Z,w,v]

theorem support_extend (h : Supported S A)
    (hx : ∀ i ∈ S, Commute (X i) B) (hz : ∀ i ∈ S, Commute (Z i) B) :
    Commute A B := by
  induction h with
  | one => exact Commute.one_left _
  | x m => exact hx _ m
  | z m => exact hz _ m
  | mul _ _ u v => exact u.mul_left v
  | phase _ _ u => exact u.smul_left _

theorem disjoint_comm (h : Disjoint S T) (ha : Supported S A) (hb : Supported T B) :
    Commute A B := by
  have ne (i) (u : i ∈ S) (j) (v : j ∈ T) : i ≠ j :=
    fun eq => Finset.disjoint_left.mp h u (eq.symm ▸ v)
  apply support_extend ha
  · intro i u
    exact (support_extend hb (fun j _ => X_comm j i)
      (fun j v => (xz_separate (ne i u j v)).symm)).symm
  · intro i u
    exact (support_extend hb (fun j v => xz_separate (ne i u j v).symm)
      (fun _ _ => diag_comm _ _)).symm

-- REPORTS
end SK
end
end
#check SK.support_y
#print axioms SK.support_y
#check SK.support_star
#print axioms SK.support_star
#check SK.support_string
#print axioms SK.support_string
#check SK.xz_separate
#print axioms SK.xz_separate
#check SK.support_extend
#print axioms SK.support_extend
#check SK.disjoint_comm
#print axioms SK.disjoint_comm
