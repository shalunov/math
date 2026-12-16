module

public import SeedInstrument

@[expose] public section

/-! Keep the two end qubits, heralding a zero on each unused spectator.
The submatrix is a contraction because it selects distinct basis rows. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

def select (f : X → Y) : Matrix X Y ℂ :=
  Matrix.of fun a b => if f a = b then 1 else 0

lemma select_apply (f : X → Y) (v : Y → ℂ) (x : X) : ((select f).mulVec v) x = v (f x) := by
  simp [select,Matrix.mulVec,dotProduct]

lemma select_iso {f : X → Y} (hf : Function.Injective f) : (select f) * (select f)ᴴ = 1 := by
  ext x x'
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,select,of_apply,
    ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,ite_true]
  by_cases h : x = x'
  · subst x';simp
  · simp [hf.ne (Ne.symm h),Matrix.one_apply,h]

lemma projector_subunit {P : Matrix X X ℂ} (hP : Pᴴ=P) (hp : P*P=P) : P ≤ 1 := by
  have h := (posSemidef_conjTranspose_mul_self (1-P)).nonneg
  rw [conjTranspose_sub,conjTranspose_one,hP,sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero] at h
  exact sub_nonneg.mp h

lemma select_le {f : X → Y} (hf : Function.Injective f) : (select f)ᴴ * (select f) ≤ 1 := by
  apply projector_subunit
  · simp
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (select f),select_iso hf,Matrix.one_mul]

lemma pull_bound {K : Matrix Y X ℂ} (hK : Kᴴ*K ≤ 1) {E : Matrix Y Y ℂ} (h : E ≤ 1) :
    Kᴴ * E * K ≤ 1 := by
  have h' := ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same K).nonneg
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at h'
  exact (sub_nonneg.mp h').trans hK

lemma compose_bound {K : Matrix Y X ℂ} {V : Matrix Z Y ℂ} (hK : Kᴴ*K ≤ 1) (hV : Vᴴ*V ≤ 1) :
    (V*K)ᴴ*(V*K) ≤ 1 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Kᴴ Vᴴ V]
  exact pull_bound hK hV

variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
    [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]
abbrev Two := Bool × Bool
def focus (i j : L) (k : Two) (p : L) : Bool :=
  if p=i then k.1 else if p=j then k.2 else false

lemma injective_focus {i j : L} (h : i ≠ j) : Function.Injective (focus i j) := by
  intro a b e
  exact Prod.ext (by simpa [focus] using congrFun e i)
    (by simpa [focus,Ne.symm h] using congrFun e j)

def kernel (M : Try D) (i j : L) : Matrix Two (Product D) ℂ :=
  select (focus i j) * herald M

lemma marked_filter {v : Product D → ℂ} {i j : L} (he : Edge v i j) :
    ∃ (M : Try D) (r : ℂ), r ≠ 0 ∧
    (kernel M i j)ᴴ * kernel M i j ≤ 1 ∧
    (kernel M i j).mulVec v = pair r := by
  obtain ⟨M,r,hr,_,hM,e⟩ := local_bell he
  refine ⟨M,r,hr,compose_bound hM (select_le (injective_focus he.1)),?_⟩
  rw [kernel,← Matrix.mulVec_mulVec,e]
  funext k
  rw [select_apply]
  simp [bell,focus,Ne.symm he.1]

#print axioms marked_filter
end Marginal.Seed
end
