module

public import BellFourier

@[expose] public section

/-! Exact action of bilateral CNOTs on all Bell words. The two measured
blocks need not be error-free. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash
variable {D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

lemma join_eq (a : Word I) (b : Word J) (z : Word (I ⊕ J)) :
    join a b = z ↔ a = left z ∧ b = right z := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact join_both _

lemma split_ket (x y : Word (I ⊕ J)) (a b : Word I) (c d : Word J) :
    ket x y (join a c) (join b d) =
    ket (left x) (left y) a b * ket (right x) (right y) c d := by
  simp only [ket,join_eq,left_add,right_add,join_left,join_right,dot_split (join a c),
    sign_add]
  by_cases h : b=a+left x <;> by_cases k : d=c+right x <;> simp [h,k]

lemma permute_ket (C : Code D) (x y a b : Word (Raw D)) :
    ket x y (undo C.F C.G a) (undo C.F C.G b) =
      ket (localMap C.F C.G x) (phaseMap C.F C.G y) a b := by
  have h : undo C.F C.G b = undo C.F C.G a + x ↔ b = a + localMap C.F C.G x := by
    constructor
    · intro e
      simpa only [localMap_add,localMap_undo] using congrArg (localMap C.F C.G) e
    · intro e
      rw [← localMap_undo C.F C.G a] at e
      rw [e,← localMap_add,undo_localMap]
  simp only [ket,h,phase_identity]

def triple (a b c : Word D) : Word (Raw D) := join (join a b) c

lemma factor (C : Code D) (x y : Word (Raw D)) (a b u v s t : Word D) :
    ket x y (undo C.F C.G (triple a u s)) (undo C.F C.G (triple b v t)) =
    ket (bitOut C.G x) (phaseOut C.F y) a b *
    ket (right (left x)) (phaseRead C.F C.G y) u v *
    ket (bitRead C.F x) (right y) s t := by
  rw [permute_ket,triple,triple,split_ket,split_ket]
  rfl

/-- A branch after public s,t (computational) and h,l (Walsh) measurements
on the two check blocks. The composite Walsh normalization 1/N is deferred. -/
def branch (C : Code D) (x y : Word (Raw D)) (s t h l a b : Word D) :=
  ∑ u, ∑ v, sign (u ⬝ᵥ h) * sign (v ⬝ᵥ l) *
    ket x y (undo C.F C.G (triple a u s)) (undo C.F C.G (triple b v t))

lemma branch_exact (C : Code D) (x y : Word (Raw D)) (s t h l a b : Word D) :
    branch C x y s t h l a b =
      if s+t=bitRead C.F x ∧ h+l=phaseRead C.F C.G y then
        sign (s ⬝ᵥ right y)*sign (right (left x) ⬝ᵥ l)*
        Fintype.card (Word D)*ket (bitOut C.G x) (phaseOut C.F y) a b
      else 0 := by
  have main :
      branch C x y s t h l a b =
        ket (bitOut C.G x) (phaseOut C.F y) a b *
        ket (bitRead C.F x) (right y) s t *
        (∑ u, ∑ v, sign (u ⬝ᵥ h)*sign (v ⬝ᵥ l)*
        ket (right (left x)) (phaseRead C.F C.G y) u v) := by
    simp only [branch,factor,Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  rw [main,ket_z (bitRead C.F x),ket_x]
  by_cases h₁ : s+t=bitRead C.F x <;> by_cases h₂ : h+l=phaseRead C.F C.G y <;>
    simp only [h₁,h₂,ite_false,ite_true,false_and,true_and,mul_zero,zero_mul] <;> ring

#print axioms branch_exact
end Marginal.Hash
end
