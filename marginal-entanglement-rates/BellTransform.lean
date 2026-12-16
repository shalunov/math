module

public import BellCode
public import Mathlib.Tactic.Ring

@[expose] public section


/-! The two local reversible CNOT circuits on basis indices. Their
contragredient action on phase errors follows from a dot-product identity,
not an assumption that bit and phase syndromes are independent. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash
variable {D S I J : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def join (a : Word I) (b : Word J) : Word (I ⊕ J) := Sum.elim a b

@[simp] lemma join_left (a : Word I) (b : Word J) : left (join a b) = a := rfl
@[simp] lemma join_right (a : Word I) (b : Word J) : right (join a b) = b := rfl
@[simp] lemma join_both (x : Word (I ⊕ J)) : join (left x) (right x) = x := by
  funext i;cases i <;> rfl
@[simp] lemma left_add (a b : Word (I ⊕ J)) : left (a+b) = left a + left b := rfl
@[simp] lemma right_add (a b : Word (I ⊕ J)) : right (a+b) = right a + right b := rfl

lemma join_add (a b : Word I) (c d : Word J) :
    join (a+b) (c+d) = join a c + join b d := by
  funext i; cases i <;> rfl

lemma dot_split (x y : Word (I ⊕ J)) :
    x ⬝ᵥ y = left x ⬝ᵥ left y + right x ⬝ᵥ right y := by
  rw [dotProduct,Fintype.sum_sum_type];rfl

lemma dual (A : Rows S D) (x : Word D) (y : Word S) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

def forward (A : Rows S D) (x : Word (D ⊕ S)) : Word (D ⊕ S) :=
  join (left x) (readout A (left x) (right x))

def backward (A : Rows S D) (x : Word (D ⊕ S)) : Word (D ⊕ S) :=
  join (left x + Aᵀ *ᵥ right x) (right x)

lemma forward_invol (A : Rows S D) (x : Word (D ⊕ S)) :
    forward A (forward A x) = x := by
  simp only [forward,readout,join_left,join_right,← add_assoc,word_double,zero_add,join_both]

lemma backward_invol (A : Rows S D) (x : Word (D ⊕ S)) :
    backward A (backward A x) = x := by
  simp only [backward,join_left,join_right,add_assoc,word_double,add_zero,join_both]

lemma forward_add (A : Rows S D) (x y : Word (D ⊕ S)) :
    forward A (x+y) = forward A x + forward A y := by
  simp only [forward,readout,left_add,right_add,Matrix.mulVec_add]
  rw [add_add_add_comm,join_add]

lemma backward_add (A : Rows S D) (x y : Word (D ⊕ S)) :
    backward A (x+y) = backward A x + backward A y := by
  simp only [backward,left_add,right_add,Matrix.mulVec_add]
  rw [add_add_add_comm,join_add]

lemma forward_dual (A : Rows S D) (x y : Word (D ⊕ S)) :
    forward A x ⬝ᵥ y = x ⬝ᵥ backward A y := by
  rw [dot_split,dot_split x]
  simp only [backward,forward,readout,join_left,join_right,add_dotProduct,dotProduct_add,
    dual,add_assoc]

lemma backward_dual (A : Rows S D) (x y : Word (D ⊕ S)) :
    backward A x ⬝ᵥ y = x ⬝ᵥ forward A y := by
  rw [dotProduct_comm,← forward_dual,dotProduct_comm]

def localMap (F : Rows D (Aux D)) (G : Rows D D) (x : Word (Raw D)) : Word (Raw D) :=
  join (backward G (left x)) (bitRead F x)
def undo (F : Rows D (Aux D)) (G : Rows D D) (x : Word (Raw D)) : Word (Raw D) :=
  forward F (join (backward G (left x)) (right x))
def phaseMap (F : Rows D (Aux D)) (G : Rows D D) (y : Word (Raw D)) : Word (Raw D) :=
  join (forward G (phaseLift F y)) (right y)

lemma localMap_add (F : Rows D (Aux D)) (G : Rows D D) (x y : Word (Raw D)) :
    localMap F G (x+y) = localMap F G x + localMap F G y := by
  simp only [localMap,bitRead,readout,left_add,right_add,backward_add,Matrix.mulVec_add]
  rw [add_add_add_comm,join_add]

lemma undo_localMap (F : Rows D (Aux D)) (G : Rows D D) (x : Word (Raw D)) :
    undo F G (localMap F G x) = x := by
  simp only [localMap,undo,join_left,join_right,backward_invol]
  exact forward_invol F x

lemma localMap_undo (F : Rows D (Aux D)) (G : Rows D D) (x : Word (Raw D)) :
    localMap F G (undo F G x) = x := by
  simp only [localMap,undo,bitRead,forward,readout,join_left,join_right,backward_invol,
    ← add_assoc,word_double,zero_add,join_both]

lemma phase_identity (F : Rows D (Aux D)) (G : Rows D D)
    (x y : Word (Raw D)) : undo F G x ⬝ᵥ y = x ⬝ᵥ phaseMap F G y := by
  rw [undo,forward_dual,dot_split,dot_split x]
  simp only [join_left,join_right,phaseMap,backward_dual]
  rfl

#print axioms phase_identity
end Marginal.Hash
end
