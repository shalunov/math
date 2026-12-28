import IU13BCandidateComplete
import IU13BPrepareCH

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

/-! Fixed finite syntax, interpreted on arbitrary internal sets.
Assignments are nested pairs, of sufficient length for this formula.
The quantifier step places its witness at the head of the tuple. -/
def FieldAt (M : ZFCModel.{0}) : Nat → M.obj → M.obj → Prop
  | 0, p, x => ∃ y, p = M.ordered x y
  | i+1, p, x => ∃ y q, p = M.ordered y q ∧ FieldAt M i q x

theorem dFieldAt (M : ZFCModel.{0}) (n p x : Nat) :
    M.D (fun s => FieldAt M n (s p) (s x)) := by
  induction n generalizing p x with
  | zero => simp only [FieldAt]; int16410
  | succ n ih =>
    simp only [FieldAt]
    apply D.some
    apply D.some
    exact (D.orderedEq M (p+2) 1 0).both (ih 0 (x+2))

theorem field_unique {n : Nat} (v : FieldAt M n p x) (w : FieldAt M n p y) : x = y := by
  induction n generalizing p with
  | zero =>
    obtain ⟨_,rfl⟩ := v
    obtain ⟨_,e⟩ := w
    exact (ordered_inj (M := M) e).1
  | succ n ih =>
    obtain ⟨_,_,rfl,t⟩ := v
    obtain ⟨_,_,e,u⟩ := w
    obtain ⟨_,rfl⟩ := ordered_inj (M := M) e
    exact ih t u

def Eval (M : ZFCModel.{0}) (T : M.obj) : Formula → M.obj → Prop
  | .eq i j, p => ∃ x, FieldAt M i p x ∧ FieldAt M j p x
  | .mem i j, p => ∃ x y, FieldAt M i p x ∧ FieldAt M j p y ∧ M.mem x y
  | .bot, _ => False
  | .imp φ ψ, p => Eval M T φ p → Eval M T ψ p
  | .all φ, p => ∀ x, M.mem x T → ∃ q, q = M.ordered x p ∧ Eval M T φ q

theorem dEval (M : ZFCModel.{0}) (φ : Formula) (T p : Nat) :
    M.D (fun s => Eval M (s T) φ (s p)) := by
  induction φ generalizing T p with
  | eq i j =>
    simp only [Eval]
    apply D.some
    exact (dFieldAt M i (p+1) 0).both (dFieldAt M j (p+1) 0)
  | mem i j =>
    simp only [Eval]
    apply D.some
    apply D.some
    exact (dFieldAt M i (p+2) 1).both ((dFieldAt M j (p+2) 0).both (D.atom M 1 0))
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp _ _ a b => exact (a T p).imp (b T p)
  | all φ h =>
    simp only [Eval]
    apply D.every
    apply D.imp (D.atom M 0 (T+1))
    apply D.some
    exact (D.orderedEq M 0 1 (p+2)).both (h (T+2) 0)

def Fits (M : ZFCModel.{0}) (p : M.obj) (a : Nat → M.obj) (n : Nat) :=
  ∀ i, i < n → FieldAt M i p (a i)

theorem fits_push {n : Nat} {a : Nat → M.obj} (v : Fits M p a n) (x : M.obj) :
    Fits M (M.ordered x p) (push x a) n := by
  rintro (_|i) hi
  · exact ⟨p,rfl⟩
  exact ⟨x,p,rfl,v i (Nat.lt_of_succ_lt hi)⟩

theorem eval_iff (T : M.obj) (φ : Formula) {a : Nat → M.obj} (v : Fits M p a (width φ)) :
    Eval M T φ p ↔ Sat M T M.mem a φ := by
  induction φ generalizing p a with
  | eq i j =>
    have l := v i (Nat.lt_succ_of_le (le_max_left i j))
    have r := v j (Nat.lt_succ_of_le (le_max_right i j))
    rw [Eval,Sat]
    exact ⟨fun ⟨_,u,t⟩ => (field_unique l u).trans (field_unique t r),fun e => ⟨_,e ▸ l,r⟩⟩
  | mem i j =>
    have l := v i (Nat.lt_succ_of_le (le_max_left i j))
    have r := v j (Nat.lt_succ_of_le (le_max_right i j))
    rw [Eval,Sat]
    exact ⟨fun ⟨_,_,u,t,e⟩ => by rwa [field_unique l u,field_unique r t],fun e => ⟨_,_,l,r,e⟩⟩
  | bot => exact Iff.rfl
  | imp φ ψ u t =>
    rw [Eval,Sat]
    exact imp_congr (u (fun i hi => v i (lt_of_lt_of_le hi (le_max_left _ _))))
      (t (fun i hi => v i (lt_of_lt_of_le hi (le_max_right _ _))))
  | all φ h =>
    rw [Eval,Sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [←h (fits_push v x)]
    exact ⟨fun ⟨_,e,q⟩ => e ▸ q,fun q => ⟨_,rfl,q⟩⟩

def Paired (M : ZFCModel.{0}) (T : M.obj) :=
  ∀ x y, M.mem x T → M.mem y T → M.mem (M.ordered x y) T

theorem tuple (s : Paired M X) (n : Nat) (a : Nat → M.obj) (m : ∀ i, M.mem (a i) X) :
    ∃ p, M.mem p X ∧ Fits M p a n := by
  induction n generalizing a with
  | zero => exact ⟨_,m 0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨p,h,k⟩ := ih (fun i => a (i+1)) (fun i => m (i+1))
    refine ⟨_,s _ _ (m 0) h,?_⟩
    rintro (_|j) hj
    · exact ⟨p,rfl⟩
    exact ⟨a 0,p,rfl,k j (Nat.lt_of_succ_lt_succ hj)⟩

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
