import IU13BDownReflect

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

open IU16410.CohenRealization IU13B1.Large

/-! Tarski–Vaught witnesses for the full membership universe. This
part takes no transitive domain and makes no external well-foundedness
assumption about the ambient model. -/
def Holds (M : ZFCModel.{0}) : Formula → M.obj → Prop
  | .eq i j, p => ∃ x, FieldAt M i p x ∧ FieldAt M j p x
  | .mem i j, p => ∃ x y, FieldAt M i p x ∧ FieldAt M j p y ∧ M.mem x y
  | .bot, _ => False
  | .imp φ ψ, p => Holds M φ p → Holds M ψ p
  | .all φ, p => ∀ x, ∃ q, q = M.ordered x p ∧ Holds M φ q

theorem dHolds (M : ZFCModel.{0}) (φ : Formula) (p : Nat) :
    M.D (fun s => Holds M φ (s p)) := by
  induction φ generalizing p with
  | eq i j => exact dEval M (.eq i j) 0 p
  | mem i j => exact dEval M (.mem i j) 0 p
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp _ _ a b => exact (a p).imp (b p)
  | all φ h =>
    simp only [Holds]
    apply D.every
    apply D.some
    exact (D.orderedEq M 0 1 (p+2)).both (h 0)

theorem holds_iff (φ : Formula) {a : Nat → M.obj} (v : Fits M p a (width φ)) :
    Holds M φ p ↔ φ.holds M.mem a := by
  induction φ generalizing p a with
  | eq i j => exact eval_iff M.empty (.eq i j) v
  | mem i j => exact eval_iff M.empty (.mem i j) v
  | bot => exact Iff.rfl
  | imp φ ψ u t =>
    rw [Holds,Formula.holds]
    exact imp_congr (u (fun i hi => v i (lt_of_lt_of_le hi (le_max_left _ _))))
      (t (fun i hi => v i (lt_of_lt_of_le hi (le_max_right _ _))))
  | all φ h =>
    rw [Holds,Formula.holds]
    refine forall_congr' fun x => ?_
    rw [←h (fits_push v x)]
    exact ⟨fun ⟨_,e,q⟩ => e ▸ q,fun q => ⟨_,rfl,q⟩⟩

def Miss (M : ZFCModel.{0}) (φ : Formula) (p y : M.obj) :=
  ∃ q, q = M.ordered y p ∧ ¬Holds M φ q

def Bounds (M : ZFCModel.{0}) : Formula → M.obj → M.obj → Prop
  | .imp φ ψ,A,B => Bounds M φ A B ∧ Bounds M ψ A B
  | .all φ,A,B => Bounds M φ A B ∧ ∀ p, M.mem p A → (∃ y, Miss M φ p y) →
      ∃ y, M.mem y B ∧ Miss M φ p y
  | _,_,_ => True

theorem dMiss (M : ZFCModel.{0}) (φ : Formula) (p y : Nat) :
    M.D (fun s => Miss M φ (s p) (s y)) := by
  unfold Miss
  apply D.some
  exact (D.orderedEq M 0 (y+1) (p+1)).both (dHolds M φ 0).neg

theorem dBounds (M : ZFCModel.{0}) (φ : Formula) (A B : Nat) :
    M.D (fun s => Bounds M φ (s A) (s B)) := by
  have t : M.D (fun _ => True) := (D.equal M 0 0).congr (fun _ => iff_of_true rfl trivial)
  induction φ with
  | eq _ _ => exact t
  | mem _ _ => exact t
  | bot => exact t
  | imp _ _ a b => exact a.both b
  | all φ h =>
    rw [show (fun s : Nat → M.obj => Bounds M (.all φ) (s A) (s B)) =
      (fun s => Bounds M φ (s A) (s B) ∧ ∀ p, M.mem p (s A) → (∃ y, Miss M φ p y) →
        ∃ y, M.mem y (s B) ∧ Miss M φ p y) from rfl]
    apply D.both h
    repeat first | apply dMiss | apply D.atom | apply D.both | apply D.some | apply D.every | apply D.imp

theorem enlarge (φ : Formula) (s : M.sub A B) (t : M.sub C D)
    (u : Bounds M φ B C) : Bounds M φ A D := by
  induction φ with
  | eq _ _ => trivial
  | mem _ _ => trivial
  | bot => trivial
  | imp _ _ a b => exact ⟨a u.1,b u.2⟩
  | all _ h =>
    refine ⟨h u.1,?_⟩
    intro p hp v
    obtain ⟨y,hy,m⟩ := u.2 p (s _ hp) v
    exact ⟨y,t _ hy,m⟩

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
