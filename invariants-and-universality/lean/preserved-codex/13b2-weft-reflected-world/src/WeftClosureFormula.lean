import WeftCodeFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open IU13B1.Large
variable {δ α κ η ρ : V.obj}
open SyntaxAll

def ClosedTable (M : ZFCModel.{0}) (n X Y U B H : M.obj) :=
  (∀ i j, M.mem i n → M.mem j n → ∀ D E,
    ((internalAtom M U D i j True ∧ internalAtom M B E i j True) ∨
     (internalAtom M U D i j False ∧ internalAtom M B E i j False)) → M.atPair H D E) ∧
  (∀ D E, M.atPair H D E → ∀ P Q, minus M U D P → minus M B E Q → M.atPair H P Q) ∧
  (∀ D E P Q, M.atPair H D E → M.atPair H P Q →
    ∀ L R, IU13B1.Large.meet M D P L → IU13B1.Large.meet M E Q R → M.atPair H L R) ∧
   ∀ i, M.mem i n → ∀ D E, M.atPair H D E → ∀ P Q,
    IU13B1.Large.project M n X D i P → IU13B1.Large.project M n Y E i Q → M.atPair H P Q

theorem table_closed (c : IU13B1.Large.codes V n X U) (d : IU13B1.Large.codes V n Y B) :
    ClosedTable V n X Y U B H ↔ IU13B1.Large.Closed V n X Y U B H := by
  constructor
  · rintro ⟨x,y,z,w⟩
    refine ⟨?_,y,z,w⟩
    intro i j a b s t h
    apply x i j a b
    rwa [atom_code c a b,atom_code d a b,atom_code c a b,atom_code d a b]
  intro v
  refine ⟨?_,v.neg,v.conj,v.some⟩
  intro i j a b s t h
  rw [atom_code c a b,atom_code d a b,atom_code c a b,atom_code d a b] at h
  exact v.atoms _ _ a b _ _ h

theorem table_form (n X Y U B H : Nat) :
    Uniform (fun M s => ClosedTable M (s n) (s X) (s Y) (s U) (s B) (s H)) := by
  unfold ClosedTable minus IU13B1.Large.meet
  repeat first | apply internal_atom_form | apply project_form | apply SyntaxAll.entryF |
    apply memF | apply SyntaxAll.cond | apply con | apply dis | apply notF | apply toF | apply allF

def internalElementary (M : ZFCModel.{0}) (o X Y j : M.obj) :=
  Embeds M j X Y ∧ ∀ n, M.mem n o → ∀ U B,
    IU13B1.Large.codes M n X U → IU13B1.Large.codes M n Y B → ∀ D R,
    (∀ H, ClosedTable M n X Y U B H → M.atPair H D R) →
    ∀ s t, M.mem s U → M.mem t B →
      (∀ i, M.mem i n → ∃ x y, M.atPair s i x ∧ M.atPair j x y ∧ M.atPair t i y) →
        (M.mem s D ↔ M.mem t R)

theorem elementary_form (o X Y j : Nat) :
    Uniform (fun M s => internalElementary M (s o) (s X) (s Y) (s j)) := by
  unfold internalElementary
  repeat first | apply embF | apply codes_form | apply table_form | apply SyntaxAll.entryF |
    apply memF | apply SyntaxAll.cond | apply con | apply toF | apply allF | apply exF

end IU13B2.Dyadic.InternalTree.Loom
