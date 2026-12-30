import B2MoveImage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

theorem restrictInside {D : Type} (r : D → D → Prop) (I : D → Prop) (d φ : Formula) (k : Nat)
    (s : Nat → D) :
    sharpClassSat r I s (sharpRelativize d k φ) ↔
      sharpClassSat r (fun x => I x ∧ sharpClassSat r I (push x (fun _ => s k)) d) s φ := by
  induction φ generalizing k s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih _ _) (jh _ _)
  | all φ ih =>
    have eq (x : D) : push x s ∘ push 0 (fun _ => k+1) = push x (fun _ => s k) := by
      funext i; cases i <;> rfl
    constructor
    · intro h x p
      have w := (sharp_class_rename r I d (push 0 (fun _ => k+1)) (push x s)).mpr
        (by rw [eq]; exact p.2)
      exact (ih (k+1) (push x s)).mp (h x p.1 w)
    intro h x q t
    have w := (sharp_class_rename r I d _ _).mp t
    rw [eq] at w
    exact (ih (k+1) (push x s)).mpr (h x ⟨q,w⟩)

def insidePredicate {D : Type} (r : D → D → Prop) (I : D → Prop) (a : D) (d : Formula) :=
  fun x => I x ∧ sharpClassSat r I (push x (fun _ => a)) d

theorem captures.restrict {x y a : (extension M g).obj}
    (h : captures M g x y B α β T) {R : V.obj → V.obj → Prop}
    (o : ordMove V B α β R) (c : packetValue M g T a) (d φ : Formula)
    (s t : Nat → (extension M g).obj) (p : ∀ i, movesValue M g T R (s i) (t i)) :
    let E := extension M g
    let I := sharpMarkedGenericImage M g B
    let J := insidePredicate E.mem I a d
    sharpClassSat E.mem J s φ ↔ sharpClassSat E.mem J t φ := by
  intro E I J
  obtain ⟨_,_,_,_,_,_,_,l⟩ := h.data
  have z := l.lift o g (push a s) (push a t) (by
    intro i
    cases i with | zero => exact c.move R | succ i => exact p i)
    (sharpRelativize d 0 (sharpRename Nat.succ φ))
  rw [restrictInside,restrictInside] at z
  change sharpClassSat E.mem J (push a s) (sharpRename Nat.succ φ) ↔
    sharpClassSat E.mem J (push a t) (sharpRename Nat.succ φ) at z
  exact (sharp_class_rename E.mem J φ Nat.succ (push a s)).symm.trans
    (z.trans (sharp_class_rename E.mem J φ Nat.succ (push a t)))

theorem captures.bridge {x y : (extension M g).obj}
    (h : captures M g x y B α β T) {R : V.obj → V.obj → Prop}
    (o : ordMove V B α β R) (d : Formula)
    (read : ∀ z, insidePredicate (extension M g).mem (sharpMarkedGenericImage M g B) y d z ↔
      sharpLiteralConstructible (extension M g) x z)
    (s t : Nat → (extension M g).obj) (p : ∀ i, movesValue M g T R (s i) (t i)) :
    sharpSame (extension M g) x s t := by
  have eq := funext fun z => propext (read z)
  intro φ
  have w := h.restrict o h.right d φ s t p
  dsimp only at w
  rw [eq] at w
  exact w

end IU13B2.Dyadic.InternalTree.Loom
