import IU13BCandidateArithmetic

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

/-! t indexes membership, s associates the ambient natural numbers
to their copies, and g has rows u,v for the two Cantor arguments.
The real parameter w need not be one of those arguments. -/
def Ext (M : ZFCModel.{0}) (o h t r : M.obj) :=
  ∀ i, M.mem i o → ∀ j, M.mem j o →
    (∀ k, M.mem k o → (Bit M h t r k i ↔ Bit M h t r k j)) → i = j

def Naturals (M : ZFCModel.{0}) (o h t s r : M.obj) :=
  (∀ n, M.mem n o → ∃ i, M.mem i o ∧ Bit M h s r n i) ∧
  ∀ n, M.mem n o → ∀ i, M.mem i o → Bit M h s r n i →
    ∀ j, M.mem j o → (Bit M h t r j i ↔ ∃ k, M.mem k o ∧ M.mem k n ∧ Bit M h s r k j)

def Represents (M : ZFCModel.{0}) (o h t s r i : M.obj) (b : M.obj → Prop) :=
  ∀ j, M.mem j o → (Bit M h t r j i ↔ ∃ n, M.mem n o ∧ Bit M h s r n j ∧ b n)

def Diagram (M : ZFCModel.{0}) (φ : Formula) (o h t s g u v r w : M.obj) :=
  Ext M o h t r ∧ Naturals M o h t s r ∧
  ∃ i, M.mem i o ∧ ∃ j, M.mem j o ∧ ∃ k, M.mem k o ∧
    Represents M o h t s r i (Bit M h g r u) ∧ Represents M o h t s r j (Bit M h g r v) ∧
    Represents M o h t s r k (fun n => M.mem n w) ∧
    Sat M o (Bit M h t r) (push i (push j (M.env k))) φ

namespace Arith
variable (N : ZFCModel.{0})

theorem sat (t i j k : Nat) (φ : Formula) :
    Arith N (fun o h r _ a => Sat N o (Bit N h (a t) r)
      (push (a i) (push (a j) (N.env (a k)))) φ) := by
  constructor
  · intro o h r _ a
    apply (dSat N φ o h (a t) r (push (a i) (push (a j) (fun _ => a k)))).congr
    intro u
    have eq : u ∘ push (a i) (push (a j) (fun _ => a k)) =
        push (u (a i)) (push (u (a j)) (N.env (u (a k)))) := by
      funext n
      rcases n with _|_|n <;> rfl
    rw [eq]
    exact Iff.rfl
  intro _ _ _ top c p _ a ha
  refine truth_borel top c p (ha t) φ _ ?_
  rintro (_|_|n)
  · exact ha i
  · exact ha j
  exact ha k

theorem ext (t : Nat) : Arith N (fun o h r _ a => Ext N o h (a t) r) :=
  (((((bit N (t+3) 0 2).iff (bit N (t+3) 0 1)).all).imp (equal N 1 0)).all).all

theorem numbers (t s : Nat) : Arith N (fun o h r _ a => Naturals N o h (a t) (a s) r) :=
  ((bit N (s+2) 1 0).some.all).conj
    (((bit N (s+2) 1 0).imp (((bit N (t+3) 0 1).iff
      (((mem N 0 3).conj (bit N (s+4) 0 1)).some)).all)).all.all)

theorem row (t s g u i : Nat) : Arith N (fun o h r _ a =>
    Represents N o h (a t) (a s) r (a i) (Bit N h (a g) r (a u))) :=
  ((bit N (t+1) 0 (i+1)).iff
    (((bit N (s+2) 0 1).conj (bit N (g+2) (u+2) 0)).some)).all

theorem parameter (t s i : Nat) : Arith N (fun o h r w a =>
    Represents N o h (a t) (a s) r (a i) (fun n => N.mem n w)) :=
  ((bit N (t+1) 0 (i+1)).iff (((bit N (s+2) 0 1).conj (param N 0)).some)).all

theorem diagram (φ : Formula) : Arith N (fun o h r w a =>
    Diagram N φ o h (a 0) (a 1) (a 2) (a 3) (a 4) r w) :=
  (ext N 0).conj ((numbers N 0 1).conj
    (((row N 3 4 5 6 2).conj ((row N 3 4 5 7 1).conj
      ((parameter N 3 4 0).conj (sat N 3 2 1 0 φ)))).some.some.some))

end Arith

theorem diagram_event (top : ∀ P, M.mem P T ↔ CantorOpen M P)
    (c : Generated M (M.power M.omega) T C) (p : Pairing M h)
    (ht : M.mem t M.omega) (hs : M.mem s M.omega) (hg : M.mem g M.omega)
    (hu : M.mem u M.omega) (hv : M.mem v M.omega) (φ : Formula) (w : M.obj) :
    Event M C (fun r => Diagram M φ M.omega h t s g u v r w) := by
  refine (Arith.diagram M φ).event top c p w (push t (push s (push g (push u (M.env v))))) ?_
  rintro (_|_|_|_|n)
  · exact ht
  · exact hs
  · exact hg
  · exact hu
  exact hv

end IU13B.ModelBT.Wadge.Projective.Candidate
