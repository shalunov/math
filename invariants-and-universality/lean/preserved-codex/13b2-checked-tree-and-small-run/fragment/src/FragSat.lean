import FragTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open IU11121.Hull

def Sat (V : ZFCModel.{0}) (H : V.obj) (s : Nat → V.obj) : Formula → Prop
  | .eq i j => s i = s j
  | .mem i j => V.mem (s i) (s j)
  | .bot => False
  | .imp p q => Sat V H s p → Sat V H s q
  | .all p => ∀ x, V.mem x H → Sat V H (push x s) p

def Trace (V : ZFCModel.{0}) (H t : V.obj) : Formula → Prop
  | .eq i j => ∃ x y, At V t i x ∧ At V t j y ∧ x = y
  | .mem i j => ∃ x y, At V t i x ∧ At V t j y ∧ V.mem x y
  | .bot => False
  | .imp p q => Trace V H t p → Trace V H t q
  | .all p => ∀ x r, V.mem x H → r = V.ordered x t → Trace V H r p

theorem trace_def (V : ZFCModel.{0}) (φ : Formula) (H t : Nat) :
    V.D (fun s => Trace V (s H) (s t) φ) := by
  induction φ generalizing H t with
  | eq i j | mem i j =>
    simp only [Trace]
    apply D.some
    apply D.some
    apply (at_def V i (t+2) 1).both
    apply (at_def V j (t+2) 0).both
    first | exact D.equal V 1 0 | exact D.atom V 1 0
  | bot => exact (D.equal V 0 0).neg.congr (fun _ => by simp [Trace])
  | imp p q ih jh => exact (ih H t).imp (jh H t)
  | all p ih =>
    simp only [Trace]
    apply D.every
    apply D.every
    exact (D.atom V 1 (H+2)).imp ((D.orderedEq V 0 1 (t+2)).imp (ih (H+2) 0))

theorem trace_iff {t : V.obj} {s : Nat → V.obj} (φ : Formula)
    (b : Binds V (width φ) t s) : Trace V H t φ ↔ Sat V H s φ := by
  induction φ generalizing t s with
  | eq i j | mem i j =>
    simp only [width] at b
    simp [Trace,Sat,b i (Nat.lt_succ_of_le (le_max_left i j)),
      b j (Nat.lt_succ_of_le (le_max_right i j))] 
    all_goals exact eq_comm
  | bot => exact Iff.rfl
  | imp p q ih jh =>
    exact imp_congr (ih (s := s) (t := t) fun i a =>
      b i (lt_of_lt_of_le a (le_max_left _ _))) (jh (s := s) (t := t)
      fun i a => b i (lt_of_lt_of_le a (le_max_right _ _)))
  | all p ih =>
    constructor
    · exact fun h x m => (ih (pushed b x)).mp (h x _ m rfl)
    intro h x r m e
    subst r
    exact (ih (pushed b x)).mpr (h x m)

end IU13B2.Dyadic.Fragment
