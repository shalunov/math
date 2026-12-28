import SharpMarkedPruneForward
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpBLift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

def SharpBoundedFormula.rename (f : Nat → Nat) : SharpBoundedFormula → SharpBoundedFormula
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .bot => .bot
  | .imp a b => .imp (a.rename f) (b.rename f)
  | .allMem i a => .allMem (f i) (a.rename (sharpBLift f))

theorem SharpBoundedFormula.rename_sat (a : SharpBoundedFormula) (f : Nat → Nat) (s : Nat → V.obj) :
    (a.rename f).sat V s ↔ a.sat V (s ∘ f) := by
  induction a generalizing f s with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp a b ha hb => exact imp_congr (ha _ _) (hb _ _)
  | allMem i a ha =>
    change (∀ x, V.mem x (s (f i)) → (a.rename (sharpBLift f)).sat V (push x s)) ↔
      (∀ x, V.mem x (s (f i)) → a.sat V (push x (s ∘ f)))
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have h : (push x s ∘ sharpBLift f) = push x (s ∘ f) := by
      funext n; cases n <;> rfl
    rw [← h]
    exact ha _ _

def sharpPruneForwardSlots (p x y P L C J U : Nat) : Nat → Nat
  | 0 => p | 1 => x | 2 => y | 3 => P | 4 => L | 5 => C | 6 => J | _ => U

theorem sharp_prune_slots_read (s : Nat → V.obj) (p x y P L C J U : Nat) :
    s ∘ sharpPruneForwardSlots p x y P L C J U =
      push (s p) (push (s x) (push (s y) (push (s P)
        (push (s L) (push (s C) (push (s J) (V.env (s U)))))))) := by
  funext n
  rcases n with _|_|_|_|_|_|_|n <;> rfl

end IU13B2.Dyadic.InternalTree.Loom
