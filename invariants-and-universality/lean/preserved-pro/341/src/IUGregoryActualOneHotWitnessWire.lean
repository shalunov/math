import IUGregoryActualGuardedTreeFirstNat
import IUGregoryActualRawGuardBits
import Mathlib.Data.Nat.Pairing

namespace InvariantsUniversality.OpenJoining1042.OneHot
open Set Function
open scoped Classical
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard

noncomputable def oneHotOut (d : Bits) : Baire :=
  fun n => firstNat (fun k => d (Nat.pair n k) = true)

def HasMark (n : ℕ) (d : Bits) : Prop := ∃ k : ℕ, d (Nat.pair n k) = true
def NoConflict (n k l : ℕ) (d : Bits) : Prop :=
  d (Nat.pair n k) = true → d (Nat.pair n l) = true → k = l

theorem oneHotOut_mark {d : Bits} {n k : ℕ} (h : HasMark n d)
    (hC : ∀ i j, NoConflict n i j d) (hk : d (Nat.pair n k) = true) :
    oneHotOut d n = k :=
  hC _ _ (firstNat_spec h) hk

end InvariantsUniversality.OpenJoining1042.OneHot
