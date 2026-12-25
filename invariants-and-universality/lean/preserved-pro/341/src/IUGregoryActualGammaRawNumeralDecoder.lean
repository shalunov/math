import IUGregoryActualCanonicalSharedTypedRawShape
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.List

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

/-- The countable local test at one real natural syntax digit.
Unknown nonzero headers are rejected, and an absent address has
no raw constraint. Every non-atom uses the actual physical pair
with the original tag; conjunctions test the whole membership
relation, including a no-extra-child direction. -/
def RawGammaNumeralAddressLocalCheck {E : ℕ→ℕ→Bool}
    (nums : ℕ→ℕ) (chart : List ℕ→ℕ) (w : List ℕ) : ℕ→Prop
  | 0=>True
  | k+1=>
    match Encodable.decode (α:=List ℕ) k with
    | some [n,0,i,j]=>
      ∃ hi : i<n,∃ hj : j<n,
        TypedRawAtomTape (E:=E) nums (chart w) (nums 0) (nums 0) ![⟨i,hi⟩,⟨j,hj⟩]
    | some (n::1::arity::label::args)=>
      ∃ e : Fin arity→Fin n,
        List.ofFn (fun i=>(e i).val)=args ∧
          TypedRawAtomTape (E:=E) nums (chart w) (nums 0) (nums (label+1)) e
    | some [_,2]=>ModelsSetPair (rawMem E) (chart w) (nums 1) (chart (w++[0]))
    | some [_,3]=>∃ c,ModelsSetPair (rawMem E) (chart w) (nums 3) c ∧
        ∀ r,rawMem E r c↔∃ i,chart (w++[i])=r
    | some [_,4]=>ModelsSetPair (rawMem E) (chart w) (nums 2) (chart (w++[0]))
    | _=>False

end InvariantsUniversality.GregoryFragment
