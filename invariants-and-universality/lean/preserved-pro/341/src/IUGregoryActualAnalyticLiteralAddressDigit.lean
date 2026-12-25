import IUGregoryCanonicalFragmentLanguageCore
import Mathlib.Logic.Equiv.List
import Mathlib.Data.List.OfFn

namespace InvariantsUniversality.GregoryFragment
namespace Formula

/-- The literal finite observation of the current typed node. Zero is
reserved for absent addresses; the packet retains the width, exact
constructor, relation arity, actual label and assigned slots. -/
def syntaxNodeDigit : {n : ℕ} → Formula n → ℕ
  | n,.equal i j => Encodable.encode [n,0,i.val,j.val]+1
  | n,@Formula.relation _ k j t =>
    Encodable.encode ([n,1,k,j]++List.ofFn (fun i=>(t i).val))+1
  | n,.neg _ => Encodable.encode [n,2]+1
  | n,.conjunction _ => Encodable.encode [n,3]+1
  | n,.existsOne _ => Encodable.encode [n,4]+1

def addressDigit : List ℕ → {n : ℕ} → Formula n → ℕ
  | [],_,p => syntaxNodeDigit p
  | _::_,_,.equal _ _ => 0
  | _::_,_,.relation _ _ => 0
  | i::w,_,.neg p => if i=0 then addressDigit w p else 0
  | i::w,_,.existsOne p => if i=0 then addressDigit w p else 0
  | i::w,_,.conjunction ps => addressDigit w (ps i)

end Formula
end InvariantsUniversality.GregoryFragment
