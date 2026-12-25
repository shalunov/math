import IUGregoryActualNamedClosedBankCode
import IUGregoryActualEnumerationFiniteBooleanConnectives

namespace InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem bankAnd_booleanValue_exact (V : ℕ→ℕ→B) (a b : EnumerationTest) :
    enumerationBooleanValue V (bankAnd a b)=enumerationBooleanValue V a⊓enumerationBooleanValue V b :=
  enumerationAnd_value V a b

end InvariantsUniversality.GregoryCollapse.NamedClosedWitness
