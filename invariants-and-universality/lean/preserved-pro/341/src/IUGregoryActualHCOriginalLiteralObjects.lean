import IUGregoryActualNamedHCFoundation

namespace InvariantsUniversality.GregoryFragment.HCUniverse
open Set Function
open scoped Classical
def numeral (n : ℕ) : HCUniverse.{0} :=
  ⟨natCode n,natCode_hereditary n⟩

noncomputable def listed {I : Type} [Countable I]
    (f : I→HCUniverse.{0}) : HCUniverse.{0} :=
  ⟨ZFSet.range (fun i=>(f i).val),
    ZFHereditaryCountable.range (fun i=>(f i).val) (fun i=>(f i).property)⟩

theorem mem_listed {I : Type} [Countable I] (f : I→HCUniverse.{0}) (y : HCUniverse.{0}) :
    hcMem y (listed f) ↔ ∃ i,f i=y := by
  exact ZFSet.mem_range.trans ⟨fun ⟨i,e⟩=>⟨i,Subtype.ext e⟩,
    fun ⟨i,e⟩=>⟨i,congrArg Subtype.val e⟩⟩

/-- Existing raw atom layout (tag,(symbol,(arity,argument graph))). -/
noncomputable def atomFrame {n k : ℕ} (symbol : ℕ) (e : Fin k→Fin n) :
    HCUniverse.{0} :=
  let graph := listed (fun i:Fin k => orderedPair (numeral i) (numeral (e i)))
  orderedPair (numeral 0) (orderedPair (numeral symbol) (orderedPair (numeral k) graph))

end InvariantsUniversality.GregoryFragment.HCUniverse
