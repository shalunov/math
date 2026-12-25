import IUGregoryActualPhysicalHCOriginalNodeReads
import IUGregoryActualRawPairRowExtensionality
import IUGregoryActualGammaBoundedRowCommand

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

/-- The fixed command arm is a real HC set. Missing keys contribute
no member, including when an entire arm is empty. -/
noncomputable def HCUniverse.gammaActualPartialNumeralGraph (f : ℕ→Option ℕ) : HCUniverse.{0} :=
  HCUniverse.listed (fun q : {q : ℕ×ℕ // f q.1=some q.2}=>
    HCUniverse.orderedPair (HCUniverse.numeral q.val.1) (HCUniverse.numeral q.val.2))

/-- On the same transitive physical reader, each fixed command
graph has exactly the requested partial numeral membership.
The reverse uses extensionality of actual Kuratowski rows, so
a missing command never inherits a bogus output value. -/
theorem PhysicalHCReading.gammaActualPartialNumeralGraph_reads
    {A : Type*} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
    (ns : ℕ→A) (hN : ∀ n,M.val (ns n)=HCUniverse.numeral n)
    (ext : ∀ x y,(∀ z,rawMem E z x↔rawMem E z y)→x=y)
    (f : ℕ→Option ℕ) {g : A} (val : M.val g=HCUniverse.gammaActualPartialNumeralGraph f) :
    ModelsGammaNumeralPartialGraph (rawMem E) (M.nums ns) (M.raw g) f := by
  let K := {q : ℕ×ℕ // f q.1=some q.2}
  let row (q : K) := HCUniverse.orderedPair
    (HCUniverse.numeral q.val.1) (HCUniverse.numeral q.val.2)
  have roster := M.physical_listed_of_eq row val
  have pair (p : A) (q : K) (hp : M.val p=row q) :
      ModelsSetPair (rawMem E) (M.raw p) (M.nums ns q.val.1) (M.nums ns q.val.2) := by
    apply M.orderedPair_of_eq (x:=ns q.val.1) (y:=ns q.val.2)
    rw [hN q.val.1,hN q.val.2]
    exact hp
  intro x
  constructor
  · intro hx
    obtain ⟨q,p,hp,hr⟩ := roster.2 x hx
    exact ⟨q.val.1,q.val.2,q.property,hp ▸ pair p q hr⟩
  · rintro ⟨i,d,read,hx⟩
    let q : K := ⟨(i,d),read⟩
    obtain ⟨p,hp,hit⟩ := roster.1 q
    have eq : x=M.raw p := hx.gammaPrefix_same_row ext (pair p q hp)
    exact eq.symm ▸ hit

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.PhysicalHCReading.gammaActualPartialNumeralGraph_reads
