import IUGregoryActualPhysicalHCReadingCore
import IUGregoryActualHCOriginalLiteralObjects

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

namespace PhysicalHCReading
variable {A : Type*} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
variable (ns : ℕ→A) (hN : ∀ n, M.val (ns n)=HCUniverse.numeral n)

abbrev nums : ℕ→ℕ := M.raw ∘ ns

include hN in
/-- Read an original physical finite argument graph, with every
actual index/entry accounted for, under precisely the same offsets. -/
theorem physical_atom_of_eq {n k : ℕ} (symbol : ℕ) (e : Fin k→Fin n)
    {a : A} (h : M.val a=HCUniverse.atomFrame symbol e) :
    TypedRawAtomTape (E:=E) (M.nums ns) (M.raw a) (M.nums ns 0) (M.nums ns symbol) e := by
  let g := HCUniverse.listed (fun i:Fin k =>
    HCUniverse.orderedPair (HCUniverse.numeral i) (HCUniverse.numeral (e i)))
  let q := HCUniverse.orderedPair (HCUniverse.numeral k) g
  let p := HCUniverse.orderedPair (HCUniverse.numeral symbol) q
  have ha : M.val a=HCUniverse.orderedPair (HCUniverse.numeral 0) p := h
  obtain ⟨tag,aP,eTag,eP,hP⟩ := M.decoded_pair_fields ha
  obtain ⟨sym,aQ,eSym,eQ,hQ⟩ := M.decoded_pair_fields
    (show M.val aP=HCUniverse.orderedPair (HCUniverse.numeral symbol) q from eP)
  obtain ⟨dom,aG,eDom,eG,hG⟩ := M.decoded_pair_fields
    (show M.val aQ=HCUniverse.orderedPair (HCUniverse.numeral k) g from eQ)
  have ht := M.val.injective (eTag.trans (hN 0).symm)
  have hs := M.val.injective (eSym.trans (hN symbol).symm)
  have hd := M.val.injective (eDom.trans (hN k).symm)
  subst tag sym dom
  refine ⟨M.raw aG,⟨M.raw aP,M.raw aQ,hP,hQ,hG⟩,?_,?_⟩
  · intro i
    let pi := HCUniverse.orderedPair (HCUniverse.numeral i) (HCUniverse.numeral (e i))
    have hMem : hcMem pi (M.val aG) := by
      rw [eG,HCUniverse.mem_listed]
      exact ⟨i,rfl⟩
    obtain ⟨j,hj,ev⟩ := (M.physical_exact aG pi).mp hMem
    refine ⟨M.raw j,hj,M.orderedPair_of_eq ?_⟩
    rw [hN,hN]
    exact ev
  · intro j hj
    obtain ⟨u,rfl,hm⟩ := (M.raw_exact aG j).mp hj
    rw [eG,HCUniverse.mem_listed] at hm
    obtain ⟨i,hi⟩ := hm
    refine ⟨i,M.orderedPair_of_eq ?_⟩
    rw [hN,hN]
    exact hi.symm

include hN in
/-- The immediate body of a physical unary constructor is read
literally, by the tag's true standard numeral address. -/
theorem physical_body_of_eq {a : A} (tag : ℕ) (body : HCUniverse.{0})
    (h : M.val a=HCUniverse.orderedPair (HCUniverse.numeral tag) body) :
    ∃ i, M.val i=body ∧ ModelsSetPair (rawMem E) (M.raw a) (M.nums ns tag) (M.raw i) := by
  obtain ⟨aTag,i,hTag,hi,hP⟩ := M.decoded_pair_fields h
  have eq := M.val.injective (hTag.trans (hN tag).symm)
  subst aTag
  exact ⟨i,hi,hP⟩

/-- Each raw member of an actual countable syntax-set is a true
source child and every true source child has a raw representative.
Repetitions in the source sequence are harmless. -/
theorem physical_listed_of_eq {I : Type} [Countable I] {a : A} (codes : I→HCUniverse.{0})
    (h : M.val a=HCUniverse.listed codes) :
    (∀ i, ∃ x, M.val x=codes i ∧ rawMem E (M.raw x) (M.raw a)) ∧
    ∀ j, rawMem E j (M.raw a) → ∃ i x, M.raw x=j ∧ M.val x=codes i := by
  constructor
  · intro i
    have h0 : hcMem (codes i) (M.val a) := by
      rw [h,HCUniverse.mem_listed]
      exact ⟨i,rfl⟩
    obtain ⟨x,hx,hv⟩ := (M.physical_exact a _).mp h0
    exact ⟨x,hv,hx⟩
  · intro j hj
    obtain ⟨x,hx,hm⟩ := (M.raw_exact a j).mp hj
    rw [h,HCUniverse.mem_listed] at hm
    obtain ⟨i,hi⟩ := hm
    exact ⟨i,x,hx,hi.symm⟩

end PhysicalHCReading
end InvariantsUniversality.GregoryFragment
