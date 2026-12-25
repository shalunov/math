import IUGregoryActualAdmissibleNamedMovesFormation
import IUGregoryActualAdmissibleFiniteFrontierPhysical
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union

open Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

noncomputable def signedRawSiteNames (s : SignedRawSite) : Finset ℕ :=
  Finset.univ.image s.2.2.2

/-- The input parameters are one true finite set of name numerals.
This set may contain repetitions in its source tuples. -/
theorem actual_two_tuple_name_support
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n m : ℕ}
    (H : OmegaStandard E nums omega) (ins : HasInternalInsert (rawMem E))
    (base : Fin n→ℕ) (target : Fin m→ℕ) :
    ∃ fixed seedNames,
      RawFiniteFrontier (E:=E) nums seedNames fixed ∧
      (∀ i,base i∈seedNames) ∧ (∀ i,target i∈seedNames) := by
  classical
  let seedNames : Finset ℕ := (Finset.univ.image base) ∪ (Finset.univ.image target)
  obtain ⟨fixed,hFixed⟩ := exists_actual_finiteFrontier H ins nums seedNames
  refine ⟨fixed,seedNames,hFixed,fun i=>?_,fun i=>?_⟩
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))

/-- A fresh actual numeral always exists for a finite proof frontier.
It avoids all names in every complete physical argument graph, and
both fixed seed tuples via the separately retained finite name set.
This is the eigenname formation fact, not a change to the model. -/
theorem actual_finite_frontier_has_eigenname
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
    {s : Finset SignedRawSite} {seedNames : Finset ℕ} {fixed ctx : ℕ}
    (hSeed : RawFiniteFrontier (E:=E) nums seedNames fixed)
    (hCtx : RawFiniteFrontier (E:=E) C.row s ctx) :
    ∃ a : ℕ,¬rawMem E (nums a) fixed ∧ RawContextFresh (rawMem E) ctx (nums a) := by
  classical
  let support := (s.biUnion signedRawSiteNames) ∪ seedNames
  let a := support.sup id + 1
  have lower (b : ℕ) (hb : b∈support) : b < a :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=id) hb)
  refine ⟨a,?_,?_⟩
  · intro inside
    obtain ⟨b,hb,eq⟩ := (hSeed (nums a)).mp inside
    have ea := H.nat_injective eq
    have hlt := lower b (Finset.mem_union.mpr (Or.inr hb))
    exact (Nat.ne_of_lt hlt) ea.symm
  · intro row inside
    obtain ⟨b,hb,rfl⟩ := (hCtx row).mp inside
    refine ⟨if b.1 then yes else no,C.packet b.2,C.row_exact b,?_⟩
    rcases b with ⟨sign,n,p,t⟩
    apply C.actual_site_packet_is_fresh H t a
    intro i
    have hn : t i∈signedRawSiteNames (sign,⟨n,p,t⟩) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
    have hin : t i∈support :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨(sign,⟨n,p,t⟩),hb,hn⟩))
    exact Nat.ne_of_lt (lower _ hin)

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_finite_frontier_has_eigenname
