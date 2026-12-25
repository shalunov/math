import IUGregoryActualRawFiniteSyntaxObjects
import IUGregoryActualCanonicalOmegaStandard
import Mathlib.Data.Finset.Insert

open Set Function
universe ctxU

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- The frontier is external and finite. Its exact set of actual raw
rows, including the empty frontier, is internally formed using only
finite insertion. Duplicated representations do not add raw members. -/
def RawFiniteFrontier {A : Type ctxU} {E : ℕ→ℕ→Bool}
    (encode : A→ℕ) (s : Finset A) (ctx : ℕ) : Prop :=
  ∀ row,rawMem E row ctx↔∃ a∈s,row=encode a

theorem exists_actual_finiteFrontier
    {A : Type ctxU} [DecidableEq A] {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ins : HasInternalInsert (rawMem E))
    (encode : A→ℕ) (s : Finset A) :
    ∃ ctx,RawFiniteFrontier (E:=E) encode s ctx := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨nums 0,?_⟩
    intro row
    have empty : ¬rawMem E row (nums 0) :=
      fun h=>Bool.false_ne_true ((H.1 row).symm.trans h)
    constructor
    · exact fun h=>(empty h).elim
    · rintro ⟨a,ha,_⟩
      exact (Finset.notMem_empty a ha).elim
  | @insert a s _ ih =>
    obtain ⟨ctx,read⟩ := ih
    obtain ⟨next,actual⟩ := ins (encode a) ctx
    refine ⟨next,fun row=>(actual row).trans ?_⟩
    constructor
    · rintro (rfl|old)
      · exact ⟨a,Finset.mem_insert_self a s,rfl⟩
      · obtain ⟨b,hb,e⟩ := (read row).mp old
        exact ⟨b,Finset.mem_insert_of_mem hb,e⟩
    · rintro ⟨b,hb,e⟩
      rcases Finset.mem_insert.mp hb with rfl|old
      · exact Or.inl e
      · exact Or.inr ((read row).mpr ⟨b,old,e⟩)

theorem actual_finiteFrontier_unique
    {A : Type ctxU} {E : ℕ→ℕ→Bool}
    (ext : ∀ a b,(∀ row,rawMem E row a↔rawMem E row b)→a=b)
    {encode : A→ℕ} {s : Finset A} {ctx d : ℕ}
    (h : RawFiniteFrontier (E:=E) encode s ctx) (h' : RawFiniteFrontier (E:=E) encode s d) :
    ctx=d :=
  ext _ _ fun row=>(h row).trans (h' row).symm

theorem actual_finiteFrontier_insert
    {A : Type ctxU} [DecidableEq A] {E : ℕ→ℕ→Bool}
    {encode : A→ℕ} {s : Finset A} {ctx next : ℕ}
    (h : RawFiniteFrontier (E:=E) encode s ctx) (a : A)
    (formed : ∀ row,rawMem E row next↔row=encode a ∨ rawMem E row ctx) :
    RawFiniteFrontier (E:=E) encode (insert a s) next := by
  intro row
  rw [formed row,h row]
  constructor
  · rintro (rfl|⟨b,hb,rfl⟩)
    · exact ⟨a,Finset.mem_insert_self a s,rfl⟩
    · exact ⟨b,Finset.mem_insert_of_mem hb,rfl⟩
  · rintro ⟨b,hb,eq⟩
    rcases Finset.mem_insert.mp hb with rfl|old
    · exact Or.inl eq
    · exact Or.inr ⟨b,old,eq⟩

theorem actual_finiteFrontier_subset
    {A : Type ctxU} {E : ℕ→ℕ→Bool}
    {encode : A→ℕ} {s t : Finset A} {ctx d : ℕ} (sub : s ⊆ t)
    (hs : RawFiniteFrontier (E:=E) encode s ctx) (ht : RawFiniteFrontier (E:=E) encode t d) :
    ∀ row,rawMem E row ctx→ rawMem E row d := by
  intro row hr
  obtain ⟨a,ha,e⟩ := (hs row).mp hr
  exact (ht row).mpr ⟨a,sub ha,e⟩

/-- Any interpretation of the physically encoded assertions reads
the external finite frontier exactly, at the same interpretation
of its names. This is the carrier-preserving direction needed later. -/
theorem actual_finiteFrontier_all_iff
    {A : Type ctxU} {E : ℕ→ℕ→Bool}
    {encode : A→ℕ} {s : Finset A} {ctx : ℕ}
    (h : RawFiniteFrontier (E:=E) encode s ctx) (reads : ℕ→Prop) :
    (∀ row,rawMem E row ctx→ reads row) ↔ ∀ a∈s,reads (encode a) := by
  constructor
  · intro all a ha
    exact all _ ((h _).mpr ⟨a,ha,rfl⟩)
  · intro all row hr
    obtain ⟨a,ha,rfl⟩ := (h row).mp hr
    exact all a ha

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.exists_actual_finiteFrontier
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_finiteFrontier_all_iff
