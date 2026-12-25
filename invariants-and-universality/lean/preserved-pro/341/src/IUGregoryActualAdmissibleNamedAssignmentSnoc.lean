import IUGregoryActualAdmissibleNamedAssignmentGraph
import IUGregoryActualRawNumeralSuccessor

open Set Function
universe snocD

namespace InvariantsUniversality.GregoryFragment

/-- Keep the entire original assignment graph, and add exactly a row
at the original width. The graph is still a finite actual object. -/
structure RawNamedGraphSnoc {D : Type snocD} (R : D→D→Prop)
    (width name old new : D) : Prop where
  keeps : ∀ row,R row old→R row new
  last : ∃ row,R row new ∧ ModelsSetPair R row width name
  noJunk : ∀ row,R row new→R row old ∨ ModelsSetPair R row width name

namespace DeltaFormula

def rawNamedGraphSnocF {n : ℕ} (width name old new : Fin n) : DeltaFormula n :=
  (bAll old fun up row=>.mem row (up new)).and
    ((bExists new fun up row=>actualPair row (up width) (up name)).and
      (bAll new fun up row=>(DeltaFormula.mem row (up old)).bOr
        (actualPair row (up width) (up name))))

theorem realize_rawNamedGraphSnocF {D : Type snocD} (R : D→D→Prop)
    {n : ℕ} (width name old new : Fin n) (v : Fin n→D) :
    (rawNamedGraphSnocF width name old new).realize R v ↔
      RawNamedGraphSnoc R (v width) (v name) (v old) (v new) := by
  simp only [rawNamedGraphSnocF,DeltaFormula.realize,realize_bAll,realize_bOr,
    realize_bExists,realize_actualPair,Fin.snoc_last,Fin.snoc_castSucc]
  exact ⟨fun h=>⟨h.1,h.2.1,h.2.2⟩,fun h=>⟨h.keeps,h.last,h.noJunk⟩⟩

/-- Actual binder assignment step, checking the true successor width,
a new name from the actual omega, and the entire old prefix graph. -/
def rawNamedBinderGraphF {n : ℕ} (omega width width' name old new : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem name omega).and
    ((actualNumeralSuccessorF width width').and (rawNamedGraphSnocF width name old new))

theorem realize_rawNamedBinderGraphF {D : Type snocD} (R : D→D→Prop)
    {n : ℕ} (omega width width' name old new : Fin n) (v : Fin n→D) :
    (rawNamedBinderGraphF omega width width' name old new).realize R v ↔
      R (v name) (v omega) ∧
      (∀ x,R x (v width')↔R x (v width) ∨ x=v width) ∧
      RawNamedGraphSnoc R (v width) (v name) (v old) (v new) := by
  simp only [rawNamedBinderGraphF,DeltaFormula.realize,
    realize_actualNumeralSuccessorF,realize_rawNamedGraphSnocF]

end DeltaFormula
namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}

theorem namedAssignmentGraph_snoc_exact {n a old new : ℕ} {t : Fin n→ℕ}
    (hOld : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) old)
    (hStep : RawNamedGraphSnoc (rawMem E) (nums n) (nums a) old new) :
    ModelsIndexGraph (rawMem E) (fun i : Fin (n+1)=>nums i.val)
      (fun i=>nums ((Fin.snoc t a : Fin (n+1) → ℕ) i)) new := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.val_last,Fin.snoc_last] using hStep.last
    · obtain ⟨row,hRow,hPair⟩ := hOld.1 j
      exact ⟨row,hStep.keeps row hRow,by
        simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hPair⟩
  · intro row hr
    rcases hStep.noJunk row hr with oldRow|newRow
    · obtain ⟨i,hi⟩ := hOld.2 row oldRow
      exact ⟨i.castSucc,by simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hi⟩
    · exact ⟨Fin.last n,by simpa only [Fin.val_last,Fin.snoc_last] using newRow⟩

theorem actual_namedAssignmentGraph_snoc_exists (H : OmegaStandard E nums omega)
    (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y)
    (ins : HasInternalInsert (rawMem E)) {n old : ℕ} (a : ℕ) {t : Fin n→ℕ}
    (hOld : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) old) :
    ∃ new,(DeltaFormula.rawNamedBinderGraphF (n:=6) 0 1 2 3 4 5).realize (rawMem E)
      ![omega,nums n,nums (n+1),nums a,old,new] ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin (n+1)=>nums i.val)
        (fun i=>nums ((Fin.snoc t a : Fin (n+1) → ℕ) i)) new := by
  let R := rawMem E
  obtain ⟨row,hRow⟩ := pair (nums n) (nums a)
  obtain ⟨new,read⟩ := ins row old
  have step : RawNamedGraphSnoc R (nums n) (nums a) old new :=
    ⟨fun y hy=>(read y).mpr (Or.inr hy),
      ⟨row,(read row).mpr (Or.inl rfl),hRow⟩,
      fun y hy=>((read y).mp hy).elim (fun eq=>Or.inr (eq.symm ▸ hRow)) Or.inl⟩
  refine ⟨new,(DeltaFormula.realize_rawNamedBinderGraphF R 0 1 2 3 4 5
    (![omega,nums n,nums (n+1),nums a,old,new] : Fin 6→ℕ)).mpr ?_,
    namedAssignmentGraph_snoc_exact hOld step⟩
  exact ⟨(H.2.2 _).mpr ⟨a,rfl⟩,H.2.1 n,step⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.namedAssignmentGraph_snoc_exact
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_namedAssignmentGraph_snoc_exists
