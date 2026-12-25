import IUGregoryActualRawFiniteBijection
import IUGregoryActualCanonicalOmegaStandard

open Set Function

namespace InvariantsUniversality.GregoryFragment

/-- Not an injection: distinct free slots can carry the same old
name. Only the forward read is functional and total on the actual
finite domain, with all values in the actual omega. -/
def RawNamedAssignmentGraph {D : Type*} (R : D→D→Prop) (width omega graph : D) : Prop :=
  (∀ p,R p graph → ∃ x y,ModelsSetPair R p x y ∧ R x width ∧ R y omega) ∧
    RawUniqueGraphNeighbors R false width omega graph

namespace DeltaFormula

def rawNamedAssignmentGraphF {n : ℕ} (width omega graph : Fin n) : DeltaFormula n :=
  (rawBijectionRowsF width omega graph).and (rawUniqueGraphNeighborsF false width omega graph)

theorem realize_rawNamedAssignmentGraphF {D : Type*} (R : D→D→Prop)
    {n : ℕ} (width omega graph : Fin n) (v : Fin n→D) :
    (rawNamedAssignmentGraphF width omega graph).realize R v ↔
      RawNamedAssignmentGraph R (v width) (v omega) (v graph) := by
  simp only [rawNamedAssignmentGraphF,RawNamedAssignmentGraph,DeltaFormula.realize,
    realize_rawBijectionRowsF,realize_rawUniqueGraphNeighborsF]

end DeltaFormula
namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)

include H in
theorem rawNamedAssignmentGraph_exact {n graph : ℕ} :
    RawNamedAssignmentGraph (rawMem E) (nums n) omega graph ↔
      ∃ t : Fin n→ℕ,ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val)
        (fun i=>nums (t i)) graph := by
  let R := rawMem E
  have incl (i : Fin n) : R (nums i.val) (nums n) := H.member_nat_iff.mpr ⟨i.val,i.isLt,rfl⟩
  have inside (i : ℕ) : R (nums i) omega := (H.2.2 _).mpr ⟨i,rfl⟩
  constructor
  · rintro ⟨fits,total⟩
    have reads (i : Fin n) : ∃ k,RawRunValue R graph (nums i.val) (nums k) ∧
        ∀ y,R y omega → RawRunValue R graph (nums i.val) y → y=nums k := by
      obtain ⟨y,hy,he,hUnique⟩ := total (nums i.val) (incl i)
      obtain ⟨k,rfl⟩ := (H.2.2 y).mp hy
      exact ⟨k,he,hUnique⟩
    choose t ht using reads
    refine ⟨t,fun i=>(ht i).1,?_⟩
    intro p hp
    obtain ⟨x,y,hp',hx,hy⟩ := fits p hp
    obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hx
    let j : Fin n := ⟨i,hi⟩
    have eq := (ht j).2 y hy ⟨p,hp,hp'⟩
    rw [eq] at hp'
    exact ⟨j,hp'⟩
  · rintro ⟨t,read⟩
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨i,hi⟩ := read.2 p hp
      exact ⟨nums i.val,nums (t i),hi,incl i,inside (t i)⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := H.member_nat_iff.mp hx
      let j : Fin n := ⟨i,hi⟩
      refine ⟨nums (t j),inside (t j),read.1 j,?_⟩
      rintro y _ ⟨p,hp,h⟩
      obtain ⟨k,hk⟩ := read.2 p hp
      obtain ⟨ik,hVal⟩ := h.components_unique hk
      have eq : j=k := Fin.ext (H.nat_injective ik)
      exact hVal.trans (congrArg (fun k=>nums (t k)) eq.symm)

include H in
/-- The same actual graph never introduces a second choice of free
assignment in two signed rows, including with repeated names. -/
theorem namedAssignmentGraph_unique {n graph : ℕ} {t s : Fin n→ℕ}
    (ht : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) graph)
    (hs : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (s i)) graph) :
    t=s := by
  funext i
  obtain ⟨p,hp,h⟩ := ht.1 i
  obtain ⟨j,hj⟩ := hs.2 p hp
  obtain ⟨eq,hVal⟩ := h.components_unique hj
  have e : i=j := Fin.ext (H.nat_injective eq)
  exact (H.nat_injective hVal).trans (congrArg s e.symm)

include H in
theorem actual_namedAssignmentGraph_exists
    (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y)
    (insert : HasInternalInsert (rawMem E)) {n : ℕ} (t : Fin n→ℕ) :
    ∃ graph,ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val)
      (fun i=>nums (t i)) graph ∧ RawNamedAssignmentGraph (rawMem E) (nums n) omega graph := by
  have empty : ∀ x,¬rawMem E x (nums 0) := by
    intro x hx
    exact Bool.false_ne_true ((H.1 x).symm.trans hx)
  obtain ⟨graph,hg⟩ := actual_finite_index_graph (rawMem E) (nums 0) empty insert pair
     (fun i : Fin n=>nums i.val) (fun i=>nums (t i))
  exact ⟨graph,hg,H.rawNamedAssignmentGraph_exact.mpr ⟨t,hg⟩⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.rawNamedAssignmentGraph_exact
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.namedAssignmentGraph_unique
