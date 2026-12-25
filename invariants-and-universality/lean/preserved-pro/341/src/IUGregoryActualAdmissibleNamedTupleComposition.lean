import IUGregoryActualAdmissibleNamedAssignmentGraph
import IUGregoryActualFreshMappedAtom

open Function
universe atomD

namespace InvariantsUniversality.GregoryFragment

theorem ModelsIndexGraph.rawRunFunctional {D : Type atomD} {I : Type*} {R : D→D→Prop}
    {idx val : I→D} {g : D} (h : ModelsIndexGraph R idx val g)
    (inj : ∀ i j,idx i=idx j→i=j) : RawRunFunctional R g := by
  rintro x y z ⟨r,hr,hY⟩ ⟨s,hs,hZ⟩
  obtain ⟨i,hi⟩ := h.2 r hr
  obtain ⟨j,hj⟩ := h.2 s hs
  obtain ⟨hx,hy⟩ := hY.components_unique hi
  obtain ⟨hx',hz⟩ := hZ.components_unique hj
  exact hy.trans ((congrArg val (inj i j (hx.symm.trans hx'))).trans hz.symm)

/-- Read atom slots through the actual assignment graph. A result
witness is a true output graph on the atom arity. There is only one
output value per slot, including repeated input names and arity zero. -/
def RawNamedTupleComposition {D : Type atomD} (R : D→D→Prop)
    (omega width arity args names out : D) : Prop :=
  RawNamedAssignmentGraph R arity omega out ∧
    ∀ i,R i arity → ∀ j,R j width → ∀ a,R a omega →
      RawRunValue R args i j → RawRunValue R names j a → RawRunValue R out i a

namespace DeltaFormula

def rawNamedTupleCompositionF {n : ℕ} (omega width arity args names out : Fin n) :
    DeltaFormula n :=
  (rawNamedAssignmentGraphF arity omega out).and
    (bAll arity fun A i=>bAll (A width) fun C j=>bAll (C (A omega)) fun U a=>
      (rawRunValue (U (C (A args))) (U (C i)) (U j)).bImp
        ((rawRunValue (U (C (A names))) (U j) a).bImp
          (rawRunValue (U (C (A out))) (U (C i)) a)))

theorem realize_rawNamedTupleCompositionF {D : Type atomD} (R : D→D→Prop)
    {n : ℕ} (om width arity args names out : Fin n) (v : Fin n→D) :
    (rawNamedTupleCompositionF om width arity args names out).realize R v ↔
      RawNamedTupleComposition R (v om) (v width) (v arity) (v args) (v names) (v out) := by
  simp only [rawNamedTupleCompositionF,RawNamedTupleComposition,DeltaFormula.realize,
    realize_rawNamedAssignmentGraphF,realize_bAll,realize_bImp,realize_rawRunValue,
    Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula
namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)

include H in
theorem actual_namedTupleComposition_exact {n k args names out : ℕ}
    (e : Fin k→Fin n) (t : Fin n→ℕ)
    (hArgs : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (e i).val) args)
    (hNames : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) names) :
    RawNamedTupleComposition (rawMem E) omega (nums n) (nums k) args names out ↔
      ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (t (e i))) out := by
  let R := rawMem E
  have incl {m : ℕ} (i : Fin m) : R (nums i.val) (nums m) := H.member_nat_iff.mpr ⟨i.val,i.isLt,rfl⟩
  have inside (a : ℕ) : R (nums a) omega := (H.2.2 _).mpr ⟨a,rfl⟩
  have inj {m : ℕ} (a b : Fin m) (eq : nums a.val=nums b.val) : a=b :=
    Fin.ext (H.nat_injective eq)
  constructor
  · rintro ⟨total,compose⟩
    obtain ⟨s,hs⟩ := H.rawNamedAssignmentGraph_exact.mp total
    have eq : s=(fun i=>t (e i)) := by
      funext i
      have got := compose (nums i.val) (incl i) (nums (e i).val) (incl (e i))
        (nums (t (e i))) (inside _) (hArgs.1 i) (hNames.1 (e i))
      exact H.nat_injective (hs.rawRunFunctional inj _ _ _ (hs.1 i) got)
    subst s
    exact hs
  · intro hOut
    refine ⟨H.rawNamedAssignmentGraph_exact.mpr ⟨_,hOut⟩,?_⟩
    intro i hi j hj a ha readJ readA
    obtain ⟨l,hl,rfl⟩ := H.member_nat_iff.mp hi
    obtain ⟨m,hm,rfl⟩ := H.member_nat_iff.mp hj
    let x : Fin k := ⟨l,hl⟩
    let y : Fin n := ⟨m,hm⟩
    have eqNm := hArgs.rawRunFunctional inj (nums l) (nums m) (nums (e x).val) readJ (hArgs.1 x)
    have eq : y=e x := inj y (e x) eqNm
    have named := hNames.rawRunFunctional inj (nums m) a (nums (t y)) readA (hNames.1 y)
    rw [named,eq]
    exact hOut.1 x

include H in
theorem actual_namedTupleComposition_exists
    (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y)
    (insert : HasInternalInsert (rawMem E)) {n k args names : ℕ}
    (e : Fin k→Fin n) (t : Fin n→ℕ)
    (hArgs : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (e i).val) args)
    (hNames : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) names) :
    ∃ out,RawNamedTupleComposition (rawMem E) omega (nums n) (nums k) args names out ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (t (e i))) out := by
  obtain ⟨out,hOut,_⟩ := H.actual_namedAssignmentGraph_exists pair insert (fun i=>t (e i))
  exact ⟨out,(H.actual_namedTupleComposition_exact e t hArgs hNames).mpr hOut,hOut⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedTupleCompositionF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_namedTupleComposition_exact
