import IUGregoryActualUpperOneCertificate
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace OmegaStandard

theorem actual_upper_ordinary_atom_witness_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega w k l src : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ p q,(∀ x,rawMem E x p ↔ rawMem E x q)→p=q)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    {args : Fin k→Fin w}
    (stamp : TypedRawAtomTape (E:=E) nums src (nums 0) (nums (l+1)) args) :
    ∃ out cert,(DeltaFormula.actualUpperOrdinaryAtomWitnessF 0 1 2 3 4 5 6 7 8 9).realize
      (rawMem E) (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums w,src,out,cert] : Fin 10→ℕ) := by
  let R := rawMem E
  have empty (a : ℕ) : ¬R a (nums 0) := fun h=>Bool.false_ne_true ((H.1 a).symm.trans h)
  obtain ⟨v,om,z,o,two,three,four,width,source,hRead⟩ :=
    H.upper_ordinary_relation_register_exists ext pair ins stamp
  let r (i : Fin 18) := v (Fin.natAdd 9 i)
  obtain ⟨graph,hG⟩ := actual_finite_index_graph R (nums 0) empty ins pair
    (fun i : Fin 18=>nums (i.val+9)) r
  obtain ⟨values,hValues⟩ := actual_finite_member_set R (nums 0) empty ins r
  obtain ⟨cert,hCert⟩ := pair graph values
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums w,src,v 8,cert]
  refine ⟨v 8,cert,(DeltaFormula.realize_actualUpperOrdinaryAtomWitnessF H ext 0 1 2 3 4 5 6 7 8 9 t rfl).mpr ?_⟩
  refine ⟨graph,values,r,hCert,fun i=>⟨(hValues _).mpr ⟨i,rfl⟩,hG.1 i⟩,?_⟩
  have aligned : Fin.append (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums w,src,v 8] : Fin 9→ℕ) r = v := by
    funext i
    fin_cases i <;> first
    | exact om.symm
    | exact z.symm
    | exact o.symm
    | exact two.symm
    | exact three.symm
    | exact four.symm
    | exact width.symm
    | exact source.symm
    | rfl
  exact aligned.symm ▸ hRead

theorem actual_upper_ordinary_atom_witness_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary w k l src out cert : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ p q,(∀ x,rawMem E x p ↔ rawMem E x q)→p=q)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {args : Fin k→Fin w}
    (stamp : TypedRawAtomTape (E:=E) nums src (nums 0) (nums (l+1)) args)
    (h : (DeltaFormula.actualUpperOrdinaryAtomWitnessF 0 1 2 3 4 5 6 7 8 9).realize
      (rawMem E) (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums w,src,out,cert] : Fin 10→ℕ)) :
    ∃ recv : ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.codeRelationAt k l args),recv.root=out := by
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums w,src,out,cert]
  obtain ⟨g,s,r,_,_,hRead⟩ := (DeltaFormula.realize_actualUpperOrdinaryAtomWitnessF H ext
    0 1 2 3 4 5 6 7 8 9 t rfl).mp h
  let v : Fin 27→ℕ := Fin.append
    (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums w,src,out] : Fin 9→ℕ) r
  exact H.upper_ordinary_relation_register_sound ext parser tags hn hb hnb v rfl rfl rfl rfl
    rfl rfl rfl stamp hRead

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_ordinary_atom_witness_exists
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_ordinary_atom_witness_sound
