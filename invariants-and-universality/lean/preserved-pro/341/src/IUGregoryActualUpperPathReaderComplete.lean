import IUGregoryActualUpperPathReaderSound
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
include H pair ins

/-- Exact upper path series before packing it into the one
finite numerical-iteration certificate. Width is decreasing
along the series; the previous target is literally the last
opened variable. No ordinal or arithmetic table is assumed. -/
theorem actual_upper_path_series {input j w : ℕ} (tuple : Bool)
    (slot : Fin w) (inputs : Fin j→Fin w)
    (hInput : UpperPathInput (rawMem E) nums input tuple inputs) :
    ∃ value : ℕ→ℕ, ∃ root,
      RawUpperPathZero (rawMem E) omega (nums 0) (nums 1) (value 0) ∧
      RawValuationKey (rawMem E) (value j) root (nums w) (nums slot) ∧
      ∀ i,i<j→∃ leaf,RawUpperPathStep (rawMem E) tuple omega (nums 0) (nums 1) (nums 2) (nums 3)
        input (nums i) (value i) (value (i+1)) leaf := by
  let R := rawMem E
  induction j generalizing w with
  | zero =>
    let args : Fin 1→Fin w := fun _=>slot
    obtain ⟨root,g,hAtom,hGraph⟩ := H.actual_numeral_argument_atom_tape pair ins
      (atom:=nums 0) (sym:=nums 1) args
    obtain ⟨fields,hFields⟩ := pair (nums w) (nums slot)
    obtain ⟨key,hKey⟩ := pair root fields
    have hG : RawLiteralFiniteGraph R [(nums 0,nums slot)] g :=
      rawLiteralFiniteGraph_iff_index_graph.mpr hGraph
    exact ⟨fun _=>key,root,
      ⟨root,fields,nums w,nums slot,hKey,hFields,(H.2.2 _).mpr ⟨w,rfl⟩,
        H.member_nat_iff.mpr ⟨slot,slot.isLt,rfl⟩,g,hAtom,hG⟩,
      ⟨fields,hKey,hFields⟩,fun i impossible=>(Nat.not_lt_zero i impossible).elim⟩
  | succ i ih =>
    let pfx : Fin i→Fin (w+1) := fun a=>(inputs a.castSucc).castSucc
    have hPfx : UpperPathInput R nums input tuple pfx := fun ht a=>hInput ht a.castSucc
    obtain ⟨value,prev,zero,prevKey,earlier⟩ := ih (Fin.last w) pfx hPfx
    obtain ⟨leaf,leafExact⟩ : ∃ leaf,
        if tuple then
          ∃ x,RawRunValue R input (nums i) x ∧ R x (nums w) ∧ ∃ g,
            RawAtomFrame R leaf (nums 0) (nums 3) (nums 3) g ∧
              RawLiteralFiniteGraph R [(nums 0,nums w),(nums 1,x),(nums 2,nums slot)] g
        else
          ∃ g,RawAtomFrame R leaf (nums 0) (nums 2) (nums 2) g ∧
            RawLiteralFiniteGraph R [(nums 0,nums w),(nums 1,nums slot)] g := by
      cases tuple
      · let args : Fin 2→Fin (w+1) := ![Fin.last w,slot.castSucc]
        obtain ⟨leaf,g,hAtom,hGraph⟩ := H.actual_numeral_argument_atom_tape pair ins
          (atom:=nums 0) (sym:=nums 2) args
        exact ⟨leaf,g,hAtom,rawLiteralFiniteGraph_iff_index_graph.mpr hGraph⟩
      · let x := inputs (Fin.last i)
        let args : Fin 3→Fin (w+1) := ![Fin.last w,x.castSucc,slot.castSucc]
        obtain ⟨leaf,g,hAtom,hGraph⟩ := H.actual_numeral_argument_atom_tape pair ins
          (atom:=nums 0) (sym:=nums 3) args
        exact ⟨leaf,nums x,hInput rfl (Fin.last i),H.member_nat_iff.mpr ⟨x,x.isLt,rfl⟩,g,hAtom,
          rawLiteralFiniteGraph_iff_index_graph.mpr hGraph⟩
    obtain ⟨root,hPack⟩ := actual_upper_and_exists pair (nums 2) (nums 3) prev leaf
    obtain ⟨fields,hFields⟩ := pair (nums w) (nums slot)
    obtain ⟨key,hKey⟩ := pair root fields
    obtain ⟨oldFields,hOld,hOldFields⟩ := prevKey
    have last : RawUpperPathStep R tuple omega (nums 0) (nums 1) (nums 2) (nums 3)
        input (nums i) (value i) key leaf :=
      ⟨prev,oldFields,nums (w+1),nums w,root,fields,nums w,nums slot,
        hOld,hOldFields,hKey,hFields,(H.2.2 _).mpr ⟨w,rfl⟩,
        H.member_nat_iff.mpr ⟨slot,slot.isLt,rfl⟩,rfl,H.2.1 w,hPack,leafExact⟩
    let extended (r : ℕ) := if r=i+1 then key else value r
    refine ⟨extended,root,?_ ,?_ ,?_⟩
    · simpa only [extended,if_neg ((by omega : 0≠i+1))] using zero
    · simpa only [extended,if_pos rfl] using (show RawValuationKey R key root (nums w) (nums slot) from
        ⟨fields,hKey,hFields⟩)
    · intro r hr
      have hr' : r ≠ i+1 := Nat.ne_of_lt hr
      by_cases h : r=i
      · subst r
        exact ⟨leaf,by simpa only [extended,if_neg hr',if_pos rfl] using last⟩
      · have hlt : r<i := by omega
        have hs : r+1≠i+1 := fun e=>h (Nat.succ.inj e)
        obtain ⟨c,hc⟩ := earlier r hlt
        exact ⟨c,by simpa only [extended,if_neg hr',if_neg hs] using hc⟩

include ext
theorem actual_upper_path_witness_exists {input j w : ℕ} (tuple : Bool)
    (slot : Fin w) (inputs : Fin j→Fin w)
    (hInput : UpperPathInput (rawMem E) nums input tuple inputs) :
    ∃ root witness,RawUpperPathWitness (rawMem E) tuple omega (nums 0) (nums 1)
      input (nums j) root (nums w) (nums slot) witness := by
  obtain ⟨value,root,zero,finish,steps⟩ := H.actual_upper_path_series pair ins tuple slot inputs hInput
  have ready (i : ℕ) (hi : i<j) :
      ∃ cert,(DeltaFormula.rawUpperPathStepF tuple).realize (rawMem E)
        ![omega,input,nums i,value i,value (i+1),cert] := by
    obtain ⟨leaf,h⟩ := steps i hi
    exact ⟨leaf,(DeltaFormula.realize_rawUpperPathStepF H ext tuple input (nums i) (value i) (value (i+1)) leaf).mpr h⟩
  obtain ⟨run,hRun⟩ := H.actual_numeral_iteration_exists ins pair
    (DeltaFormula.rawUpperPathStepF tuple) input j value ready
  obtain ⟨rest,hRest⟩ := pair (value j) run
  obtain ⟨whole,hW⟩ := pair (value 0) rest
  exact ⟨root,whole,value 0,rest,value j,run,hW,hRest,zero,finish,hRun⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_path_witness_exists
