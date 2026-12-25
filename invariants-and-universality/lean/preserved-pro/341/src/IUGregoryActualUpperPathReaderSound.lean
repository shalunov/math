import IUGregoryActualUpperPathReaderInvariant

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace ActualUpperPathState

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
include H parser tags hn hb hnb

theorem zero {input key : ℕ} {tuple : Bool}
    (raw : RawUpperPathZero (rawMem E) omega (nums 0) (nums 1) key) :
    ActualUpperPathState.{u} (E:=E) nums B input tuple 0 key := by
  let R := rawMem E
  obtain ⟨root,pack,rawWidth,rawSlot,hKey,hPack,hWidth,hSlot,g,hAtom,hG⟩ := raw
  obtain ⟨w,rfl⟩ := (H.2.2 _).mp hWidth
  obtain ⟨s,hs,rfl⟩ := H.member_nat_iff.mp hSlot
  let slot : Fin w := ⟨s,hs⟩
  let args : Fin 1→Fin w := fun _=>slot
  have graph : ModelsIndexGraph R (fun i : Fin 1=>nums i) (fun i=>nums (args i)) g :=
    rawLiteralFiniteGraph_iff_index_graph.mp (show RawLiteralFiniteGraph R
      (List.ofFn (fun i : Fin 1=>(nums i,nums (args i)))) g from hG)
  have stamp : TypedRawAtomTape (E:=E) nums root (nums 0) (nums (0+1)) args := ⟨g,hAtom,graph⟩
  let A := ActualMarkedFormulaRead.actualOrdinaryAtomAt (n:=w) (k:=1) (l:=0) H parser tags hn hb hnb stamp
  refine ⟨w,root,slot,⟨pack,hKey,hPack⟩,?_⟩
  intro inputs _
  cases tuple <;> exact ⟨A,rfl⟩

include ext
theorem advance {input j old new leaf : ℕ} {tuple : Bool}
    (functional : tuple=true→RawRunFunctional (rawMem E) input)
    (oldGood : ActualUpperPathState.{u} (E:=E) nums B input tuple j old)
    (step : RawUpperPathStep (rawMem E) tuple omega (nums 0) (nums 1) (nums 2) (nums 3)
      input (nums j) old new leaf) :
    ActualUpperPathState.{u} (E:=E) nums B input tuple (j+1) new := by
  let R := rawMem E
  obtain ⟨ow,prev,s,located,holds⟩ := oldGood
  obtain ⟨prev',pk,pw,ps,root,packed,newWidth,newSlot,hOld,hOldFields,hNew,hNewFields,h⟩ := step
  obtain ⟨rfl,rfl,rfl⟩ := located.components_unique ⟨pk,hOld,hOldFields⟩
  obtain ⟨hw,hs,lastWidth,suc,shape,tail⟩ := h
  obtain ⟨w,rfl⟩ := (H.2.2 _).mp hw
  obtain ⟨x,hx,rfl⟩ := H.member_nat_iff.mp hs
  have eqW : ow=w+1 := H.nat_injective (ext _ _ (fun a=>(suc a).trans (H.2.1 w a).symm))
  subst ow
  have eqS : s=Fin.last w := Fin.ext (H.nat_injective lastWidth)
  subst s
  let slot : Fin w := ⟨x,hx⟩
  refine ⟨w,root,slot,⟨packed,hNew,hNewFields⟩,?_⟩
  intro inputs hInput
  let former : Fin j→Fin (w+1) := fun z=>(inputs z.castSucc).castSucc
  have formerRead : UpperPathInput R nums input tuple former := by
    intro hh i
    exact hInput hh i.castSucc
  obtain ⟨oldRecv,sameRoot⟩ := holds former formerRead
  subst prev
  cases tuple with
  | false =>
    obtain ⟨g,hFrame,hGraph⟩ := tail
    let args : Fin 2→Fin (w+1) := ![Fin.last w,slot.castSucc]
    have graph : ModelsIndexGraph R (fun i : Fin 2=>nums i) (fun i=>nums (args i)) g :=
      rawLiteralFiniteGraph_iff_index_graph.mp (show RawLiteralFiniteGraph R
        (List.ofFn (fun i : Fin 2=>(nums i,nums (args i)))) g from hGraph)
    have stamp : TypedRawAtomTape (E:=E) nums leaf (nums 0) (nums (1+1)) args := ⟨g,hFrame,graph⟩
    let A := ActualMarkedFormulaRead.actualOrdinaryAtomAt (n:=w+1) (k:=2) (l:=1) H parser tags hn hb hnb stamp
    exact ⟨ActualMarkedFormulaRead.actualUpperAndExistsAt H parser tags hn hb hnb oldRecv A shape,rfl⟩
  | true =>
    obtain ⟨a,hR,_,g,hFrame,hGraph⟩ := tail
    have ea : a=nums (inputs (Fin.last j)) :=
      functional rfl _ _ _ hR (hInput rfl (Fin.last j))
    subst a
    let args : Fin 3→Fin (w+1) := ![Fin.last w,(inputs (Fin.last j)).castSucc,slot.castSucc]
    have graph : ModelsIndexGraph R (fun i : Fin 3=>nums i) (fun i=>nums (args i)) g :=
      rawLiteralFiniteGraph_iff_index_graph.mp (show RawLiteralFiniteGraph R
        (List.ofFn (fun i : Fin 3=>(nums i,nums (args i)))) g from hGraph)
    have stamp : TypedRawAtomTape (E:=E) nums leaf (nums 0) (nums (2+1)) args := ⟨g,hFrame,graph⟩
    let A := ActualMarkedFormulaRead.actualOrdinaryAtomAt (n:=w+1) (k:=3) (l:=2) H parser tags hn hb hnb stamp
    exact ⟨ActualMarkedFormulaRead.actualUpperAndExistsAt H parser tags hn hb hnb oldRecv A shape,rfl⟩

theorem of_bounded_witness {input j root witness w : ℕ} {tuple : Bool}
    (slot : Fin w) (inputs : Fin j→Fin w)
    (functional : tuple=true→RawRunFunctional (rawMem E) input)
    (hInput : UpperPathInput (rawMem E) nums input tuple inputs)
    (raw : RawUpperPathWitness (rawMem E) tuple omega (nums 0) (nums 1)
      input (nums j) root (nums w) (nums slot) witness) :
    ∃ recv : ActualMarkedFormulaRead.{u} (E:=E) nums B (upperPathFormula tuple j inputs slot),
      recv.root=root := by
  obtain ⟨start,rest,finish,run,_,_,hStart,hEnd,hRun⟩ := raw
  have h := H.actual_numeral_iteration_sound ext hRun
    (ActualUpperPathState.{u} (E:=E) nums B input tuple)
    (ActualUpperPathState.zero H parser tags hn hb hnb hStart)
    (fun i prev next cert prior hQ=>ActualUpperPathState.advance H ext parser tags hn hb hnb
      functional prior ((DeltaFormula.realize_rawUpperPathStepF H ext tuple input (nums i) prev next cert).mp hQ))
  obtain ⟨width,p,x,record,hRead⟩ := h
  obtain ⟨rfl,widthEq,xEq⟩ := hEnd.components_unique record
  have sameW := H.nat_injective widthEq
  subst width
  have sameX : slot=x := Fin.ext (H.nat_injective xEq)
  subst x
  exact hRead inputs hInput

end ActualUpperPathState
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualUpperPathState.of_bounded_witness
