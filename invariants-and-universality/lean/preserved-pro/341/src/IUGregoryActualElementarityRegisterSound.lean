import IUGregoryActualElementarityRegister

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace OmegaStandard

theorem actual_elementarity_register_sound {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {B : RawBank} {omega unary n : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (rawWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (v : Fin 36→ℕ) (om : v 0=omega) (z : v 1=nums 0) (o : v 2=nums 1) (two : v 3=nums 2)
    (three : v 4=nums 3) (four : v 5=nums 4) (five : v 6=nums 5) (width : v 7=nums n)
    (h : DeltaFormula.actualElementarityRegisterF.realize (rawMem E) v) :
    (B.markedSelectedFormula wf nums n (v 9))∈
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n ∧
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B
      (B.markedSelectedFormula wf nums n (v 9)).finitePairElementarity,A.root=v 8 := by
  let R := rawMem E
  let p := B.markedSelectedFormula wf nums n (v 9)
  simp only [DeltaFormula.actualElementarityRegisterF,DeltaFormula.realize,
    DeltaFormula.realize_atRawFields4,DeltaFormula.realize_atRawFields10,DeltaFormula.realize_actualPair,
    DeltaFormula.realize_actualNumeralSuccessorF,DeltaFormula.realize_rawElementarityLogicShellF,
    DeltaFormula.realize_rawFiniteUniversalTraceF] at h
  obtain ⟨checked,natSum,natNext,hUP,lower,upper,hLm,hLp,hL,hRm,hRp,hR,guard,logic,closing⟩ := h
  obtain ⟨n₁,n₂,e₁,e₂,e₃⟩ := H.actual_natAdd_bounded_read_sound ext 0 7 7 11 13 v om natSum
  have a₁ := H.nat_injective (e₁.symm.trans width)
  have a₂ := H.nat_injective (e₂.symm.trans width)
  subst n₁
  subst n₂
  have double : v 11=nums (n+n) := e₃
  have nextDouble : v 12=nums (n+n+1) := by
    apply ext
    intro x
    rw [double] at natNext
    exact (natNext x).trans (H.2.1 (n+n) x).symm
  obtain ⟨typed,mark⟩ := H.actual_typed_marked_witness_sound ext parser rawWF
    (by simpa only [om,width] using checked)
  refine ⟨RawBank.originalMarkedSubformulaFragment_contains_selected wf parser H.nat_injective typed mark,?_⟩
  obtain ⟨L,hLl⟩ := ActualMarkedFormulaRead.read_native_shift_five H ext parser wf tags hn hb hnb rawWF
    typed mark (by simpa only [om] using lower)
  obtain ⟨U,hUr⟩ := ActualMarkedFormulaRead.read_native_upper H ext parser wf tags hn hb hnb typed mark
    (by simpa only [om,width] using hUP) upper
  have mapL := H.rawDoubleNamedSlotOmegaGraph_modelsIndexGraph ext
    ((DeltaFormula.realize_rawDoubleNamedSlotOmegaGraphF H ext true 0 7 19 20 v n om width).mp hLm)
  have mapR := H.rawDoubleNamedSlotOmegaGraph_modelsIndexGraph ext
    ((DeltaFormula.realize_rawDoubleNamedSlotOmegaGraphF H ext false 0 7 24 25 v n om width).mp hRm)
  obtain ⟨left,hLeft⟩ := ActualMarkedFormulaRead.read_native_named_rename H ext parser tags hn hb hnb rawWF L
    (doubleNamedSlot true n) (doubleNamedOmegaValue true n)
    (fun d i=>(doubleNamedSlot_val_eq_omegaValue true n d i).symm)
    (fun _ d t a=>snoc_comp_doubleNamedSlot true n d t a)
    (by simpa only [om] using hLp) mapL (by simpa only [hLl] using hL)
  obtain ⟨right,hRight⟩ := ActualMarkedFormulaRead.read_native_named_rename H ext parser tags hn hb hnb rawWF U
    (doubleNamedSlot false n) (doubleNamedOmegaValue false n)
    (fun d i=>(doubleNamedSlot_val_eq_omegaValue false n d i).symm)
    (fun _ d t a=>snoc_comp_doubleNamedSlot false n d t a)
    (by simpa only [om] using hRp) mapR (by simpa only [hUr] using hR)
  obtain ⟨guardRead,hGuard⟩ := H.actual_finite_graph_pairs_read ext parser tags hn hb hnb
    (by simpa only [om,z,o,two,three,five,width,double] using guard)
  obtain ⟨left',readL⟩ : ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B
    ((p.changeTape (·+5)).renameSlots (Fin.castAdd n)),A.root=v 22 := by
    rw [← doubleNamedSlot_left_zero n]
    exact ⟨left,hLeft⟩
  obtain ⟨right',readR⟩ : ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B
    (p.interpretFiniteTape.renameSlots (Fin.natAdd n)),A.root=v 27 := by
    rw [← doubleNamedSlot_right_zero n]
    exact ⟨right,hRight⟩
  exact ActualMarkedFormulaRead.actualReadClosedElementarityMatrix H parser tags hn hb hnb guardRead left' right'
    (by simpa only [hGuard,readL,readR,o,three] using logic)
    (by simpa only [z,o,two,double,nextDouble] using closing)

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_elementarity_register_sound
