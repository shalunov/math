import IUGregoryActualDirectFalseTapeTypedAccessibility
import IUGregoryActualFalseTapeCutSaturation

open Set Function
open scoped Classical
universe u v
namespace InvariantsUniversality.GregoryFragment

namespace TypedFalseTapeVerdict

theorem of_closed_actual_chart {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
    {omega unary base key root n env out bank rows : ℕ} (H : OmegaStandard E nums omega)
    (wf : WellFounded B.Depends) (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (loc : RawValuationKey (rawMem E) key root n env) (acc : Acc (DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3)) root)
    (chart : RawRunChart (rawMem E) DeltaFormula.actualFalseTapeInstructionF omega bank rows)
    (row : RawRunValue (rawMem E) rows key out) : TypedFalseTapeVerdict E nums B base key out := by
  let R := rawMem E
  let q := DeltaFormula.actualFalseTapeInstructionF
  let down := RawValuationKeyBelow R (nums 1) (nums 2) (nums 3)
  have ac : Acc down key := valuation_key_accessible_of_formula_child (nums 1) (nums 2) (nums 3) acc key n env loc
  have dom (x c g y w : ℕ) (h : q.realize R ![omega,x,c,g,y,w]) :
      ∀ k,R k c→down k x :=
    ((DeltaFormula.realize_actualFalseTapeInstructionF H ext x c g y w).mp h).dependencies
  have sound (x c g y w : ℕ) (h : q.realize R ![omega,x,c,g,y,w])
      (over : RawRunGraphOn R c g)
      (smaller : ∀ k b,RawRunValue R g k b→TypedFalseTapeVerdict E nums B base k b) :
      TypedFalseTapeVerdict E nums B base x y :=
    local_sound (base:=base) H wf ext parser tags hn hb hnb
      ((DeltaFormula.realize_actualFalseTapeInstructionF H ext x c g y w).mp h) over smaller
  exact actual_bounded_run_sound_of_accessible_keys R q omega down
    (TypedFalseTapeVerdict E nums B base) dom sound ac bank rows chart out row

end TypedFalseTapeVerdict

namespace TypedFalseTapeKey

theorem actual_run_exists {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base key root n env : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (loc : RawValuationKey (rawMem E) key root n env) (acc : Acc (DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3)) root)
    (good : TypedFalseTapeKey E nums B base key) :
    ∃ out packet bank rows,ModelsSetPair (rawMem E) packet bank rows ∧
      RawRunChart (rawMem E) DeltaFormula.actualFalseTapeInstructionF omega bank rows ∧
      RawRunValue (rawMem E) rows key out := by
  let R := rawMem E
  let q := DeltaFormula.actualFalseTapeInstructionF
  let down := RawValuationKeyBelow R (nums 1) (nums 2) (nums 3)
  have ac : Acc down key := valuation_key_accessible_of_formula_child (nums 1) (nums 2) (nums 3) acc key n env loc
  have step (x c : ℕ) (work : RawFalseTapeChildWork E nums B omega base x c)
      (bank rows dep : ℕ) (chart : RawRunChart R q omega bank rows)
      (over : RawRunGraphOn R c dep) (sub : ∀ i,R i dep→R i rows) :
      ∃ y w,q.realize R ![omega,x,c,dep,y,w] := by
    have binary (k b : ℕ) (row : RawRunValue R dep k b) : b=nums 0 ∨ b=nums 1 := by
      obtain ⟨i,hi,read⟩ := row
      obtain ⟨c',_,g',_,w,_,_,hk⟩ := chart.step (show RawRunValue R rows k b from ⟨i,sub i hi,read⟩)
      exact ((DeltaFormula.realize_actualFalseTapeInstructionF H ext k c' g' b w).mp hk).range
    obtain ⟨y,localCheck⟩ := work.step dep over binary
    exact ⟨y,nums 0,(DeltaFormula.realize_actualFalseTapeInstructionF H ext x c dep y (nums 0)).mpr localCheck⟩
  exact actual_bounded_run_exists_of_local_child_shape R coll sep union ins pair q omega down
    (TypedFalseTapeKey E nums B base) (RawFalseTapeChildWork E nums B omega base)
    (fun _ _ h=>actual_child_work H ext parser pair ins coll sep union h)
    (fun _ _ k _ work hk=>work.below_good k hk)
    (fun x _ _ c work=>step x c work) ac good

end TypedFalseTapeKey

namespace DeltaFormula

def actualFalseTapeRefutationF : DeltaFormula 3 :=
  bindActualPair 0 (fun a om assignment=>
    bindActualPair (a 2) (fun b key packet=>
      (actualPair key ((b ∘ a) 1) (b assignment)).and
      (bindActualNumeralF 0 (b om) (fun c zero=>
        rawRunProofPacketF actualFalseTapeInstructionF (c (b om)) (c key) zero (c packet)))))

theorem realize_actualFalseTapeRefutationF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega root parameter evidence assignment : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (hP : ModelsSetPair (rawMem E) parameter omega assignment) :
    actualFalseTapeRefutationF.realize (rawMem E) ![parameter,root,evidence] ↔
      ∃ key packet,ModelsSetPair (rawMem E) evidence key packet ∧
        ModelsSetPair (rawMem E) key root assignment ∧
        ∃ bank rows,ModelsSetPair (rawMem E) packet bank rows ∧
          RawRunChart (rawMem E) actualFalseTapeInstructionF omega bank rows ∧
          RawRunValue (rawMem E) rows key (nums 0) := by
  classical
  let R := rawMem E
  unfold actualFalseTapeRefutationF
  -- Keep the bounded ω lookup conditional on the actual first field of the packet.
  rw [realize_bindActualPair_chained]
  constructor
  · rintro ⟨s,_,om,_,rr,_,ass,_,hRaw,hInner⟩
    obtain ⟨rfl,rfl⟩ := hP.components_unique hRaw
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun key packet=>
      ModelsSetPair R key root assignment ∧ ∃ bank rows,ModelsSetPair R packet bank rows ∧
        RawRunChart R actualFalseTapeInstructionF omega bank rows ∧ RawRunValue R rows key (nums 0)) ?_).mp hInner
    intro s' key r' packet
    simp only [DeltaFormula.realize,realize_actualPair,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
    refine and_congr_right' ?_
    rw [realize_bindActualNumeralF H ext 0 _ _ _ rfl]
    simp only [R,realize_rawRunProofPacketF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  · intro witnessed
    obtain ⟨s,r,hs,hr,hSet⟩ := hP
    refine ⟨s,(hSet _).mpr (Or.inl rfl),omega,(hs _).mpr rfl,
      r,(hSet _).mpr (Or.inr rfl),assignment,(hr _).mpr (Or.inr rfl),⟨s,r,hs,hr,hSet⟩,?_⟩
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun key packet=>
      ModelsSetPair R key root assignment ∧ ∃ bank rows,ModelsSetPair R packet bank rows ∧
        RawRunChart R actualFalseTapeInstructionF omega bank rows ∧ RawRunValue R rows key (nums 0)) ?_).mpr ?_
    · intro s' key r' packet
      simp only [DeltaFormula.realize,realize_actualPair,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
      refine and_congr_right' ?_
      rw [realize_bindActualNumeralF H ext 0 _ _ _ rfl]
      simp only [R,realize_rawRunProofPacketF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
    · exact witnessed

end DeltaFormula

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.TypedFalseTapeVerdict.of_closed_actual_chart
#print axioms InvariantsUniversality.GregoryFragment.TypedFalseTapeKey.actual_run_exists
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_actualFalseTapeRefutationF
