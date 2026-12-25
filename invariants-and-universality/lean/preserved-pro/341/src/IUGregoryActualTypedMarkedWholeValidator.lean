import IUGregoryActualTypedMarkedKeyValidator
import IUGregoryActualUpperSemanticReadbackCore

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

/-- One literal admitted object certifying that the entire actual
formula, including every present conjunct, is typed at the exact
given width and uses the marked original alphabet. -/
def actualTypedMarkedWitnessF : DeltaFormula 4 :=
  bindActualPair 3 (fun a key rest=>
    (actualPair key (a 2) (a 1)).and
      (bindActualPair rest (fun b out chart=>
        rawRunProofPacketF actualMarkedKeyValidatorF ((b ∘ a) 0) (b key) out chart)))

theorem realize_actualTypedMarkedWitnessF {D : Type u} (R : D→D→Prop) (omega width root witness : D) :
    actualTypedMarkedWitnessF.realize R ![omega,width,root,witness] ↔
      ∃ key rest out chart,ModelsSetPair R witness key rest ∧ ModelsSetPair R key root width ∧
        ModelsSetPair R rest out chart ∧
        ∃ bank rows,ModelsSetPair R chart bank rows ∧ RawRunChart R actualMarkedKeyValidatorF omega bank rows ∧
          RawRunValue R rows key out := by
  unfold actualTypedMarkedWitnessF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun key rest=>
    ModelsSetPair R key root width ∧ ∃ out chart,ModelsSetPair R rest out chart ∧
      ∃ bank rows,ModelsSetPair R chart bank rows ∧ RawRunChart R actualMarkedKeyValidatorF omega bank rows ∧
        RawRunValue R rows key out) ?_).trans ?_
  · intro s key r rest
    simp only [DeltaFormula.realize,realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last]
    refine and_congr_right' ((realize_bindActualPair_of_exactRead R _ _ _ (fun out chart=>∃ bank rows,ModelsSetPair R chart bank rows ∧ RawRunChart R actualMarkedKeyValidatorF omega bank rows ∧ RawRunValue R rows key out) ?_).trans ?_)
    · intros
      simp only [realize_rawRunProofPacketF,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply] <;> rfl
    · simp only [Fin.snoc_last]
  · constructor
    · rintro ⟨key,rest,hW,hKey,out,chart,hP,body⟩
      exact ⟨key,rest,out,chart,hW,hKey,hP,body⟩
    · rintro ⟨key,rest,out,chart,hW,hKey,hP,body⟩
      exact ⟨key,rest,hW,hKey,out,chart,hP,body⟩

end DeltaFormula

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))

include H ext parser in
theorem actual_typed_marked_witness_sound (rawWF : WellFounded (rawMem E))
    {n root witness : ℕ} (h : DeltaFormula.actualTypedMarkedWitnessF.realize (rawMem E) ![omega,nums n,root,witness]) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4) := by
  let R := rawMem E
  let q := DeltaFormula.actualMarkedKeyValidatorF
  let down := FreshPhysicalKeyChild R (nums 1) (nums 2) (nums 3)
  obtain ⟨key,rest,out,chart,_,loc,_,bank,rows,_,run,row⟩ :=
    (DeltaFormula.realize_actualTypedMarkedWitnessF R omega (nums n) root witness).mp h
  have ac : Acc down key := freshPhysicalKeyChild_acc_of_raw_acc (rawWF.apply root) key (nums n) loc
  have read : ActualMarkedKeyReadback E nums B key :=
    actual_bounded_run_sound_of_accessible_keys R q omega down
      (fun k (_ : ℕ)=>ActualMarkedKeyReadback E nums B k)
      (fun x c g y w hQ=>((DeltaFormula.realize_actualMarkedKeyValidatorF H ext x c g y w).mp hQ).dependencies)
      (fun x c g y w hQ cover below=>ActualMarkedKeyReadback.local_sound H ext parser
        ((DeltaFormula.realize_actualMarkedKeyValidatorF H ext x c g y w).mp hQ) cover below)
      ac bank rows run out row
  exact read n root loc

include H ext parser in
theorem actual_typed_marked_witness_exists {n root : ℕ} (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4)) :
    ∃ witness,DeltaFormula.actualTypedMarkedWitnessF.realize (rawMem E) ![omega,nums n,root,witness] := by
  let R := rawMem E
  let q := DeltaFormula.actualMarkedKeyValidatorF
  let down := FreshPhysicalKeyChild R (nums 1) (nums 2) (nums 3)
  obtain ⟨key,loc⟩ := pair root (nums n)
  have ac : Acc down key := freshPhysicalKeyChild_acc_of_raw_acc (rawWF.apply root) key (nums n) loc
  have available (k : ℕ) (h : ActualUpperTypedKey E nums B k) :=
    ActualUpperTypedKey.actual_work H ext parser pair ins coll sep union h
  have buildStep (k c g : ℕ) (good : ActualUpperTypedKey E nums B k)
      (work : ActualUpperWork E nums B omega k c) (over : RawRunGraphOn R c g) :
      ∃ y w,q.realize R ![omega,k,c,g,y,w] := by
    obtain ⟨y,w,a,aWidth,hKey,atomic|other⟩ := work.step g over
    · obtain ⟨m,p,hK,old,mark⟩ := good
      obtain ⟨rfl,rfl⟩ := hK.components_unique hKey
      have tag : ∃ z,ModelsSetPair R p (nums 0) z := by
        rcases atomic.2 with ⟨_,⟨z,_,hp,_,_⟩⟩|upper
        · exact ⟨z,hp⟩
        · obtain ⟨_,_,_,z,_,hp,_,_⟩ := H.actual_upper_ordinary_input_positive ext upper
          exact ⟨z,hp⟩
      obtain ⟨_,hT⟩ := tag
      have hAtom : RawTypedMarkedAtom R omega (nums 0) (nums 2) (nums m) p := by
        have ne (j : ℕ) (h : j≠0) : nums j≠nums 0 := fun e=>h (H.nat_injective e)
        revert mark
        cases old with
        | @atomNode _ p' arity label args stamp =>
          intro mark
          exact H.typed_marked_atom_is_actual stamp (mark.root ((parser.2 m p).1 arity label args stamp))
        | negNode hp _ => exact fun _=>(ne 1 (by decide) (hp.components_unique hT).1).elim
        | binderNode hp _ => exact fun _=>(ne 2 (by decide) (hp.components_unique hT).1).elim
        | allNode hp _ => exact fun _=>(ne 3 (by decide) (hp.components_unique hT).1).elim
      exact ⟨y,w,(DeltaFormula.realize_actualMarkedKeyValidatorF H ext k c g y w).mpr
        ⟨p,nums m,hK,Or.inl ⟨atomic.1,hAtom⟩⟩⟩
    · exact ⟨y,w,(DeltaFormula.realize_actualMarkedKeyValidatorF H ext k c g y w).mpr
      ⟨a,aWidth,hKey,Or.inr other⟩⟩
  obtain ⟨out,chart,bank,rows,hChart,run,row⟩ :=
    actual_bounded_run_exists_of_local_child_shape R coll sep union ins pair q omega down
      (ActualUpperTypedKey E nums B) (ActualUpperWork E nums B omega)
      (fun x _ h=>available x h) (fun _ _ k _ w hk=>w.smaller k hk)
      (fun x _ good c work _ _ graph _ over _=>buildStep x c graph good work over)
      ac ⟨n,root,loc,typed,mark⟩
  obtain ⟨rest,hRest⟩ := pair out chart
  obtain ⟨witness,hWitness⟩ := pair key rest
  exact ⟨witness,(DeltaFormula.realize_actualTypedMarkedWitnessF R omega (nums n) root witness).mpr
    ⟨key,rest,out,chart,hWitness,loc,hRest,bank,rows,hChart,run,row⟩⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_typed_marked_witness_sound
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_typed_marked_witness_exists
