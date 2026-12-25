import IUGregoryActualFreshArgumentComposition
import IUGregoryActualUniformPhysicalRewriteSound
import IUGregoryActualRawAtomUniqueness

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawMappedAtom {D : Type u} (R : D→D→Prop)
    (atom map x y outputArgs : D) : Prop :=
  ∃ sym arity inputArgs,RawAtomFrame R x atom sym arity inputArgs ∧
    RawAtomFrame R y atom sym arity outputArgs ∧ RawRunComposition R arity inputArgs map outputArgs

theorem RawMappedAtom.input_tag {D : Type u} {R : D→D→Prop}
    {atom map x y g : D} (h : RawMappedAtom R atom map x y g) :
    ∃ p,ModelsSetPair R x atom p := by
  obtain ⟨_,_,_,⟨p,_,hP,_,_⟩,_,_⟩ := h
  exact ⟨p,hP⟩

namespace DeltaFormula

def rawAtomFrameF {n : ℕ} (x tag sym dom args : Fin n) : DeltaFormula n :=
  bindActualPair x (fun u t p => ((DeltaFormula.equal t (u tag)).and
    (bindActualPair p (fun v s q => (DeltaFormula.equal s ((v ∘ u) sym)).and
      (actualPair q ((v ∘ u) dom) ((v ∘ u) args))))))

theorem realize_rawAtomFrameF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (x tag sym dom args : Fin n) (t : Fin n→D) :
    (rawAtomFrameF x tag sym dom args).realize R t ↔
      RawAtomFrame R (t x) (t tag) (t sym) (t dom) (t args) := by
  unfold rawAtomFrameF RawAtomFrame
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag' p =>
    tag'=t tag ∧ ∃ q, ModelsSetPair R p (t sym) q ∧ ModelsSetPair R q (t dom) (t args)) ?_).trans ?_
  · intro s tag' r p
    simp only [DeltaFormula.realize,Fin.snoc_last,Fin.snoc_castSucc]
    refine and_congr_right' ?_
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun sym' q =>
      sym'=t sym ∧ ModelsSetPair R q (t dom) (t args)) ?_).trans ?_
    · intro s' sym' r' q
      simp [DeltaFormula.realize,realize_actualPair,Function.comp_apply]
    · rw [Fin.snoc_last]
      aesop
  · aesop

def bindRawAtomFrame {n : ℕ} (x : Fin n)
    (read : (Fin n→Fin (n+12)) → Fin (n+12) → Fin (n+12) → Fin (n+12) → Fin (n+12) → DeltaFormula (n+12)) :
    DeltaFormula n :=
  bindActualPair x (fun a tag p => bindActualPair p (fun b sym q =>
    bindActualPair q (fun c dom args => read (c ∘ b ∘ a) ((c ∘ b) tag) (c sym) dom args)))


def rawMappedAtomF {n : ℕ} (atom map x y outputArgs : Fin n) : DeltaFormula n :=
  bindRawAtomFrame x (fun up tag sym dom args =>
    (DeltaFormula.equal tag (up atom)).and
      ((rawAtomFrameF (up y) tag sym dom (up outputArgs)).and
        (rawRunCompositionF dom args (up map) (up outputArgs))))

theorem realize_rawMappedAtomF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (atom map x y outputArgs : Fin n) (t : Fin n→D) :
    (rawMappedAtomF atom map x y outputArgs).realize R t ↔
      RawMappedAtom R (t atom) (t map) (t x) (t y) (t outputArgs) := by
  unfold rawMappedAtomF bindRawAtomFrame RawMappedAtom RawAtomFrame
  let Q (tag sym dom args : D) : Prop :=
    RawAtomFrame R (t y) tag sym dom (t outputArgs) ∧
      RawRunComposition R dom args (t map) (t outputArgs)
  change _ ↔ ∃ sym dom args, (∃ p q, ModelsSetPair R (t x) (t atom) p ∧
    ModelsSetPair R p sym q ∧ ModelsSetPair R q dom args) ∧
      RawAtomFrame R (t y) (t atom) sym dom (t outputArgs) ∧
      RawRunComposition R dom args (t map) (t outputArgs)
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag p =>
    ∃ sym q dom args,ModelsSetPair R p sym q ∧ ModelsSetPair R q dom args ∧
      tag=t atom ∧ Q tag sym dom args) ?_).trans ?_
  · intro s tag r p
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun sym q =>
      ∃ dom args,ModelsSetPair R q dom args ∧ tag=t atom ∧ Q tag sym dom args) ?_).trans ?_
    · intro s' sym r' q
      refine (realize_bindActualPair_of_exactRead R _ _ _ (fun dom args =>
        tag=t atom ∧ Q tag sym dom args) ?_).trans ?_
      · intro ss dom rr args
        simp only [Q,DeltaFormula.realize,realize_rawAtomFrameF,realize_rawRunCompositionF,
          Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
      · rw [Fin.snoc_last]
    · rw [Fin.snoc_last]
      constructor
      · rintro ⟨sym,q,hq,dom,args,hA,h⟩
        exact ⟨sym,q,dom,args,hq,hA,h⟩
      · rintro ⟨sym,q,dom,args,hq,hA,h⟩
        exact ⟨sym,q,hq,dom,args,hA,h⟩
  · constructor
    · rintro ⟨tag,p,hp,sym,q,dom,args,hq,hA,rfl,h⟩
      exact ⟨sym,dom,args,⟨p,q,hp,hq,hA⟩,h⟩
    · rintro ⟨sym,dom,args,⟨p,q,hp,hq,hA⟩,h⟩
      exact ⟨t atom,p,hp,sym,q,dom,args,hq,hA,rfl,h⟩

end DeltaFormula

/-- Atomic read/write through one actual numeral-index map. -/
theorem OmegaStandard.actual_mapped_atom_exists_of_index
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega source target k atom x sym map : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E))
    (projection : Fin source→Fin target) (scalar : ℕ→ℕ) (projection_read : ∀ i : Fin source,scalar i.val=(projection i).val)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (scalar i)) map)
    {args : Fin k→Fin source}
    (old : TypedRawAtomTape (E:=E) nums x atom sym args) :
    ∃ y g,RawMappedAtom (rawMem E) atom map x y g := by
  obtain ⟨input,frame,reads⟩ := old
  obtain ⟨y,g,newFrame,newReads⟩ :=
    H.actual_numeral_argument_atom_tape pair ins (atom:=atom) (sym:=sym)
      (projection ∘ args)
  exact ⟨y,g,sym,nums k,input,frame,newFrame,
    (H.actual_argument_reindex_composition_iff args projection scalar projection_read reads hMap).mpr newReads⟩

/-- Every accepted atomic output is exactly the finite argument
move at its currently asserted full width. The input label and
arity do not change. -/
theorem OmegaStandard.actual_mapped_atom_read_of_index
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega source target k atom x y sym map output : ℕ}
    (H : OmegaStandard E nums omega)
    (projection : Fin source→Fin target) (scalar : ℕ→ℕ) (projection_read : ∀ i : Fin source,scalar i.val=(projection i).val)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (scalar i)) map)
    {args : Fin k→Fin source}
    (old : TypedRawAtomTape (E:=E) nums x atom sym args)
    (made : RawMappedAtom (rawMem E) atom map x y output) :
    TypedRawAtomTape (E:=E) nums y atom sym (projection ∘ args) := by
  obtain ⟨input,frame,reads⟩ := old
  obtain ⟨label,arity,inArgs,oldFrame,newFrame,composition⟩ := made
  obtain ⟨_,rfl,rfl,rfl⟩ := frame.fields_unique oldFrame
  exact ⟨output,newFrame,(H.actual_argument_reindex_composition_iff args projection scalar projection_read reads hMap).mp composition⟩

/-- A single actual finite atomic fresh-slot output, with the
shared fixed-base map used by all arities and binder depths. -/
theorem OmegaStandard.actual_fresh_mapped_atom_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega base depth k atom x sym map : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E))
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (freshAbsoluteIndex base i)) map)
    {args : Fin k→Fin (base+depth)}
    (old : TypedRawAtomTape (E:=E) nums x atom sym args) :
    ∃ y g,RawMappedAtom (rawMem E) atom map x y g :=
  H.actual_mapped_atom_exists_of_index pair ins (insertFreshArgumentSlot base depth)
    (freshAbsoluteIndex base) (fun i=>(insertFreshArgumentSlot_val base depth i).symm) hMap old

/-- Every accepted atomic output is exactly the finite argument
move at its currently asserted full width. The input label and
arity do not change. -/
theorem OmegaStandard.fresh_mapped_atom_read
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega base depth k atom x y sym map output : ℕ}
    (H : OmegaStandard E nums omega)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (freshAbsoluteIndex base i)) map)
    {args : Fin k→Fin (base+depth)}
    (old : TypedRawAtomTape (E:=E) nums x atom sym args)
    (made : RawMappedAtom (rawMem E) atom map x y output) :
    TypedRawAtomTape (E:=E) nums y atom sym (insertFreshArgumentSlot base depth ∘ args) :=
  H.actual_mapped_atom_read_of_index (insertFreshArgumentSlot base depth)
    (freshAbsoluteIndex base) (fun i=>(insertFreshArgumentSlot_val base depth i).symm) hMap old made

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawMappedAtomF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.fresh_mapped_atom_read
