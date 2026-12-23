module
public import JointGroupsSortedWordSignatureExact
public import JointGroupsSortedGlueExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Reader
variable {P : SortedOperationSignature.{u}} {b : Cardinal.{u}}
    (H : SortedSetCode (wordExpansionSig P) b)
variable (marker : P.sorts → CyclicLexeme.{u} → Slot b)

def rawOutputWord (f : P.Sym) (n : ℕ) (x : ∀ i, H.carrier (P.input f i)) :
    CommonSequenceGroup b :=
  sequenceMk (fun m => receiveCyclicWord (marker (P.output f))
    (fun j k => (H.operate (multiplyWordOp f n m j k) x).val))

def rawCandidateWord (s : P.sorts) (x : H.carrier s) : CommonSequenceGroup b :=
  sequenceMk (fun m => receiveCyclicWord (marker s)
    (fun j k => (H.operate (pointWordOp s m j k) (fun _ => x)).val))

def clippedOutputWord (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ) : CommonSequenceGroup b :=
  if hx : ∀ i, (g i).1 ∈ H.carrier (P.input f i) then
    let z := rawOutputWord H marker f n (fun i => ⟨(g i).1,hx i⟩)
    if ∀ i, ((g i).2 : ℤ) • z = 0 then z else 0
  else 0

theorem clippedOutputWord_killed (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ)
    (i : Fin (P.arity f)) :
    ((g i).2 : ℤ) • clippedOutputWord H marker f n g = 0 := by
  unfold clippedOutputWord
  split_ifs with hn
  · let z := rawOutputWord H marker f n (fun i => ⟨(g i).1,hn i⟩)
    change ((g i).2 : ℤ) • (if ∀ j, ((g j).2 : ℤ) • z = 0 then z else 0) = 0
    split_ifs with h
    · exact h i
    · exact smul_zero _
  · exact smul_zero _

theorem clippedOutputWord_true (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ)
    (hx : ∀ i, (g i).1 ∈ H.carrier (P.input f i))
    (hz : ∀ i, ((g i).2 : ℤ) • rawOutputWord H marker f n (fun i => ⟨(g i).1,hx i⟩) = 0) :
    clippedOutputWord H marker f n g = rawOutputWord H marker f n (fun i => ⟨(g i).1,hx i⟩) := by
  unfold clippedOutputWord
  rw [dite_eq_left hx]
  exact ite_eq_left hz

def wordBankForm (f : P.Sym) (n : ℕ) :
    MultilinearMap ℤ (fun _ : Fin (P.arity f) => CyclicUniformBank b) (CommonSequenceGroup b) :=
  (finite_multicyclic_extend (P.arity f) (fun _ => Slot b × ℕ) (fun _ => Prod.snd)
    (clippedOutputWord H marker f n) (clippedOutputWord_killed H marker f n)).choose

theorem wordBankForm_generator (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ) :
    wordBankForm H marker f n (multicyclicGenerator (fun _ => Prod.snd) g) =
      clippedOutputWord H marker f n g :=
  (finite_multicyclic_extend (P.arity f) (fun _ => Slot b × ℕ) (fun _ => Prod.snd)
    (clippedOutputWord H marker f n) (clippedOutputWord_killed H marker f n)).choose_spec g

def wordTargetOperation (f : P.Sym) :
    MultilinearMap ℤ (fun _ : Fin (P.arity f) => CommonSequenceGroup b) (CommonSequenceGroup b) :=
  stageCommonReceiver (P:=P) (sequenceQuotient_diagonal_retract (CyclicUniformBank b)).choose
    (wordBankForm H marker) f
end Reader

#print axioms wordBankForm_generator
end
end IU.Root.Ch17.JointGroups
