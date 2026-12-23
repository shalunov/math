module
public import JointGroupsSortedWordHostExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Received
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (A : SortedAddCode P a)
local instance wordReadAddGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {S : ∀ s, AdditiveStages (A.carrier s).verts}
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)
variable (H : SortedSetCode (wordExpansionSig P) b)
variable (e : ∀ s : P.sorts, SortedWordLetter A Q s ↪ H.carrier s)

def wordReadBasis (s : P.sorts) : StageCyclicLetter (Q s) ↪ Slot b :=
  ⟨fun x => (e s (.inl x)).val,fun _ _ h => Sum.inl_injective ((e s).injective (Subtype.ext h))⟩

abbrev wordReadMarkers (s : P.sorts) (c : CyclicLexeme.{u}) : Slot b :=
  wordReadBasis A Q H e s (.inr c)

abbrev wordReadStages (s : P.sorts) (n : ℕ) :
    (S s).level n →+ CyclicUniformBank b :=
  namedStageReindex (Q s) (wordReadBasis A Q H e s) n

abbrev wordReadEmbed (s : P.sorts) :
    (A.carrier s).verts →ₗ[ℤ] CommonSequenceGroup b :=
  commonName A S (wordReadStages A Q H e) s

abbrev WordReceipt : Prop :=
  ∀ f x, H.operate f (fun i => e ((wordExpansionSig P).input f i) (x i)) =
        e ((wordExpansionSig P).output f) (wordGuestOperation A Q f x)

abbrev WordOpReceipt : Prop :=
  ∀ (f : P.Sym) (n m j : ℕ) (k : Fin 3) (x : ∀ i, SortedWordLetter A Q (P.input f i)),
    H.operate (multiplyWordOp f n m j k) (fun i => e (P.input f i) (x i)) =
      e (P.output f) (wordGuestOperation A Q (multiplyWordOp f n m j k) x)

theorem WordReceipt.multi (h : WordReceipt A Q H e) : WordOpReceipt A Q H e :=
  fun f n m j k x => h (multiplyWordOp f n m j k) x

theorem rawCandidateWord_matches (he : WordReceipt A Q H e) (s : P.sorts) (x : (A.carrier s).verts) :
    rawCandidateWord H (wordReadMarkers A Q H e) s (e s (.inr x)) = wordReadEmbed A Q H e s x := by
  apply sequence_read_cyclic_words (Q s) (wordReadBasis A Q H e s) x
  intro m j k
  have h := he (pointWordOp s m j k) (fun _ => .inr x)
  rw [wordGuestOperation_point] at h
  exact congrArg Subtype.val h

theorem rawOutputWord_matches (he : WordOpReceipt A Q H e) (f : P.Sym) (n : ℕ)
    (v : ∀ i, (Q (P.input f i)).I n) :
    rawOutputWord H (wordReadMarkers A Q H e) f n
      (fun i => e (P.input f i) (.inl (.inl ⟨n,v i⟩))) =
      wordReadEmbed A Q H e (P.output f)
        (A.operate f (fun i => ((Q (P.input f i)).gen n (v i)).val)) := by
  apply sequence_read_cyclic_words (Q (P.output f)) (wordReadBasis A Q H e (P.output f)) _
  intro m j k
  have h := he f n m j k (sortGenWord A Q f n v)
  rw [wordGuestOperation_mult] at h
  exact congrArg Subtype.val h

theorem honestOutput_killed (f : P.Sym) (n : ℕ)
    (v : ∀ i, (Q (P.input f i)).I n) (i : Fin (P.arity f)) :
    ((Q (P.input f i)).ord n (v i) : ℤ) •
      wordReadEmbed A Q H e (P.output f)
        (A.operate f (fun j => ((Q (P.input f j)).gen n (v j)).val)) = 0 := by
  let z (j : Fin (P.arity f)) := ((Q (P.input f j)).gen n (v j)).val
  let N : ℤ := (Q (P.input f i)).ord n (v i)
  have hz : N • z i = 0 := congrArg Subtype.val ((Q (P.input f i)).gen_killed n (v i))
  have h0 := (A.operate f).map_update_smul z i N (z i)
  rw [hz,(A.operate f).map_update_zero,Function.update_eq_self] at h0
  change N • wordReadEmbed A Q H e (P.output f) (A.operate f z) = 0
  rw [← map_zsmul,h0.symm,map_zero]

theorem wordBankForm_matches (he : WordOpReceipt A Q H e) (f : P.Sym) (n : ℕ)
    (v : ∀ i, (Q (P.input f i)).I n) :
    wordBankForm H (wordReadMarkers A Q H e) f n
      (fun i => wordReadStages A Q H e (P.input f i) n ((Q (P.input f i)).gen n (v i))) =
      wordReadEmbed A Q H e (P.output f) (A.operate f (fun i => ((Q (P.input f i)).gen n (v i)).val)) := by
  let g (i : Fin (P.arity f)) : Slot b × ℕ :=
    ((e (P.input f i) (.inl (.inl ⟨n,v i⟩))).val,(Q (P.input f i)).ord n (v i))
  have hGen : (fun i => wordReadStages A Q H e (P.input f i) n ((Q (P.input f i)).gen n (v i))) =
      multicyclicGenerator (fun _ => Prod.snd) g := by
    funext i
    rw [namedStageReindex_on_gen]
    unfold multicyclicGenerator
    exact directSumOf_decidableEq_independent (fun x : Slot b × ℕ => IntCyclic x.2) _ _ _ _
  rw [hGen,wordBankForm_generator]
  have hx (i : Fin (P.arity f)) : (g i).1 ∈ H.carrier (P.input f i) :=
    (e (P.input f i) (.inl (.inl ⟨n,v i⟩))).property
  have hRead : rawOutputWord H (wordReadMarkers A Q H e) f n (fun i => ⟨(g i).1,hx i⟩) = _ :=
    rawOutputWord_matches A Q H e he f n v
  have hz : ∀ i, ((g i).2 : ℤ) • rawOutputWord H (wordReadMarkers A Q H e) f n
      (fun i => ⟨(g i).1,hx i⟩) = 0 := by
    rw [hRead]
    exact honestOutput_killed A Q H e f n v
  exact (clippedOutputWord_true H (wordReadMarkers A Q H e) f n g hx hz).trans hRead

theorem wordReadEmbed_pure (s : P.sorts) : PureAddEmbedding (wordReadEmbed A Q H e s).toAddMonoidHom := by
  choose r hr using namedStageReindex_splits (Q s) (wordReadBasis A Q H e s)
  exact (S s).seqEmbedding_pure (wordReadStages A Q H e s) r hr

theorem wordTargetOperation_matches (he : WordOpReceipt A Q H e) (f : P.Sym)
    (x : ∀ i, (A.carrier (P.input f i)).verts) :
    wordTargetOperation H (wordReadMarkers A Q H e) f (fun i => wordReadEmbed A Q H e (P.input f i) (x i)) =
      wordReadEmbed A Q H e (P.output f) (A.operate f x) := by
  let L := CyclicUniformBank b
  let R := (sequenceQuotient_diagonal_retract L).choose
  let y (i : Fin (P.arity f)) := (S (P.input f i)).threadValue (wordReadStages A Q H e (P.input f i)) (x i)
  let c := wordReadEmbed A Q H e (P.output f) (A.operate f x)
  change R (sequenceMultilinear (wordBankForm H (wordReadMarkers A Q H e) f) (fun i => sequenceMk (y i))) = c
  rw [sequenceMultilinear_on]
  suffices h : sequenceMk (fun k => wordBankForm H (wordReadMarkers A Q H e) f k (fun i => y i k)) =
      sequenceDiagonal (CommonSequenceGroup b) c by
    rw [h]
    exact (sequenceQuotient_diagonal_retract L).choose_spec c
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := stage_tuple_eventual (fun i => S (P.input f i)) x
  refine ⟨N,fun k hk => ?_⟩
  let z (i : Fin (P.arity f)) : (S (P.input f i)).level k := ⟨x i,hN k hk i⟩
  have hz : (fun i => y i k) = fun i => wordReadStages A Q H e (P.input f i) k (z i) := funext fun i =>
    (S (P.input f i)).threadValue_in _ (x i) k (hN k hk i)
  change wordBankForm H (wordReadMarkers A Q H e) f k (fun i => y i k) = c
  rw [hz]
  exact sorted_receiver_stage A S Q (wordReadStages A Q H e) _ (wordBankForm_matches A Q H e he f k) z
end Received

#print axioms wordTargetOperation_matches
#print axioms rawCandidateWord_matches
end
end IU.Root.Ch17.JointGroups
