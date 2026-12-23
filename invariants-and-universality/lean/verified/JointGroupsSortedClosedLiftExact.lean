module
public import JointGroupsSortedBinaryLiftExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev WordDigits := ℕ × ℕ × ℕ × Fin 3
def wordDigitNumber : WordDigits ↪ ℕ :=
  ⟨(exists_injective_nat WordDigits).choose,(exists_injective_nat WordDigits).choose_spec⟩

def wordDigitOf (t : ℕ) : WordDigits := Function.invFun wordDigitNumber t

theorem wordDigit_of_number (w : WordDigits) : wordDigitOf (wordDigitNumber w) = w :=
  Function.leftInverse_invFun wordDigitNumber.injective w

section Copies
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (A : SortedAddCode P a)
local instance wordCopiesGuestGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {S : ∀ s, AdditiveStages (A.carrier s).verts}
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)

def copyGuestRawOp (f : (countableSignatureCopies P).Sym) :
    (∀ i, SortedWordLetter A Q (P.input f.1 i)) → SortedWordLetter A Q (P.output f.1) :=
  wordGuestOperation A Q (.inl (f.1,wordDigitOf f.2))

def copyWordGuest (ha : ℵ₀ ≤ a) : SortedSetCode (countableSignatureCopies P) a :=
  normalizedSortedSet (fun s => SortedWordLetter (P:=P) A Q s)
    (fun _ => ⟨.inl (.inr cyclicEnd)⟩) (sortedWordLetter_card A Q ha) (copyGuestRawOp A Q)

variable (H : SortedSetCode (countableSignatureCopies P) b)

def wordCopyReceiver : SortedSetCode (wordExpansionSig P) b :=
  ⟨H.carrier,H.nonempty,fun f => match f with
  | .inl (f,d) => fun x => H.operate (f,wordDigitNumber d) x
  | .inr _ => fun x => x (show Fin 1 from 0)⟩

theorem copyWordGuest_reads (ha : ℵ₀ ≤ a) (h : SortedSetReceives (copyWordGuest A Q ha) H) :
    ∃ e : ∀ s, SortedWordLetter A Q s ↪ (wordCopyReceiver H).carrier s,
      WordOpReceipt A Q (wordCopyReceiver H) e := by
  obtain ⟨e,he⟩ := normalizedSortedSet_read (S:=countableSignatureCopies P) (fun s => SortedWordLetter (P:=P) A Q s)
    (fun _ => ⟨.inl (.inr cyclicEnd)⟩) (sortedWordLetter_card A Q ha) (copyGuestRawOp A Q) H h
  refine ⟨e,fun f n m j k x => ?_⟩
  have hl := he (f,wordDigitNumber (n,m,j,k)) x
  change H.operate (f,wordDigitNumber (n,m,j,k)) (fun i => e (P.input f i) (x i)) =
    e (P.output f) (wordGuestOperation A Q (.inl (f,wordDigitOf (wordDigitNumber (n,m,j,k)))) x) at hl
  rw [wordDigit_of_number] at hl
  exact hl
end Copies

def countablyClosedWordHost {P : SortedOperationSignature.{u}} {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (hpow : b ^ ℵ₀ = b) (H : SortedSetCode (wordExpansionSig P) b)
    (marker : P.sorts → CyclicLexeme.{u} → Slot b) : SortedAddCode P b :=
  normalizedSortedAdd (fun _ => CommonSequenceGroup b) (fun _ => (wordBig_bound hb).trans_eq hpow)
    (wordTargetOperation H marker)

theorem countablyClosedWordHost_receives {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode P a)
    (S : letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
      ∀ s, AdditiveStages (A.carrier s).verts)
    (Q : letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
      ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)
    (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) (H : SortedSetCode (wordExpansionSig P) b)
    (e : ∀ s, SortedWordLetter A Q s ↪ H.carrier s) (he : WordOpReceipt A Q H e) :
    SortedPureReceives A (countablyClosedWordHost hb hpow H (wordReadMarkers A Q H e)) :=
  into_normalizedSortedAdd A _ _ _ (wordReadEmbed A Q H e)
    (wordReadEmbed_pure A Q H e) (wordTargetOperation_matches A Q H e he)

theorem wordLabelGuesses_card {P : SortedOperationSignature.{u}} [Countable P.sorts]
    {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) :
    Cardinal.mk (P.sorts → CyclicLexeme.{u} → Slot b) ≤ b := by
  let e : (P.sorts → CyclicLexeme.{u} → Slot b) ≃ ((P.sorts × CyclicLexeme.{u}) → Slot b) :=
    ⟨fun f x => f x.1 x.2,fun f s c => f (s,c),fun _ => rfl,fun f => funext (fun ⟨s,c⟩ => rfl)⟩
  rw [Cardinal.mk_congr e,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hb)) Cardinal.mk_le_aleph0).trans_eq hpow

theorem sorted_pure_cover_of_set_countablyClosed {P : SortedOperationSignature.{u}}
    [Countable P.sorts] [Countable P.Sym] {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hpow : b ^ ℵ₀ = b) (q : Cardinal.{u}) : SortedSetCover P a b q → SortedPureCover P a b q := by
  obtain hE | hN := isEmpty_or_nonempty P.sorts
  · exact cofinalAt_of_coding (fun (A : SortedAddCode P a) => A.forget)
      (fun _ => emptySortedAddCode P b) (fun A _ _ => emptySortedAddCode_receives A) q
  · intro h
    have hc := sorted_countable_duplication ha hpow q h
    let hb := ha.trans hab
    let host (H : SortedSetCode (countableSignatureCopies P) b) (marker : P.sorts → CyclicLexeme.{u} → Slot b) :=
      countablyClosedWordHost hb hpow (wordCopyReceiver H) marker
    apply cofinalAt_of_coding (fun A => copyWordGuest A (sortedPresentation A ha) ha)
      (fun H => poolSortedPureHost (host H) hb (wordLabelGuesses_card hb hpow)) _ q hc
    intro A H hr
    let Q := sortedPresentation A ha
    obtain ⟨e,he⟩ := copyWordGuest_reads A Q H ha hr
    exact (poolSortedPureHost_receives (host H) hb _ (wordReadMarkers A Q (wordCopyReceiver H) e)).comp
      (countablyClosedWordHost_receives A (sortedStages A ha) Q hb hpow (wordCopyReceiver H) e he)

#print axioms sorted_pure_cover_of_set_countablyClosed
end
end IU.Root.Ch17.JointGroups
