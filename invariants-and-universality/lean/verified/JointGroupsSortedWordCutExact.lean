module
public import JointGroupsSortedWordReceiptExact
public import JointGroupsSortedAddNormalizeExact
public import JointGroupsFixedColorBaseExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Decoded
variable {P : SortedOperationSignature.{u}} {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
variable (H : SortedSetCode (wordExpansionSig P) b)
variable (marker : P.sorts → CyclicLexeme.{u} → Slot b)

include hb in
theorem wordBig_bound : Cardinal.mk (CommonSequenceGroup b) ≤ b ^ ℵ₀ :=
  sequenceQuotient_card (common_bank_card hb)

def wordBigHost : SortedAddCode P (b ^ ℵ₀) :=
  normalizedSortedAdd (fun _ => CommonSequenceGroup b) (fun _ => wordBig_bound hb)
    (wordTargetOperation H marker)

def wordCandidateTag (s : P.sorts) (x : H.carrier s) : RawSortedPoint (wordBigHost hb H marker) :=
  letI : AddCommGroup (normalAnyAb (wordBig_bound hb)).verts := (normalAnyAb _).agroup
  ⟨s,normLinear (wordBig_bound hb) (rawCandidateWord H marker s x)⟩

def wordCandidateSet : Set (RawSortedPoint (wordBigHost hb H marker)) :=
  Set.range (fun x : SortedGuestName H => wordCandidateTag hb H marker x.1 x.2)

theorem wordCandidateSet_card [Countable P.sorts] : Cardinal.mk (wordCandidateSet hb H marker) ≤ b := by
  have hS : Cardinal.mk P.sorts ≤ b := Cardinal.mk_le_aleph0.trans hb
  let e (x : SortedGuestName H) := (toOrdinalSlots hS x.1,x.2.val)
  have he : Function.Injective e := by
    intro x y h
    obtain ⟨s,x⟩ := x
    obtain ⟨t,y⟩ := y
    have hst := (toOrdinalSlots hS).injective (congrArg Prod.fst h)
    change s = t at hst
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext (congrArg Prod.snd h))
  exact Cardinal.mk_range_le.trans ((Cardinal.mk_le_of_injective he).trans
    (slot_card_pair hb (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le))

def wordCutHost [Countable P.sorts] [Countable P.Sym] [Nonempty P.sorts] : SortedAddCode P b :=
  let t := Classical.choice (inferInstance : Nonempty P.sorts)
  letI := ((wordBigHost hb H marker).carrier t).agroup
  normalizedGeneratedCode hb (wordBigHost hb H marker) ⟨t,0⟩
    (wordCandidateSet hb H marker) (wordCandidateSet_card hb H marker)

end Decoded

section Soundness
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (A : SortedAddCode P a)
local instance wordCutGuestAddGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {S : ∀ s, AdditiveStages (A.carrier s).verts}
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)
variable (hb : ℵ₀ ≤ b) (H : SortedSetCode (wordExpansionSig P) b)
variable (e : ∀ s : P.sorts, SortedWordLetter A Q s ↪ H.carrier s)

theorem wordBigHost_receives (he : WordOpReceipt A Q H e) :
    SortedPureReceives A (wordBigHost hb H (wordReadMarkers A Q H e)) :=
  into_normalizedSortedAdd A (fun _ => CommonSequenceGroup b) (fun _ => wordBig_bound hb)
    (wordTargetOperation H (wordReadMarkers A Q H e)) (wordReadEmbed A Q H e)
    (wordReadEmbed_pure A Q H e) (wordTargetOperation_matches A Q H e he)

theorem wordCutHost_receives [Countable P.sorts] [Countable P.Sym] [Nonempty P.sorts]
    (he : WordReceipt A Q H e) :
    SortedPureReceives A (wordCutHost hb H (wordReadMarkers A Q H e)) := by
  let marker := wordReadMarkers A Q H e
  let G := wordBigHost hb H marker
  let : ∀ s, AddCommGroup (G.carrier s).verts := fun s => (G.carrier s).agroup
  let : AddCommGroup (normalAnyAb (wordBig_bound hb)).verts := (normalAnyAb _).agroup
  let t := Classical.choice (inferInstance : Nonempty P.sorts)
  let z : RawSortedPoint G := ⟨t,0⟩
  let h (s : P.sorts) := (normLinear (wordBig_bound hb)).toLinearMap.comp (wordReadEmbed A Q H e s)
  have hp (s : P.sorts) : PureAddEmbedding (h s).toAddMonoidHom :=
    (pureAddEmbedding_with_leftInverse (normLinear (wordBig_bound hb)).toLinearMap.toAddMonoidHom
      (normLinear (wordBig_bound hb)).symm.toLinearMap.toAddMonoidHom
      (normLinear (wordBig_bound hb)).symm_apply_apply).comp (wordReadEmbed_pure A Q H e s)
  have hf (f : P.Sym) (x : ∀ i, (A.carrier (P.input f i)).verts) :
      G.operate f (fun i => h (P.input f i) (x i)) = h (P.output f) (A.operate f x) := by
    change normLinear (wordBig_bound hb) (wordTargetOperation H marker f (fun i =>
      (normLinear (wordBig_bound hb)).symm (normLinear (wordBig_bound hb) (wordReadEmbed A Q H e (P.input f i) (x i))))) = _
    simp only [LinearEquiv.symm_apply_apply]
    unfold marker
    rw [wordTargetOperation_matches A Q H e (WordReceipt.multi A Q H e he)]
    rfl
  apply pure_guest_into_generated_code hb G z (wordCandidateSet hb H marker) (wordCandidateSet_card hb H marker)
    A h hp hf
  intro s x
  refine ⟨⟨s,e s (.inr x)⟩,?_⟩
  change ((⟨s,normLinear (wordBig_bound hb) (rawCandidateWord H marker s (e s (.inr x)))⟩ : RawSortedPoint G)) =
    ⟨s,normLinear (wordBig_bound hb) (wordReadEmbed A Q H e s x)⟩
  rw [rawCandidateWord_matches A Q H e he]
end Soundness

#print axioms wordBigHost_receives
#print axioms wordCutHost_receives
end
end IU.Root.Ch17.JointGroups
