import IUGregoryActualNativeFixedLowerRunSound
import IUGregoryActualAdmissibleTwoSeedCompleteness
import IUGregoryConditionalAdmissibleExpansion

open Set Function
universe coneD

namespace InvariantsUniversality.GregoryFragment

/-- The same physical witness, on the very same finite assignment,
reads the reduct formula in the full arbitrary expanded tape. No
change of carrier, projection of that tape, or separable test. -/
theorem RawBank.fixed_five_consequence_root_read
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n p out cert : ℕ}
    (B : RawBank) (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p)
    (marked : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4))
    (h : (DeltaFormula.rawRunResultF DeltaFormula.fixedLowerRewriteInstructionF).realize
      (rawMem E) ![omega,p,out,cert]) (D : Type coneD) (I : RelationTape D) :
    (TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4)) ∧
      ∀ t : Fin n→D,(B.markedSelectedFormula wf nums n out).realize I t ↔
        (B.markedSelectedFormula wf nums n p).realize (finitePairBaseReduct D I) t := by
  let raw (J : RelationTape D) := addressEqualityTape nums J
  have eq (J : RelationTape D) (v : Fin 2→D) : raw J 2 (nums 0) v ↔ v 0=v 1 :=
    addressEqualityTape_at nums H.nat_injective J 0 v
  have unaddress (J : RelationTape D) : originalAddressTape nums (raw J)=J := by
    funext k l v
    exact propext (addressEqualityTape_at nums H.nat_injective J (l+1) v)
  obtain ⟨newType,newMark,read⟩ :=
    FixedLowerTypedReadback.of_bounded_result H ext parser tags hn hb hnb
      (fixedLower_address_tapes_agree nums H.nat_injective I) (rawWF.apply p) h 0 typed marked
  refine ⟨⟨newType,newMark⟩,?_⟩
  intro t
  have old := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed marked
    (raw (finitePairBaseReduct D I)) (eq _) t
  have new := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb newType newMark (raw I) (eq I) t
  rw [unaddress (finitePairBaseReduct D I)] at old
  rw [unaddress I] at new
  exact new.symm.trans ((read t).trans old)

namespace DeltaFormula

def rawOneMemberF {n : ℕ} (ctx row : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem row ctx).and (bAll ctx fun up z=>.equal z (up row))

theorem realize_rawOneMemberF {D : Type coneD} (R : D→D→Prop)
    {n : ℕ} (ctx row : Fin n) (v : Fin n→D) :
    (rawOneMemberF ctx row).realize R v ↔ ∀ x,R x (v ctx) ↔ x=v row := by
  simp only [rawOneMemberF,DeltaFormula.realize,realize_bAll,Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro ⟨present,onlyRow⟩ x
    exact ⟨onlyRow x,fun e=>e.symm ▸ present⟩
  · exact fun h=>⟨(h _).mpr rfl,fun x=>(h x).mp⟩

end DeltaFormula
namespace AdmissibleHenkin

/-- A physically singleton negative judgment with exactly the
chosen output root at the chosen unchanged name tuple. -/
theorem raw_singleton_negative_context_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega n args graph ctx row packet out yes no : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (hSign : yes≠no)
    {D : Type coneD} (I : RelationTape D) (names : ℕ→D) (t : Fin n→ℕ)
    (one : ∀ x,rawMem E x ctx↔x=row)
    (signed : ModelsSetPair (rawMem E) row no packet)
    (occ : ModelsSetPair (rawMem E) packet out args)
    (paired : ModelsSetPair (rawMem E) args (nums n) graph)
    (reads : ModelsIndexGraph (rawMem E) (fun s : Fin n=>nums s.val) (fun s=>nums (t s)) graph) :
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx ↔
      (B.markedSelectedFormula wf nums n out).realize I (names ∘ t) := by
  classical
  have read := (rawSignedRowHolds_no (value:=B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names)
    hSign signed).trans (not_congr (B.rawNamedOccurrenceValue_of_actual H wf I names t occ paired reads))
  constructor
  · intro closed
    by_contra no
    apply closed
    intro x hx
    obtain rfl := (one x).mp hx
    exact read.mpr no
  · intro truth all
    exact read.mp (all row ((one row).mpr rfl)) truth

/-- The countermodel extraction uses names but the final entailment
does not. A displayed tuple of positive width extends to the same
single valuation of all names; no surjectivity is required. -/
private def extendPositiveTuple {D : Type coneD} {n : ℕ} (t : Fin (n+1)→D) (k : ℕ) : D :=
  if h : k<n+1 then t ⟨k,h⟩ else t 0

theorem positive_tuple_exists_name_extension
    {D : Type coneD} {n : ℕ} (t : Fin (n+1)→D) :
    ∃ names : ℕ→D,names ∘ Fin.val=t := by
  refine ⟨extendPositiveTuple t,?_⟩
  funext i
  simp only [Function.comp_apply,extendPositiveTuple,dif_pos i.isLt]

theorem theoryWithFreshType_realizes_at_tuple {D : Type coneD} {n m : ℕ}
    {I : RelationTape D} {Γ : Set (Formula n)} {S : Set (Formula m)}
    (j : Fin m→Fin (n+1)) (t : Fin (n+1)→D) :
    theoryRealizes (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' S)) I t ↔
      theoryRealizes Γ I (t ∘ Fin.castSucc) ∧ theoryRealizes S I (t ∘ j) := by
  constructor
  · intro h
    exact ⟨fun p hp=>(p.realize_renameSlots I _ _).mp (h _ (Or.inr ⟨p,hp,rfl⟩)),
      fun p hp=>(p.realize_renameSlots I _ _).mp (h _ (Or.inl ⟨p,hp,rfl⟩))⟩
  · rintro ⟨hΓ,hS⟩ _ (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact (p.realize_renameSlots I _ _).mpr (hS p hp)
    · exact (p.realize_renameSlots I _ _).mpr (hΓ p hp)

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.fixed_five_consequence_root_read
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.raw_singleton_negative_context_iff
