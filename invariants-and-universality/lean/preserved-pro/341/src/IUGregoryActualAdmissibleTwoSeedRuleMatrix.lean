import IUGregoryActualAdmissibleConjunctionInference
import IUGregoryActualAdmissibleBinderInference
import IUGregoryActualAdmissibleSeedAxiomInference
import IUGregoryActualAdmissibleAtomicClashMatrices
import Mathlib.Tactic.FinCases

open Function
universe ruleD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

/-- Separate the base axiom and target axiom checks so that later
support projection restricts only the selected target. The final three
slots are the actual judgment, rule evidence and physical children. -/
def rawAdmissibleTwoSeedLeadF (base : DeltaFormula 5) : List (DeltaFormula 17) :=
  let atom := (rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).relabelSlots
    (![0,1,2,3,5,6,14,15] : Fin 8→Fin 17)
  [
    rawSignedStructuralRuleF 5 6 14 15 16,
    rawNamedNegationRuleF false 0 2 5 6 14 15 16,
    rawNamedNegationRuleF true 0 2 5 6 14 15 16,
    rawNamedConjunctionProofRuleF false 0 4 5 6 14 15 16,
    rawNamedConjunctionProofRuleF true 0 4 5 6 14 15 16,
    rawNamedBinderProofRuleF false 0 3 5 6 7 14 15 16,
    rawNamedBinderProofRuleF true 0 3 5 6 7 14 15 16,
    atom,
    rawAdmittedSeedClashF base 8 9 6 10 14 15
  ]

def rawAdmissibleTwoSeedRuleF (base target : DeltaFormula 5) : DeltaFormula 17 :=
  (rawAdmissibleTwoSeedLeadF base).foldr bOr (rawAdmittedSeedClashF target 11 12 6 13 14 15)

end DeltaFormula
namespace AdmissibleHenkin

/-- The two original inputs are evaluated on one valuation of names.
Their kept assignments may have different finite widths. -/
def NamedTwoSeedHolds {D : Type ruleD} (I : RelationTape D) {n m : ℕ}
    (Γ : Set (Formula n)) (Target : Set (Formula m))
    (base : Fin n→ℕ) (typed : Fin m→ℕ) (names : ℕ→D) : Prop :=
  theoryRealizes Γ I (names ∘ base) ∧ theoryRealizes Target I (names ∘ typed)

theorem namedTwoSeedHolds_transfer
    {D : Type ruleD} (I : RelationTape D) {n m : ℕ}
    (Γ : Set (Formula n)) (Target : Set (Formula m))
    {base : Fin n→ℕ} {typed : Fin m→ℕ} {names new : ℕ→D}
    (hb : ∀ i,names (base i)=new (base i)) (ht : ∀ i,names (typed i)=new (typed i))
    (h : NamedTwoSeedHolds I Γ Target base typed names) :
    NamedTwoSeedHolds I Γ Target base typed new := by
  unfold NamedTwoSeedHolds at h ⊢
  have b : names ∘ base=new ∘ base := funext hb
  have t : names ∘ typed=new ∘ typed := funext ht
  exact ⟨b ▸ h.1,t ▸ h.2⟩

/-- Soundness of the exact complete local matrix on an arbitrary
provisional carrier. Proof children are valid under every valuation
of the names extending the actual two seeds, so the positive binder
may pass to a genuine fresh-name valuation. This does not assert
existence of a bounded proof from semantic inconsistency. -/
theorem rawAdmissibleTwoSeedRuleF_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n m : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    {Γ : Set (Formula n)} {Target : Set (Formula m)}
    (A : ActualOriginalAdmittedTheory.{ruleD} (E:=E) nums B n Γ)
    (T : ActualOriginalAdmittedTheory.{ruleD} (E:=E) nums B m Target)
    {D : Type ruleD} (I : RelationTape D) (base : Fin n→ℕ) (typed : Fin m→ℕ)
    {yes no fixed baseArgs targetArgs baseGraph targetGraph ctx evidence children : ℕ} (hSign : yes≠no)
    (baseIn : ∀ i,rawMem E (nums (base i)) fixed)
    (targetIn : ∀ i,rawMem E (nums (typed i)) fixed)
    (basePair : ModelsSetPair (rawMem E) baseArgs (nums n) baseGraph)
    (targetPair : ModelsSetPair (rawMem E) targetArgs (nums m) targetGraph)
    (baseTable : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val)
      (fun i=>nums (base i)) baseGraph)
    (targetTable : ModelsIndexGraph (rawMem E) (fun i : Fin m=>nums i.val)
      (fun i=>nums (typed i)) targetGraph)
    (verified : (DeltaFormula.rawAdmissibleTwoSeedRuleF A.q T.q).realize (rawMem E)
      ![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs,T.param,nums m,targetArgs,
        ctx,evidence,children])
    (hChildren : ∀ k,rawMem E k children→∃ j e c,RawProofNode (rawMem E) k j e c ∧
      ∀ names,NamedTwoSeedHolds I Γ Target base typed names →
        RawSignedContextCloses (rawMem E) yes no
          (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) j) :
    ∀ names,NamedTwoSeedHolds I Γ Target base typed names →
      RawSignedContextCloses (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx := by
  let R := rawMem E
  let v : Fin 17→ℕ :=
    ![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs,T.param,nums m,targetArgs,
      ctx,evidence,children]
  have atAtomic : v ∘ (![0,1,2,3,5,6,14,15] : Fin 8→Fin 17)=
      (![omega,nums 0,nums 1,nums 2,yes,no,ctx,evidence] : Fin 8→ℕ) := by
    funext i
    fin_cases i <;> rfl
  change (DeltaFormula.rawAdmissibleTwoSeedRuleF A.q T.q).realize R v at verified
  simp only [DeltaFormula.rawAdmissibleTwoSeedRuleF,DeltaFormula.rawAdmissibleTwoSeedLeadF,List.foldr,DeltaFormula.realize_bOr,
    DeltaFormula.realize_rawSignedStructuralRuleF,DeltaFormula.realize_rawNamedNegationRuleF,
    DeltaFormula.realize_rawNamedConjunctionProofRuleF,DeltaFormula.realize_rawNamedBinderProofRuleF,
    DeltaFormula.realize_relabelSlots,DeltaFormula.realize_rawAdmittedSeedClashF,atAtomic] at verified
  have keep (names changed : ℕ→D)
      (onFixed : ∀ a,R (nums a) fixed→names a=changed a)
      (seeds : NamedTwoSeedHolds I Γ Target base typed names) :
      NamedTwoSeedHolds I Γ Target base typed changed :=
    namedTwoSeedHolds_transfer I Γ Target
      (fun i=>onFixed (base i) (baseIn i)) (fun i=>onFixed (typed i) (targetIn i)) seeds
  intro names seeds
  have childAt (k : ℕ) (hk : R k children) : ∃ j e c,RawProofNode R k j e c ∧
      RawSignedContextCloses R yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) j := by
    obtain ⟨j,e,c,shape,closed⟩ := hChildren k hk
    exact ⟨j,e,c,shape,closed names seeds⟩
  rcases verified with str | negN | negP | allN | allP | exN | exP | atom | old | new
  · exact rawSignedStructuralRule_sound hSign str _ childAt
  · exact rawNamedNegationRule_sound H B wf parser I names hSign false negN childAt
  · exact rawNamedNegationRule_sound H B wf parser I names hSign true negP childAt
  · exact rawNamedConjunctionProofRule_sound H B wf parser pair ext I names hSign false allN childAt
  · exact rawNamedConjunctionProofRule_sound H B wf parser pair ext I names hSign true allP childAt
  · exact rawNamedBinderProofRule_sound H B wf parser ext I _ hSign false keep exN hChildren names seeds
  · exact rawNamedBinderProofRule_sound H B wf parser ext I _ hSign true keep exP hChildren names seeds
  · exact B.rawAtomicClashCertificateF_sound H wf parser ext I names hSign atom
  · exact A.rawAdmittedSeedClash_sound H wf parser tags hn hb hnb I names base hSign
      basePair baseTable seeds.1 old
  · exact T.rawAdmittedSeedClash_sound H wf parser tags hn hb hnb I names typed hSign
      targetPair targetTable seeds.2 new

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawAdmissibleTwoSeedRuleF_sound
