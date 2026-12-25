import IUGregoryActualAdmissibleNegationInference
import IUGregoryActualSemanticReadBank
import Mathlib.Tactic.FinCases

open Function
universe seedD

namespace InvariantsUniversality.GregoryFragment
open AdmissibleHenkin

/-- The input leaf records a *negative* occurrence of an admitted
axiom at the fixed input tuple. Both bounded theory witnesses are
stored literally, so checking a leaf does not quantify over the
entire (possibly merely admissibly Σ₁) input theory. -/
def RawAdmittedSeedClash {D : Type seedD} (R : D→D→Prop)
    (Q : D→D→D→Prop) (no args ctx evidence : D) : Prop :=
  ∃ row pair p y z,ModelsSetPair R evidence row pair ∧ ModelsSetPair R pair y z ∧
    R row ctx ∧ ∃ packet,ModelsSetPair R row no packet ∧
      ModelsSetPair R packet p args ∧ Q p y z

namespace DeltaFormula

def rawAdmittedSeedPacketF {n : ℕ} (q : DeltaFormula 5)
    (param width args packet y z : Fin n) : DeltaFormula n :=
  bindActualPair packet fun up formula actual =>
    (DeltaFormula.equal actual (up args)).and
      (q.relabelSlots ![up param,up width,formula,up y,up z])

private theorem realize_rawAdmittedSeedPacketF {D : Type seedD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width args packet y z : Fin n) (v : Fin n→D) :
    (rawAdmittedSeedPacketF q param width args packet y z).realize R v ↔
      ∃ p,ModelsSetPair R (v packet) p (v args) ∧
        q.realize R ![v param,v width,p,v y,v z] := by
  unfold rawAdmittedSeedPacketF
  have read : (bindActualPair packet (fun up formula actual =>
      (DeltaFormula.equal actual (up args)).and (q.relabelSlots ![up param,up width,formula,up y,up z]))).realize R v ↔
      ∃ p a,ModelsSetPair R (v packet) p a ∧ a=v args ∧ q.realize R ![v param,v width,p,v y,v z] := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s p t a
    rw [DeltaFormula.realize,realize_relabelSlots]
    have writes : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) p) t) a ∘
        (![(fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) param,
          (fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) width,
          (Fin.last (n+1)).castSucc.castSucc,
          (fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) y,
          (fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) z] : Fin 5→Fin (n+4)) =
        ![v param,v width,p,v y,v z] := by
      funext i
      fin_cases i <;> simp [Function.comp_apply]
    rw [writes]
    simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨p,a,h,rfl,ok⟩
    exact ⟨p,h,ok⟩
  · rintro ⟨p,h,ok⟩
    exact ⟨p,v args,h,rfl,ok⟩

def rawAdmittedSeedRowF {n : ℕ} (q : DeltaFormula 5)
    (param width no args row y z : Fin n) : DeltaFormula n :=
  bindActualPair row fun up sign packet =>
    (DeltaFormula.equal sign (up no)).and
      (rawAdmittedSeedPacketF q (up param) (up width) (up args) packet (up y) (up z))

private theorem realize_rawAdmittedSeedRowF {D : Type seedD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args row y z : Fin n) (v : Fin n→D) :
    (rawAdmittedSeedRowF q param width no args row y z).realize R v ↔
      ∃ packet p,ModelsSetPair R (v row) (v no) packet ∧ ModelsSetPair R packet p (v args) ∧
        q.realize R ![v param,v width,p,v y,v z] := by
  unfold rawAdmittedSeedRowF
  have read : (bindActualPair row (fun up sign packet =>
      (DeltaFormula.equal sign (up no)).and
        (rawAdmittedSeedPacketF q (up param) (up width) (up args) packet (up y) (up z)))).realize R v ↔
      ∃ sign packet,ModelsSetPair R (v row) sign packet ∧ sign=v no ∧
        ∃ p,ModelsSetPair R packet p (v args) ∧ q.realize R ![v param,v width,p,v y,v z] := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s sign t packet
    simp only [DeltaFormula.realize,realize_rawAdmittedSeedPacketF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨sign,packet,h,rfl,p,hP,ok⟩
    exact ⟨packet,p,h,hP,ok⟩
  · rintro ⟨packet,p,h,hP,ok⟩
    exact ⟨v no,packet,h,rfl,p,hP,ok⟩

def rawAdmittedSeedClashCoreF {n : ℕ} (q : DeltaFormula 5)
    (param width no args ctx row pair : Fin n) : DeltaFormula n :=
  bindActualPair pair fun up y z =>
    (DeltaFormula.mem (up row) (up ctx)).and
      (rawAdmittedSeedRowF q (up param) (up width) (up no) (up args) (up row) y z)

private theorem realize_rawAdmittedSeedClashCoreF {D : Type seedD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args ctx row pair : Fin n) (v : Fin n→D) :
    (rawAdmittedSeedClashCoreF q param width no args ctx row pair).realize R v ↔
      ∃ y z,ModelsSetPair R (v pair) y z ∧ R (v row) (v ctx) ∧
        ∃ packet p,ModelsSetPair R (v row) (v no) packet ∧ ModelsSetPair R packet p (v args) ∧
          q.realize R ![v param,v width,p,y,z] := by
  unfold rawAdmittedSeedClashCoreF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s y t z
  simp only [DeltaFormula.realize,realize_rawAdmittedSeedRowF,Fin.snoc_castSucc,Fin.snoc_last]

def rawAdmittedSeedClashF {n : ℕ} (q : DeltaFormula 5)
    (param width no args ctx evidence : Fin n) : DeltaFormula n :=
  bindActualPair evidence fun up row pair =>
    rawAdmittedSeedClashCoreF q (up param) (up width) (up no) (up args) (up ctx) row pair

theorem realize_rawAdmittedSeedClashF {D : Type seedD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args ctx evidence : Fin n) (v : Fin n→D) :
    (rawAdmittedSeedClashF q param width no args ctx evidence).realize R v ↔
      RawAdmittedSeedClash R (fun p y z=>q.realize R ![v param,v width,p,y,z])
        (v no) (v args) (v ctx) (v evidence) := by
  unfold rawAdmittedSeedClashF
  have read : (bindActualPair evidence (fun up row pair =>
      rawAdmittedSeedClashCoreF q (up param) (up width) (up no) (up args) (up ctx) row pair)).realize R v ↔
      ∃ row pair,ModelsSetPair R (v evidence) row pair ∧
        ∃ y z,ModelsSetPair R pair y z ∧ R row (v ctx) ∧
          ∃ packet p,ModelsSetPair R row (v no) packet ∧ ModelsSetPair R packet p (v args) ∧
            q.realize R ![v param,v width,p,y,z] := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s row t pair
    simp only [realize_rawAdmittedSeedClashCoreF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨row,pair,hEdge,y,z,hW,hRow,packet,p,hTag,hP,hQ⟩
    exact ⟨row,pair,p,y,z,hEdge,hW,hRow,packet,hTag,hP,hQ⟩
  · rintro ⟨row,pair,p,y,z,hEdge,hW,hRow,packet,hTag,hP,hQ⟩
    exact ⟨row,pair,hEdge,y,z,hW,hRow,packet,p,hTag,hP,hQ⟩

end DeltaFormula
namespace ActualOriginalAdmittedTheory

/-- The leaf is contradictory in every real model of the actual
admitted input at its fixed tuple, with no requirement that its
carrier be countable or exhausted by the chosen names. -/
theorem rawAdmittedSeedClash_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ}
    {Γ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{seedD} (E:=E) nums B n Γ)
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {D : Type seedD} (I : RelationTape D) (names : ℕ→D) (t : Fin n→ℕ)
    {args graph yes no ctx evidence : ℕ} (hSign : yes≠no)
    (hArgs : ModelsSetPair (rawMem E) args (nums n) graph)
    (hGraph : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val)
      (fun i=>nums (t i)) graph)
    (seed : theoryRealizes Γ I (names ∘ t))
    (leaf : RawAdmittedSeedClash (rawMem E)
      (fun p y z=>A.q.realize (rawMem E) ![A.param,nums n,p,y,z]) no args ctx evidence) :
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx := by
  intro all
  obtain ⟨row,_,p,y,z,_,_,hRow,packet,hTag,hP,hCheck⟩ := leaf
  let raw := addressEqualityTape nums I
  have idReads : ∀ v : Fin 2→D,raw 2 (nums 0) v ↔ v 0=v 1 :=
    fun v=>addressEqualityTape_at nums H.nat_injective I 0 v
  have original : originalAddressTape nums raw=I := by
    funext k l v
    exact propext (addressEqualityTape_at nums H.nat_injective I (l+1) v)
  have hSeed := A.semantic D raw idReads (names ∘ t)
  rw [original] at hSeed
  obtain ⟨typed,mark⟩ := A.typedMarked p y z hCheck
  have same := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb
    typed mark raw idReads (names ∘ t)
  rw [original] at same
  have pTrue := same.mp ((hSeed.mp seed) p y z hCheck)
  have actual := (B.rawNamedOccurrenceValue_of_actual H wf I names t hP hArgs hGraph).mpr pTrue
  exact (rawSignedRowHolds_no hSign hTag).mp (all row hRow) actual

end ActualOriginalAdmittedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawAdmittedSeedClashF
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.rawAdmittedSeedClash_sound
