import IUGregoryActualAdmissibleNamedAssignmentGraph
import IUGregoryActualFormedMarkedOriginalNotAnd

open Set Function
universe packetD

namespace InvariantsUniversality.GregoryFragment

/-- A literal free-slot assignment packet pairs the physical width
numeral with its actual completed finite graph. -/
def RawNamedArgsPacket {D : Type*} (R : D→D→Prop) (omega args : D) : Prop :=
  ∃ width graph,ModelsSetPair R args width graph ∧ R width omega ∧
    RawNamedAssignmentGraph R width omega graph

/-- Formulas whose free names are unchanged retain the same physical
argument packet, not merely an existentially equivalent snapshot. -/
def RawNamedNegOccurrence {D : Type*} (R : D→D→Prop)
    (omega neg parent body : D) : Prop :=
  ∃ root child args,ModelsSetPair R parent root args ∧ ModelsSetPair R body child args ∧
    ModelsSetPair R root neg child ∧ RawNamedArgsPacket R omega args

namespace DeltaFormula

def rawNamedArgsPacketF {n : ℕ} (omega args : Fin n) : DeltaFormula n :=
  bindActualPair args fun up width graph =>
    (DeltaFormula.mem width (up omega)).and (rawNamedAssignmentGraphF width (up omega) graph)

theorem realize_rawNamedArgsPacketF {D : Type*} (R : D→D→Prop)
    {n : ℕ} (omega args : Fin n) (v : Fin n→D) :
    (rawNamedArgsPacketF omega args).realize R v ↔ RawNamedArgsPacket R (v omega) (v args) := by
  unfold rawNamedArgsPacketF RawNamedArgsPacket
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a width b graph
  simp only [DeltaFormula.realize,realize_rawNamedAssignmentGraphF,Fin.snoc_last,Fin.snoc_castSucc]

def rawNamedNegOccurrenceInnerF {n : ℕ}
    (omega neg root args body : Fin n) : DeltaFormula n :=
  bindActualPair body fun up child childArgs =>
    (DeltaFormula.equal childArgs (up args)).and
      ((actualPair (up root) (up neg) child).and (rawNamedArgsPacketF (up omega) childArgs))

theorem realize_rawNamedNegOccurrenceInnerF {D : Type*} (R : D→D→Prop)
    {n : ℕ} (omega neg root args body : Fin n) (v : Fin n→D) :
    (rawNamedNegOccurrenceInnerF omega neg root args body).realize R v ↔
      ∃ child,ModelsSetPair R (v body) child (v args) ∧
        ModelsSetPair R (v root) (v neg) child ∧ RawNamedArgsPacket R (v omega) (v args) := by
  unfold rawNamedNegOccurrenceInnerF
  have looked : (bindActualPair body (fun up child childArgs=>
      (DeltaFormula.equal childArgs (up args)).and
        ((actualPair (up root) (up neg) child).and (rawNamedArgsPacketF (up omega) childArgs)))).realize R v ↔
      ∃ child a,ModelsSetPair R (v body) child a ∧ a=v args ∧
        ModelsSetPair R (v root) (v neg) child ∧ RawNamedArgsPacket R (v omega) a := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s child t a
    simp only [DeltaFormula.realize,realize_actualPair,realize_rawNamedArgsPacketF,
      Fin.snoc_last,Fin.snoc_castSucc]
  rw [looked]
  constructor
  · rintro ⟨child,a,p,rfl,h,ha⟩
    exact ⟨child,p,h,ha⟩
  · rintro ⟨child,p,h,ha⟩
    exact ⟨child,v args,p,rfl,h,ha⟩

def rawNamedNegOccurrenceF {n : ℕ} (omega neg parent body : Fin n) : DeltaFormula n :=
  bindActualPair parent fun up root args =>
    rawNamedNegOccurrenceInnerF (up omega) (up neg) root args (up body)

theorem realize_rawNamedNegOccurrenceF {D : Type*} (R : D→D→Prop)
    {n : ℕ} (omega neg parent body : Fin n) (v : Fin n→D) :
    (rawNamedNegOccurrenceF omega neg parent body).realize R v ↔
      RawNamedNegOccurrence R (v omega) (v neg) (v parent) (v body) := by
  unfold rawNamedNegOccurrenceF
  have read : (bindActualPair parent (fun up root args =>
      rawNamedNegOccurrenceInnerF (up omega) (up neg) root args (up body))).realize R v ↔
      ∃ root args,ModelsSetPair R (v parent) root args ∧
        ∃ child,ModelsSetPair R (v body) child args ∧
          ModelsSetPair R root (v neg) child ∧ RawNamedArgsPacket R (v omega) args := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s root t args
    simp only [realize_rawNamedNegOccurrenceInnerF,Fin.snoc_last,Fin.snoc_castSucc]
  rw [read]
  constructor
  · rintro ⟨p,a,hp,q,hq,h,ha⟩
    exact ⟨p,q,a,hp,hq,h,ha⟩
  · rintro ⟨p,q,a,hp,hq,h,ha⟩
    exact ⟨p,a,hp,q,hq,h,ha⟩

end DeltaFormula

/-- Read an actual syntax occurrence at the one finite tuple recovered
from its literal assignment packet. Raw formula addresses are read
through the original canonical roster. -/
def RawBank.rawNamedOccurrenceValue
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank) (wf : WellFounded B.Depends)
    {D : Type packetD} (I : RelationTape D) (names : ℕ→D) (packet : ℕ) : Prop :=
  ∃ (n root args graph : ℕ) (t : Fin n→ℕ),
    ModelsSetPair (rawMem E) packet root args ∧
    ModelsSetPair (rawMem E) args (nums n) graph ∧
    ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) graph ∧
    (B.markedSelectedFormula wf nums n root).realize I (names ∘ t)

theorem RawBank.rawNamedOccurrenceValue_of_actual
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    {D : Type packetD} (I : RelationTape D) (names : ℕ→D)
    {n packet root args graph : ℕ} (t : Fin n→ℕ)
    (hPacket : ModelsSetPair (rawMem E) packet root args)
    (hArgs : ModelsSetPair (rawMem E) args (nums n) graph)
    (hGraph : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) graph) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names packet ↔
      (B.markedSelectedFormula wf nums n root).realize I (names ∘ t) := by
  constructor
  · rintro ⟨m,r,a,g,s,hP,hA,hG,truth⟩
    obtain ⟨er,ea⟩ := hP.components_unique hPacket
    subst r
    subst a
    obtain ⟨ew,eg⟩ := hA.components_unique hArgs
    have e : m=n := H.nat_injective ew
    subst m
    subst g
    exact H.namedAssignmentGraph_unique hG hGraph ▸ truth
  · intro h
    exact ⟨n,root,args,graph,t,hPacket,hArgs,hGraph,h⟩

/-- Certified negation is interpreted on exactly the same recovered
tuple, regardless of repetitions among its old names. This lemma
does not infer well-foundedness or parse validity from Boolean data. -/
theorem RawBank.rawNamedNegOccurrence_value
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type packetD} (I : RelationTape D) (names : ℕ→D)
    {parent body : ℕ} (step : RawNamedNegOccurrence (rawMem E) omega (nums 1) parent body) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names parent ↔
      ¬B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names body := by
  obtain ⟨root,child,args,hP,hC,hNeg,width,graph,hArgs,hWidth,hGraph⟩ := step
  obtain ⟨n,rfl⟩ := (H.2.2 width).mp hWidth
  obtain ⟨t,graphRead⟩ := H.rawNamedAssignmentGraph_exact.mp hGraph
  rw [B.rawNamedOccurrenceValue_of_actual H wf I names t hP hArgs graphRead,
    B.rawNamedOccurrenceValue_of_actual H wf I names t hC hArgs graphRead]
  have head := (parser.2 n root).2.1 child hNeg
  have code : B.Codes (root+4) (.neg (B.formulaOfWF wf n (child+4))) :=
    .neg head (B.formulaOfWF_codes wf n (child+4))
  have eq := (B.formulaOfWF_codes wf n (root+4)).read_unique code
  unfold RawBank.markedSelectedFormula
  rw [eq]
  rfl

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedNegOccurrenceF
#print axioms InvariantsUniversality.GregoryFragment.RawBank.rawNamedNegOccurrence_value
