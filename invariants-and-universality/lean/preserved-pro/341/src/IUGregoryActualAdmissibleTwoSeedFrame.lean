import IUGregoryActualAdmissibleSeedFrontierClosure
import IUGregoryActualAdmissibleOpenFrontierAtoms
import IUGregoryActualAdmissibleTwoSeedSoundProof
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe frameD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

theorem realize_bOr_foldr_member {D : Type frameD} {R : D→D→Prop} {n : ℕ}
    (v : Fin n→D) (tail f : DeltaFormula n) (rows : List (DeltaFormula n))
    (mem : f∈rows) (checked : f.realize R v) :
    (rows.foldr bOr tail).realize R v := by
  induction rows with
  | nil => cases mem
  | cons a rows ih =>
    apply (realize_bOr R _ _ _).mpr
    rcases List.mem_cons.mp mem with eq|rest
    · exact Or.inl (eq ▸ checked)
    · exact Or.inr (ih rest)

theorem realize_bOr_foldr_tail {D : Type frameD} {R : D→D→Prop} {n : ℕ}
    (v : Fin n→D) (tail : DeltaFormula n) (rows : List (DeltaFormula n))
    (checked : tail.realize R v) :
    (rows.foldr bOr tail).realize R v := by
  induction rows with
  | nil => exact checked
  | cons a rows ih => exact (realize_bOr R _ _ _).mpr (Or.inr ih)

theorem realize_twoSeed_lead {D : Type frameD} {R : D→D→Prop}
    (v : Fin 17→D) (base target : DeltaFormula 5) {arm : DeltaFormula 17}
    (chosen : arm∈rawAdmissibleTwoSeedLeadF base) (checked : arm.realize R v) :
    (rawAdmissibleTwoSeedRuleF base target).realize R v :=
  realize_bOr_foldr_member v _ arm _ chosen checked

theorem realize_twoSeed_target {D : Type frameD} {R : D→D→Prop}
    (v : Fin 17→D) (base target : DeltaFormula 5)
    (checked : (rawAdmittedSeedClashF target 11 12 6 13 14 15).realize R v) :
    (rawAdmissibleTwoSeedRuleF base target).realize R v :=
  realize_bOr_foldr_tail v _ _ checked

end DeltaFormula
namespace AdmissibleHenkin

/-- The only saved finite parameter data of the proof program.
Every object in this frame is actually constructed in the ambient
from its exact finite inputs. It does not contain a consistency or
a provability hypothesis. -/
structure ActualTwoSeedProofSpine
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {n m : ℕ}
    (base : Fin n→ℕ) (target : Fin m→ℕ) (omega : ℕ) where
  codec : NamedRawFrontierCodec E nums (nums 1) (nums 0)
  support : ℕ
  names : Finset ℕ
  exactSupport : RawFiniteFrontier (E:=E) nums names support
  baseIn : ∀ i,base i∈names
  targetIn : ∀ i,target i∈names
  baseArgs : ℕ
  targetArgs : ℕ
  baseGraph : ℕ
  targetGraph : ℕ
  basePacket : ModelsSetPair (rawMem E) (codec.packet ⟨n,0,base⟩) 0 baseArgs
  targetPacket : ModelsSetPair (rawMem E) (codec.packet ⟨m,0,target⟩) 0 targetArgs
  basePair : ModelsSetPair (rawMem E) baseArgs (nums n) baseGraph
  targetPair : ModelsSetPair (rawMem E) targetArgs (nums m) targetGraph
  baseTable : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (base i)) baseGraph
  targetTable : ModelsIndexGraph (rawMem E) (fun i : Fin m=>nums i.val) (fun i=>nums (target i)) targetGraph

namespace ActualTwoSeedProofSpine

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {n m : ℕ}
variable {base : Fin n→ℕ} {target : Fin m→ℕ} {omega : ℕ}

theorem actual_exists (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E)) :
    Nonempty (ActualTwoSeedProofSpine (E:=E) (nums:=nums) base target omega) := by
  obtain ⟨C⟩ := NamedRawFrontierCodec.actual_exists (yes:=nums 1) (no:=nums 0) H pair ins
  obtain ⟨fixed,seedNames,hFixed,hBase,hTarget⟩ := actual_two_tuple_name_support H ins base target
  obtain ⟨baseArgs,baseGraph,bRoot,bArgs,bGraph⟩ := C.packet_exact ⟨n,0,base⟩
  obtain ⟨targetArgs,targetGraph,tRoot,tArgs,tGraph⟩ := C.packet_exact ⟨m,0,target⟩
  exact ⟨⟨C,fixed,seedNames,hFixed,hBase,hTarget,baseArgs,targetArgs,
    baseGraph,targetGraph,bRoot,tRoot,bArgs,tArgs,bGraph,tGraph⟩⟩

end ActualTwoSeedProofSpine

structure ActualTwoSeedProofFrame
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m : ℕ}
    {Γ : Set (Formula n)} {Target : Set (Formula m)}
    (A : ActualOriginalAdmittedTheory.{frameD} (E:=E) nums B n Γ)
    (T : ActualOriginalAdmittedTheory.{frameD} (E:=E) nums B m Target)
    (base : Fin n→ℕ) (target : Fin m→ℕ) (omega : ℕ) extends ActualTwoSeedProofSpine (E:=E) (nums:=nums) base target omega

namespace ActualTwoSeedProofFrame

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m : ℕ}
variable {Γ : Set (Formula n)} {Target : Set (Formula m)}
variable {A : ActualOriginalAdmittedTheory.{frameD} (E:=E) nums B n Γ}
variable {T : ActualOriginalAdmittedTheory.{frameD} (E:=E) nums B m Target}
variable {base : Fin n→ℕ} {target : Fin m→ℕ} {omega : ℕ}

theorem actual_exists (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E)) :
    Nonempty (ActualTwoSeedProofFrame A T base target omega) := by
  obtain ⟨spine⟩ := ActualTwoSeedProofSpine.actual_exists (base:=base) (target:=target) H pair ins
  exact ⟨⟨spine⟩⟩

variable (F : ActualTwoSeedProofFrame A T base target omega)

def parameters : Fin 14→ℕ :=
  ![omega,nums 0,nums 1,nums 2,nums 3,nums 1,nums 0,F.support,A.param,nums n,F.baseArgs,
    T.param,nums m,F.targetArgs]

def environment (j e c : ℕ) : Fin 17→ℕ :=
  Fin.snoc (Fin.snoc (Fin.snoc F.parameters j) e) c

def rule (j e c : ℕ) : Prop :=
  (DeltaFormula.rawAdmissibleTwoSeedRuleF A.q T.q).realize (rawMem E) (F.environment j e c)

theorem actual_logic_arms :
    NativeNamedLogicArms E nums omega (nums 1) (nums 0) F.support F.rule := by
  constructor
  · intro j e c h
    refine DeltaFormula.realize_twoSeed_lead (F.environment j e c) A.q T.q
      (arm:=DeltaFormula.rawSignedStructuralRuleF 5 6 14 15 16) ?_ ?_
    · simp [DeltaFormula.rawAdmissibleTwoSeedLeadF]
    · exact (DeltaFormula.realize_rawSignedStructuralRuleF (rawMem E) 5 6 14 15 16 _).mpr h
  · intro b j e c h
    refine DeltaFormula.realize_twoSeed_lead (F.environment j e c) A.q T.q
      (arm:=DeltaFormula.rawNamedNegationRuleF b 0 2 5 6 14 15 16) ?_ ?_
    · cases b <;> simp [DeltaFormula.rawAdmissibleTwoSeedLeadF]
    · exact (DeltaFormula.realize_rawNamedNegationRuleF (rawMem E) b 0 2 5 6 14 15 16 _).mpr h
  · intro b j e c h
    refine DeltaFormula.realize_twoSeed_lead (F.environment j e c) A.q T.q
      (arm:=DeltaFormula.rawNamedConjunctionProofRuleF b 0 4 5 6 14 15 16) ?_ ?_
    · cases b <;> simp [DeltaFormula.rawAdmissibleTwoSeedLeadF]
    · exact (DeltaFormula.realize_rawNamedConjunctionProofRuleF (rawMem E) b 0 4 5 6 14 15 16 _).mpr h
  · intro b j e c h
    refine DeltaFormula.realize_twoSeed_lead (F.environment j e c) A.q T.q
      (arm:=DeltaFormula.rawNamedBinderProofRuleF b 0 3 5 6 7 14 15 16) ?_ ?_
    · cases b <;> simp [DeltaFormula.rawAdmissibleTwoSeedLeadF]
    · exact (DeltaFormula.realize_rawNamedBinderProofRuleF (rawMem E) b 0 3 5 6 7 14 15 16 _).mpr h

theorem actual_accept_atomic (j e c : ℕ)
    (h : (DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).realize (rawMem E)
      ![omega,nums 0,nums 1,nums 2,nums 1,nums 0,j,e]) : F.rule j e c := by
  let atom := DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7
  let map : Fin 8→Fin 17 := ![0,1,2,3,5,6,14,15]
  refine DeltaFormula.realize_twoSeed_lead (F.environment j e c) A.q T.q
    (arm:=atom.relabelSlots map) ?_ ?_
  · simp [atom,map,DeltaFormula.rawAdmissibleTwoSeedLeadF]
  · rw [DeltaFormula.realize_relabelSlots]
    have eq : F.environment j e c ∘ map=(![omega,nums 0,nums 1,nums 2,nums 1,nums 0,j,e] : Fin 8→ℕ) := by
      funext a
      fin_cases a <;> rfl
    rwa [eq]

theorem actual_accept_base (j e c : ℕ)
    (h : RawAdmittedSeedClash (rawMem E)
      (fun p y z=>A.q.realize (rawMem E) ![A.param,nums n,p,y,z]) (nums 0) F.baseArgs j e) :
    F.rule j e c := by
  refine DeltaFormula.realize_twoSeed_lead (F.environment j e c) A.q T.q
    (arm:=DeltaFormula.rawAdmittedSeedClashF A.q 8 9 6 10 14 15) ?_ ?_
  · simp [DeltaFormula.rawAdmissibleTwoSeedLeadF]
  · exact (DeltaFormula.realize_rawAdmittedSeedClashF (rawMem E) A.q 8 9 6 10 14 15 _).mpr h

theorem actual_accept_target (j e c : ℕ)
    (h : RawAdmittedSeedClash (rawMem E)
      (fun p y z=>T.q.realize (rawMem E) ![T.param,nums m,p,y,z]) (nums 0) F.targetArgs j e) :
    F.rule j e c := by
  apply DeltaFormula.realize_twoSeed_target (F.environment j e c) A.q T.q
  exact (DeltaFormula.realize_rawAdmittedSeedClashF (rawMem E) T.q 11 12 6 13 14 15 _).mpr h

end ActualTwoSeedProofFrame
end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualTwoSeedProofFrame.actual_logic_arms
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualTwoSeedProofFrame.actual_accept_target
