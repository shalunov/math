import IUGregoryActualAdmissibleConsequenceIndexProgram
import Mathlib.Tactic.FinCases

open Set Function

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

abbrev consequenceBaseNames (n : ℕ) : Fin n→ℕ := Fin.val ∘ (Fin.castSucc : Fin n→Fin (n+1))
abbrev consequenceTargetNames {n m : ℕ} (j : Fin m→Fin (n+1)) : Fin m→ℕ := Fin.val ∘ j

def consequenceFixed {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {n m omega : ℕ}
    (j : Fin m→Fin (n+1))
    (spine : ActualTwoSeedProofSpine (E:=E) (nums:=nums)
      (consequenceBaseNames n) (consequenceTargetNames j) omega)
    (a t out : ℕ) : Fin 16→ℕ :=
  ![omega,nums 0,nums 1,nums 2,nums 3,nums 1,nums 0,spine.support,a,nums n,spine.baseArgs,
    t,nums m,spine.targetArgs,out,nums (n+1)]

/-- All fixed coordinates are formed physically once, before an index
or output formula is chosen. The two different name tuples and the
identity goal tuple use the same valuation of actual names. -/
structure ActualConsequenceLayout
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m J omega : ℕ}
    {Γ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)
    (T : ActualOriginalIndexedTheory (E:=E) nums B m J) (j : Fin m→Fin (n+1)) where
  spine : ActualTwoSeedProofSpine (E:=E) (nums:=nums)
    (consequenceBaseNames n) (consequenceTargetNames j) omega
  outArgs : ℕ
  outGraph : ℕ
  anchor : ModelsSetPair (rawMem E) (spine.codec.packet ⟨n+1,0,Fin.val⟩) 0 outArgs
  outPair : ModelsSetPair (rawMem E) outArgs (nums (n+1)) outGraph
  outTable : ModelsIndexGraph (rawMem E) (fun i : Fin (n+1)=>nums i.val) (fun i=>nums i.val) outGraph
  param : ℕ
  cert : ℕ
  fixedGraph : ℕ
  fixedValues : ℕ
  paramPair : ModelsSetPair (rawMem E) param omega cert
  certPair : ModelsSetPair (rawMem E) cert fixedGraph fixedValues
  table : ModelsIndexGraph (rawMem E) (fun i : Fin 16=>nums i.val)
    (consequenceFixed j spine A.param T.typeParam outArgs) fixedGraph
  member : ∀ i,rawMem E (consequenceFixed j spine A.param T.typeParam outArgs i) fixedValues

namespace ActualConsequenceLayout

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m J omega : ℕ}
variable {Γ : Set (Formula n)} {A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ}
variable {T : ActualOriginalIndexedTheory (E:=E) nums B m J} {j : Fin m→Fin (n+1)}

theorem actual_exists (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ c,ModelsSetPair (rawMem E) c a b) (ins : HasInternalInsert (rawMem E)) :
    Nonempty (ActualConsequenceLayout (omega:=omega) A T j) := by
  obtain ⟨S⟩ := ActualTwoSeedProofSpine.actual_exists
    (base:=consequenceBaseNames n) (target:=consequenceTargetNames j) H pair ins
  obtain ⟨args,graph,hAnchor,hPair,hGraph⟩ := S.codec.packet_exact ⟨n+1,0,Fin.val⟩
  obtain ⟨g,v,cert,hC,hG,hV⟩ :=
    H.actual_finite_raw_register_packet pair ins 0 (consequenceFixed j S A.param T.typeParam args)
  obtain ⟨param,hP⟩ := pair omega cert
  exact ⟨⟨S,args,graph,hAnchor,hPair,hGraph,param,cert,g,v,hP,hC,
    (by simpa only [Nat.zero_add] using hG),fun i=>(hV _).mpr ⟨i,rfl⟩⟩⟩

variable (G : ActualConsequenceLayout (omega:=omega) A T j)

def fixed : Fin 16→ℕ := consequenceFixed j G.spine A.param T.typeParam G.outArgs

def left : Fin 11→ℕ := G.fixed ∘ Fin.castAdd 5

theorem fixed_replay (param : ℕ) :
    twoSeedFixedTarget G.left param (nums m) G.spine.targetArgs =
      (![omega,nums 0,nums 1,nums 2,nums 3,nums 1,nums 0,G.spine.support,A.param,nums n,
        G.spine.baseArgs,param,nums m,G.spine.targetArgs] : Fin 14→ℕ) := by
  funext i
  fin_cases i <;> rfl

theorem read_packet (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b) (i p y z : ℕ) :
    (DeltaFormula.actualConsequenceIndexF A.q T.q).realize (rawMem E) ![i,G.param,p,y,z] ↔
      RawPackedConsequence (E:=E) nums A.q T.q omega i p z G.fixed :=
  DeltaFormula.realize_actualConsequenceIndexF H ext A.q T.q G.fixed i G.param p y z
    G.paramPair G.certPair G.table G.member

end ActualConsequenceLayout
end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout.actual_exists
