import IUAllDecode
import IUAllPreserve
import IUAllOmit
import IUFixedCollapse
import IUFixedGround

/-!
# §10.8.1. Nonuniversality of equality of generic extensions

One finite list in the membership language, fixed before the model,
works for every internal set preorder. Choice in ordinal enumeration
form appears once. The sole countability hypothesis of the general
case concerns the ground subsets of the carrier.
-/
set_option autoImplicit false
noncomputable section
namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 IU1082.Conventional
open InvariantsUniversality.JPCube (Cantor)

def parts1081 : List (List Formula) :=
  [baseSentences, cardinalSentences, decideSentences, moveSentences, poolSentences,
   nameSentences, powerSentences, tableSentences, sliceSentences, edgeSentences,
   certificateSentences, densitySentences, markedSentences]

def fixedZFC1081 : List Formula := parts1081.flatten

theorem fixedZFC1081_closed (s : Formula) (hs : s ∈ fixedZFC1081) : s.Scoped 0 := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [parts1081,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact baseClosed s hm
  · exact cardinalClosed s hm
  · exact decideClosed s hm
  · exact moveClosed s hm
  · exact poolClosed s hm
  · exact nameClosed s hm
  · exact powerClosed s hm
  · exact tableClosed s hm
  · exact sliceClosed s hm
  · exact edgeClosed s hm
  · exact certificateClosed s hm
  · exact densityClosed s hm
  · exact markedClosed s hm

def Models (M : ZFSet.{0}) : Prop :=
  M.IsTransitive ∧ ∀ σ ∈ fixedZFC1081, σ.Realize M []

variable {M : ZFSet.{0}}

theorem Models.part (hM : Models M) (l : List Formula) (hl : l ∈ parts1081) :
    ∀ σ ∈ l, σ.Realize M [] :=
  fun σ hs => hM.2 σ (List.mem_flatten.mpr ⟨l,hl,hs⟩)

theorem Models.ground (hM : Models M) : ModelsGround M :=
  ground_of_base (hM.part baseSentences (by simp [parts1081]))

theorem Models.infinity (hM : Models M) : ZFSet.omega ∈ M :=
  omega_of_base hM.1 (hM.part baseSentences (by simp [parts1081]))

theorem Models.bounded (hM : Models M) : BoundedOps M :=
  bounded_ground hM.1 hM.ground (hM.part tableSentences (by simp [parts1081]))
    (hM.part sliceSentences (by simp [parts1081])) hM.infinity

variable (hM : Models M) (P : InternalForcing M)

include hM

theorem extension_ops {G : Set P.Conditions} (hG : Generic P G) :
    BoundedOps (extension P G) :=
  extension_bounded P hM.ground (hM.part tableSentences (by simp [parts1081]))
    hM.infinity hG (hM.part nameSentences (by simp [parts1081]))
    (hM.part powerSentences (by simp [parts1081]))

theorem collapse_ops {G : Set P.Conditions} (hG : Generic P G) :
    Counted.Recursion (extension P G) :=
  collapse_of_sentences P hM.ground (hM.part densitySentences (by simp [parts1081]))
    (hM.part edgeSentences (by simp [parts1081]))
    (hM.part certificateSentences (by simp [parts1081]))
    (hM.part markedSentences (by simp [parts1081]))
    (hM.part poolSentences (by simp [parts1081]))
    (hM.part tableSentences (by simp [parts1081]))
    (hM.part nameSentences (by simp [parts1081])) hM.infinity
    (hM.part powerSentences (by simp [parts1081]))
    (hM.part moveSentences (by simp [parts1081])) hG

/-- One code, with order type the ground successor, is absent from every
extension. The internal injection into the internal power set and the
external countability conclusion are both retained. -/
theorem omitted [Countable (GroundPower P)] (hi : Infinite P.Conditions) :
    Countable (GroundTable P) ∧
    ∃ k, Successor M P.carrier k ∧ Countable (↥k) ∧
      (∃ Y ∈ M, (∀ z ∈ M, z ∈ Y ↔ z ⊆ P.carrier) ∧ ∃ F ∈ M, Inj k Y F) ∧
      ∃ b : Cantor, CodedType k b ∧
        ∀ G, Generic P G → ¬ Counted (extension P G) k ∧ real b ∉ extension P G := by
  have ha := hM.part cardinalSentences (by simp [parts1081])
  obtain ⟨sq,size⟩ := square_of_sentences P hM.ground hM.bounded ha P.carrier_mem hi
  obtain ⟨k,hk,Y,hy,pow,F,hF,hf⟩ := hartogs_of_sentences P hM.ground hM.bounded ha P.carrier_mem
  obtain ⟨ct,g,_,code,no⟩ := code_omission P hM.bounded hk.2.1 hy pow hf
  refine ⟨countable_tables P hM.bounded sq,k,hk,ct,⟨Y,hy,pow,F,hF,hf⟩,
    Counted.bits k g,code,?_⟩
  intro G hG
  have large := preserved P hM.ground hM.bounded (ha _ (.head _)) hk size
    (hM.part decideSentences (by simp [parts1081])) hG
  exact ⟨large,no _ (collapse_ops hM P hG) large⟩

theorem no_turing_reduction (hc : Countable (GroundPower P)) : ¬ Reduces turing P := by
  by_cases f : Finite P.Conditions
  · exact finite_case P
  obtain ⟨tab,_,_,_,_,b,_,avoid⟩ := omitted hM P (not_finite_iff_infinite.mp f)
  have count := countable_conditions_of_groundPower P (fun _ => hM.bounded.singleton)
  intro hu
  obtain ⟨G,hG,read⟩ := reduction_hits P hM.ground hM.bounded (extension_ops hM P) hu b
  exact (avoid G hG).2 read

/-- The more general assertion of Theorem 10.8.1. -/
theorem new_rand_all (hc : Countable (GroundPower P)) : ¬ WeaklyUniversal P :=
  fun h => no_turing_reduction hM P hc (h Cantor turing)

/-- The countable transitive model assertion of Theorem 10.8.1. -/
theorem new_rand_all_countable (hc : Countable (↥M)) : ¬ WeaklyUniversal P :=
  new_rand_all hM P (countable_groundPower P)

omit hM in
theorem section_10_8_1 (tr : M.IsTransitive)
    (sat : ∀ σ ∈ fixedZFC1081, σ.Realize M []) :
    (Countable (↥M) → ¬ WeaklyUniversal P) ∧
    (Countable (GroundPower P) → ¬ WeaklyUniversal P) :=
  ⟨new_rand_all_countable ⟨tr,sat⟩ P,new_rand_all ⟨tr,sat⟩ P⟩

end IU1081
