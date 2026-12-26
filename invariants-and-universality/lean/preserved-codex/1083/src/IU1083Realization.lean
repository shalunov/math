import IU1083ProviderChoice

/-! Discharge the original Realization. All formulas in the 18 blocks
are proved before a model, a name or a generic is chosen. -/
noncomputable section
namespace IU1083.FO.Provider
open IU1082 IU1082.Conventional IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

theorem every : ∀ s ∈ fixedZFC1082, Holds s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [parts1082,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact baseBlock s hm
  · exact matrixBlock s hm
  · exact graphBlock s hm
  · exact recursiveBlock s hm
  · exact moveBlock s hm
  · exact syntaxBlock s hm
  · exact hartogsBlock s hm
  · exact decisionBlock s hm
  · exact nameBlock s hm
  · exact powerBlock s hm
  · exact tableBlock s hm
  · exact sliceBlock s hm
  · exact prefixBlock s hm
  · exact edgeBlock s hm
  · exact certificateBlock s hm
  · exact densityBlock s hm
  · exact markedBlock s hm
  · exact extraBlock s hm

theorem fixed : ∀ᶠ M in finiteZFC, Sentences.Satisfies M fixedZFC1082 := by
  have h := gather fixedZFC1082
    (p := fun s M => s ∈ fixedZFC1082 → s.Realize M []) fun s => by
      by_cases e : s ∈ fixedZFC1082
      · filter_upwards [every s e] with M k _
        exact k
      · exact Filter.Eventually.of_forall fun _ k => (e k).elim
  filter_upwards [h] with M k s hs
  exact k s hs hs

theorem modelsFixed : ∀ᶠ (M : Z) in finiteZFC, Countable (↥M) → ModelsFixed M := by
  filter_upwards [basic,fixed] with M b k c
  exact ⟨c,b.trans,k⟩

theorem finite_ctm : ∀ᶠ (M : Z) in finiteZFC, Countable (↥M) → CTM M := by
  filter_upwards [modelsFixed] with M h c
  exact ctm_of_modelsFixed (h c)

end IU1083.FO.Provider

namespace IU1083
open IU1082 IU1082.Conventional IUActualGroundForcing ZFSet
open InvariantsUniversality.JPCube (Cantor)

theorem realization : Realization := FO.realization_iff.mpr FO.Provider.finite_ctm

/-- The retained numbered theorem with its sole bridge discharged. -/
theorem conventional_model_dependence_10_8_3 :
    ∃ L : List FO.Instance, ∀ M : Z, FO.Theory L M → Countable (↥M) →
      ∃ H : CTM M, Printed H :=
  printed_model_dependence_10_8_3 realization

/-- The original specialized stage in every actual Cohen extension,
including extensions chosen after the ground has been fixed. -/
theorem fixed_extensions : ∀ᶠ (M : Z) in FO.finiteZFC,
    ∀ B : Base M, ∀ c : Cantor, Cohen M c → ModelsFixed (B.ext c) := by
  filter_upwards [FO.basic,realization,FO.cohen_lift FO.Provider.modelsFixed] with M b r h B c hc
  let H : Data M := ⟨b,B.count,(r B.count).1,(r B.count).2⟩
  exact h B c hc (H.count_ext (branch c))

theorem same_extension_stage {M : Z} (h : ModelsFixed M) (A : RandomStage M) (x : Cantor) :
    A.ext x = extension (ctm_of_modelsFixed h).random.P ((ctm_of_modelsFixed h).random.G x) :=
  (ctm_of_modelsFixed h).extension_unique A x

end IU1083
