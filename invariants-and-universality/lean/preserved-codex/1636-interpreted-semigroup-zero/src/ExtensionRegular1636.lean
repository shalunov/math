import ExtensionSequences1636

/-! All internal partial functions, with domain below a regular
cardinal, have bounded range there. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def Unbounded {U : Ultra A} (X J G : Obj U) :=
  ∀ a ∈ X, ∃ i ∈ J, ∃ b ∈ X, a ∈ b ∧ Edge G i b

def Regular {U : Ultra A} (X : Obj U) :=
  IsOrd X ∧ Initial X ∧ ∀ J ∈ X, ∀ G, Single X J G → ¬ Unbounded X J G

theorem unbounded_iff (X J G : Name A) :
    Unbounded (obj U X) (obj U J) (obj U G) ↔ U.holds (cofinalGraphTruth X J G) := by
  unfold Unbounded cofinalGraphTruth allNameAll allNameSome
  refine all_iff U ((Stable.inside X).imp (Stable.any fun _ =>
      (Stable.const _).and (Stable.any fun _ => (Stable.const _).and
        ((Stable.inside _).and (Stable.const _))))) fun a => ?_
  rw [mem_obj,implies]
  refine imp_congr_right fun _ => ex_iff U ((Stable.inside J).and (Stable.any fun _ =>
    (Stable.const _).and ((Stable.const _).and (stable_edge' G _)))) fun i => ?_
  rw [mem_obj,both]
  refine and_congr_right fun _ => ex_iff U ((Stable.inside X).and
    ((Stable.has a).and (stable_edge G i))) fun b => ?_
  rw [mem_obj,mem_obj,edge_obj,both,both]

theorem regular {κ : Cardinal.{0}} (hr : κ.IsRegular) (ha : Arithmetic U)
    (h : (ordinalCofinalityDropTruth κ.ord : A) = ⊥) : Regular (card U κ) := by
  refine ⟨is_ordinal U _,ha.1 κ hr.aleph0_le,fun J hj G hs hc => ?_⟩
  obtain ⟨j,rfl⟩ := onto U J
  obtain ⟨g,rfl⟩ := onto U G
  apply U.bot
  rw [← h,ordinalCofinalityDropTruth,hr.cof_ord]
  exact U.up (le_iSup_of_le j (inf_le_inf le_rfl (le_iSup _ g)))
    (U.meet hj (U.meet ((single_iff U _ _ _).mp hs) ((unbounded_iff U _ _ _).mp hc)))
end IU.Model1636.Extension
