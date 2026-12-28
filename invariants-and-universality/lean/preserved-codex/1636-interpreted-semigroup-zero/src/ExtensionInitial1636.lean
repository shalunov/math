import ExtensionPowers1636

/-! Interpret the exact graph predicates in the preservation theorem.
Partial maps covering an ordinal already contradict initiality. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def Single {U : Ultra A} (X J G : Obj U) : Prop :=
  ∀ i ∈ J, ∀ a ∈ X, ∀ b ∈ X, Edge G i a ∧ Edge G i b → a = b

def Covers {U : Ultra A} (X J G : Obj U) : Prop :=
  ∀ a ∈ X, ∃ i ∈ J, Edge G i a

def Initial {U : Ultra A} (X : Obj U) : Prop :=
  ∀ J ∈ X, ∀ G, Single X J G → ¬ Covers X J G

theorem all_iff {f : Name A → A} {Q : Obj U → Prop}
    (h : Stable f) (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∀ x, Q x) ↔ U.holds (⨅ x, f x) := by
  rw [all_names U h]
  refine ⟨fun hx x => (e x).mp (hx _),fun hx x => ?_⟩
  obtain ⟨a,rfl⟩ := onto U x
  exact (e _).mpr (hx _)

theorem ex_iff {f : Name A → A} {Q : Obj U → Prop}
    (h : Stable f) (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∃ x, Q x) ↔ U.holds (⨆ x, f x) := by
  rw [witness U h]
  refine ⟨?_,fun ⟨x,hx⟩ => ⟨_,(e x).mpr hx⟩⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := onto U x
  exact ⟨a,(e _).mp hx⟩

theorem single_iff (X J G : Name A) : Single (obj U X) (obj U J) (obj U G) ↔
    U.holds (bankFunctionTruth X J G) := by
  unfold Single bankFunctionTruth
  refine all_iff U ?_ fun i => ?_
  · exact (Stable.inside _).imp (Stable.all (fun a => (Stable.const _).imp
      (Stable.all (fun b => (Stable.const _).imp
        (((stable_edge' G a).and (stable_edge' G b)).imp (Stable.const _))))))
  rw [mem_obj,implies]
  refine imp_congr_right fun _ => all_iff U ?_ fun a => ?_
  · exact (Stable.inside _).imp (Stable.all (fun b => (Stable.const _).imp
      (((stable_edge G i).and (Stable.const _)).imp (Stable.eq b))))
  rw [mem_obj,implies]
  refine imp_congr_right fun _ => all_iff U ?_ fun b => ?_
  · exact (Stable.inside _).imp (((Stable.const _).and (stable_edge G i)).imp (Stable.eq' a))
  rw [mem_obj,implies,implies,both,edge_obj,edge_obj,eq_obj]

theorem covers_iff (X J G : Name A) : Covers (obj U X) (obj U J) (obj U G) ↔
    U.holds (bankCoverageTruth X J G) := by
  unfold Covers bankCoverageTruth
  refine all_iff U ?_ fun a => ?_
  · exact (Stable.inside _).imp (Stable.any (fun i => (Stable.const _).and (stable_edge G i)))
  rw [mem_obj,implies]
  refine imp_congr_right fun _ => ex_iff U ((Stable.inside J).and (stable_edge' G a)) fun i => ?_
  rw [mem_obj,edge_obj,both]

theorem initial {κ : Cardinal.{0}} (h : (cardinalCollapseTruth κ : A) = ⊥) :
    Initial (card U κ) := by
  intro J hj G hs hc
  obtain ⟨j,rfl⟩ := onto U J
  obtain ⟨g,rfl⟩ := onto U G
  apply U.bot
  rw [← h]
  exact U.up (le_iSup_of_le j (inf_le_inf le_rfl (le_iSup _ g)))
    (U.meet hj (U.meet ((single_iff U _ _ _).mp hs) ((covers_iff U _ _ _).mp hc)))

end IU.Model1636.Extension
