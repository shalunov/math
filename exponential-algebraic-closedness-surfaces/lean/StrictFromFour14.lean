module
public import StrictOrdinaryThree14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.StrictCone

theorem goodCone_iff_from_four : GoodCone ↔
    ∀ {n} (_ : 4 ≤ n) {V W : Set (Point n)} {R} {X}, Surface V → Strict V → Request V R →
      FiberModel V R W → InitialComponent V X → FiberTest W X → GoodDirection W X := by
  refine ⟨fun h _ _ _ _ _ _ => h,?_⟩
  intro h n V W R X s st rq w x t
  obtain ⟨i,_⟩ := x.2.2.2.1
  have lo : 2 ≤ n := by simpa using Fintype.card_le_of_injective i i.injective
  by_cases big : 4 ≤ n
  · exact h big s st rq w x t
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact (ordinary_two w x).1
  · exact goodCone_three w x t

theorem ordinaryContact_iff_from_four : OrdinaryContact ↔
    ∀ {n} (_ : 4 ≤ n) {V W : Set (Point n)} {R} {X}, Surface V → Strict V → Request V R →
      FiberModel V R W → InitialComponent V X → GoodDirection W X → OrdinarySheet W X := by
  refine ⟨fun h _ _ _ _ _ _ => h,?_⟩
  intro h n V W R X s st rq w x gd
  obtain ⟨i,_⟩ := x.2.2.2.1
  have lo : 2 ≤ n := by simpa using Fintype.card_le_of_injective i i.injective
  by_cases big : 4 ≤ n
  · exact h big s st rq w x gd
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact (ordinary_two w x).2
  · exact ordinary_three w x gd

end EAC.ResultI.StrictCone
end
