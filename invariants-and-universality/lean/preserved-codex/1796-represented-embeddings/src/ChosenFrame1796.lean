import PackingFrame1796
import WordHom1796

/-! The very same omitted guest has a stable rational norm table.
Selection reuses the simultaneous Boolean obstruction and the existing
generic treatment of arbitrary single names for lists. -/
noncomputable section
namespace IU1796.WordHost
open Cardinal Filter IU1794.Extension IU179 FixedCardinal FixedCardinal.SectionHost
open ZeroQuot IU1796.Groups
universe u

def Good (p : ℝ) (B : WTests.{u}) : Prop :=
  ∃ V : Field.{u}, BanachField p V ∧ Nonempty (Frame V p) ∧ tests V = B

theorem good_based {p : ℝ} (B : WTests.{u}) (h : Good p B) : Based B := by
  obtain ⟨V,_,_,rfl⟩ := h
  exact (base V).1

theorem chosen (h : GCH.{u}) {p : ℝ} (hp : 2 < p) : Calculated (Good.{u} p) := by
  apply calculate h _ good_based
  intro J hj H
  obtain ⟨X,A,hx,ne,b⟩ := simultaneous h hj (fun j => (H j).down)
  obtain ⟨V,l,hV,f,rec⟩ := face_guest A h hp hx ne
  let U : Guest (Gen X) :=
    @Guest.mk _ V.E V.normed V.complete (fun z => V.v z ∘ l)
  have small (j : J) : (H j).admits V = ⊥ := by
    have r := SectionHost.restricted U V l (fun _ w => by simp only [Guest.cut,List.map_map,U])
      (H j).down
    exact bot_unique (((H j).descent V).trans (r.trans_eq (test_failure b U hp rec j)))
  refine ⟨tests V,⟨V,hV,f,rfl⟩,fun i _ _ m => ?_⟩
  exact bot_unique ((m.traces (chart V)).trans_eq (small i))

theorem chosen_low (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ q : ℚ, 2 < (q : ℝ) → Low G (Good q) := by
  have one (q : ℚ) :
      ∀ᶠ M in club, 2 < (q : ℝ) → ∀ G : Generic M C.{u}, Low G (Good q) := by
    by_cases hp : 2 < (q : ℝ)
    · exact (minimum h (chosen h hp) good_based).mono fun _ z _ G => low_of_minimum (z G)
    · exact Eventually.of_forall fun _ e => (hp e).elim
  filter_upwards [countably one] with M a G q hq
  exact a q hq G

end IU1796.WordHost
