module
public import FiniteInterchange14
public import ChartFrechet14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.HorizontalChain14
open Uniform.SurfaceSigns

/-- The canonical mixed word table furnishes the literal strong EAC jet.
The derivative equation remains valid even at entries with saturated axes. -/
theorem strong_of_rect {r B : ℕ} {F : Space 2 → ℝ}
    (hs : Smooth (2*r+1) F {z | cube z})
    (hval : ∀ z, cube z → |F z| ≤ 1)
    (hb : ∀ a ≤ r, ∀ b ≤ r, ∀ z, cube z → |Uniform.SurfaceSigns.mixed F (word a b) z| ≤ B) :
    StrongJetBound r B F := by
  let T : Data 2 := fun a => Uniform.SurfaceSigns.mixed F (word (a 0) (a 1))
  refine ⟨hval,T,?_,rfl,fun a ha z hz => hb _ (ha 0) _ (ha 1) z hz⟩
  intro a ha x y hx hy _ t ht
  let z := mix x y t
  have hz : cube z := segment hx hy ht
  have ha0 := ha 0
  have ha1 := ha 1
  have hh : Smooth 1 (T a) {z | cube z} :=
    Smooth.mixed (cube_open 2) _ (hs.lower (by simp [word];omega))
  have hd := (hh z hz).differentiableAt (by simp)
  have HM : HasDerivAt (mix x y) (y-x) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [mix,Pi.sub_apply,one_mul] using (((hasDerivAt_id' t).mul_const (y i-x i)).const_add (x i))
  have he := hd.hasFDerivAt.comp_hasDerivAt t HM
  have H j : (fderiv ℝ (T a) z) (axis j) = T (bump a j) z := by
    change Uniform.SurfaceSigns.part (T a) z j = _
    rw [← delta_eq_part hd]
    fin_cases j
    · simp [T,bump]
      rfl
    · simp [T,bump]
      exact move_vertical (cube_open 2) _ _ (hs.lower (by omega)) hz
  rw [Uniform.Slope14.linear_expand] at he
  simp_rw [H] at he
  exact he

end EAC.ResultI.Count.HP.Geo.HorizontalChain14
