import IUGregoryRawOmegaRankBitsCore
import IUGregoryActualNativeEnvironmentFromOmegaModel

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.RawOmegaRankCode

theorem actual_normalized_environment_exists (c : RawOmegaRankCode) (h : c.ExactNativeAxioms)
    (M : NormalizedActualWFPart c.mem c.nums c.omega) :
    Nonempty (ActualGammaEnvironment M.bits M.nfNums M.parserBank) := by
  obtain ⟨_,ext,pair,sep,union,ord,hUp,hCof,hColl⟩ := h
  let rankOrder : LinearOrder (ULift.{0} ℕ) := c.decodedRankOrder ord
  let : LE (ULift.{0} ℕ) := rankOrder.toPartialOrder.toPreorder.toLE
  let : LT (ULift.{0} ℕ) := rankOrder.toPartialOrder.toPreorder.toLT
  let rk (a : ℕ) : ULift.{0} ℕ := ULift.up (c.rank a)
  have up (a b : ℕ) (hab : c.R a b) : rk a<rk b := by
    change c.LTread (c.rank a) (c.rank b)
    exact hUp a b hab
  have cofinal (b : ℕ) (a : ULift.{0} ℕ) (ha : a<rk b) : ∃ x,c.R x b ∧ a≤rk x := by
    change c.LTread a.down (c.rank b) at ha
    change ∃ x,c.R x b ∧ c.LEread a.down (c.rank x)
    exact hCof b a.down ha
  have hMin : RawCollectsBoundedRankMin rk c.R := by
    intro n q s
    exact hColl n q s
  exact M.actual_native_environment_exists rk up cofinal hMin ext pair sep union

end InvariantsUniversality.GregoryFragment.RawOmegaRankCode
