module
public import SKNativeR102RationalIntervals
public import Mathlib.Data.Rat.Floor

@[expose] public section
namespace SKCold.R102Threshold.QInterval

/-- Outward rounding to the source fixed integer scale. It keeps the
executable certificate small while only widening a true enclosure. -/
def roundDown (x : ℚ) : ℚ := (Int.floor (x*(rootScale:ℚ)):ℚ)/(rootScale:ℚ)
def roundUp (x : ℚ) : ℚ := -(roundDown (-x))

theorem roundDown_le (x : ℚ) : roundDown x≤x := by
  unfold roundDown
  apply (div_le_iff₀ (by norm_num [rootScale])).mpr
  exact Int.floor_le _

theorem le_roundUp (x : ℚ) : x≤roundUp x := by
  unfold roundUp
  linarith [roundDown_le (-x)]

def round (P : QInterval) : QInterval := ⟨roundDown P.lo,roundUp P.hi⟩

theorem round_sound {P : QInterval} {x : ℝ} (h : P.Contains x) :
    P.round.Contains x := by
  have h₁ : (roundDown P.lo:ℝ)≤P.lo := by exact_mod_cast roundDown_le P.lo
  have h₂ : (P.hi:ℝ)≤roundUp P.hi := by exact_mod_cast le_roundUp P.hi
  exact ⟨h₁.trans h.1,h.2.trans h₂⟩

end SKCold.R102Threshold.QInterval
end
#print axioms SKCold.R102Threshold.QInterval.round_sound
