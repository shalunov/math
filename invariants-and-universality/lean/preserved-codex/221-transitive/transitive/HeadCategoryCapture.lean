import HeadPackedSections

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

/-- The fixed retained rows suffice for the whole class on the original
array, with no requirement that the numbering be onto omega. -/
theorem category_whole (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ F : Finset I, Typically e .category fun r => Typically e .category fun t =>
      cell S (f (draw a (splice F r t))) = cell S (f (draw a r)) := by
  obtain ⟨s,hs⟩ := category_strategy ad e a cnt f
  obtain ⟨n,i,j,eq,localEq⟩ := local_agreement hs
  obtain ⟨w,hw,left⟩ := packed_sections e hs.1 i
  obtain ⟨v,hv,right⟩ := packed_sections e hs.1 j
  let F := rows e n
  obtain ⟨b,hb,outer⟩ := splice_sections e F w v hw hv
  refine ⟨F,b,hb,fun r hr => ?_⟩
  obtain ⟨d,hd,inner⟩ := outer r hr
  refine ⟨d,hd,fun t ht => ?_⟩
  obtain ⟨l,g⟩ := inner t ht
  obtain ⟨u,hu,ku⟩ := common (numIndex Z) .category (left r l) (right (splice F r t) g)
  have h := localEq (packed i e r u) (packed j e (splice F r t) u) hu ku
    (fits_packed _ _ _ _) (fits_packed _ _ _ _) (packed_tied e r t u n eq)
  rw [packed_draw,packed_draw] at h
  exact congrArg (cell S) h.symm

theorem category_capture (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) : Capture e a f .category :=
  (whole_class e a f .category).mpr (category_whole ad e a cnt f)

/-- The residual conclusion on the same model-coded joined degrees,
including a total quotient-valued function whose graph belongs to M. -/
theorem category_head (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ (F : Finset I) (g : Output (subIndex A F) hS),
      Typically e .category fun r => f (draw a r) = g (keep F (draw a r)) :=
  of_capture e a f .category (category_capture ad e a cnt f)

end InternalRHead
