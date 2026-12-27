import IU222ActualRelativeBind
import IU222SharedCompactCounts

/-! The concrete relative model for the parameter bank preserves its
literal same-omega marked finite fronts and compact dyadic cuts. -/
open IU16410 IU823FO IU821FO IU222FO.DigitPredictor
noncomputable section
namespace IU222FO.ActualRelative
universe u
variable {M : Model.{u}}

theorem mark_parameter_iff (p : Real M) (j w : N (inner p)) :
    Mark p ((compare p).nat j) ((compare p).nat w) ↔ Mark (innerReal p) j w := by
  simpa only [compare_parameter] using (compare p).mark_iff (innerReal p) j w

theorem closed_hit_parameter_iff (p : Real M) (j w : N (inner p)) :
    ClosedHit p ((compare p).nat j) ((compare p).nat w) ↔
      ClosedHit (innerReal p) j w := by
  simpa only [compare_parameter] using (compare p).closedHit_iff (innerReal p) j w

theorem compact_parameter_size (p : Real M) (j n : N (inner p)) :
    size (fun x => ¬ OpenAt p ((compare p).nat j) x) ((compare p).nat n) =
      (compare p).nat (size (fun x => ¬ OpenAt (innerReal p) j x) n) := by
  simpa only [compare_parameter] using (compare p).compact_size_eq (innerReal p) j n

theorem compact_parameter_cut (p : Real M) (j k b : N (inner p)) :
    (StrictUpper (fun x => ¬ OpenAt p ((compare p).nat j) x) ((compare p).nat k)
      ((compare p).nat b) ↔ StrictUpper (fun x => ¬ OpenAt (innerReal p) j x) k b) ∧
    (GuaranteedLower (fun x => ¬ OpenAt p ((compare p).nat j) x) ((compare p).nat k)
      ((compare p).nat b) ↔ GuaranteedLower (fun x => ¬ OpenAt (innerReal p) j x) k b) ∧
    floorAt (fun x => ¬ OpenAt p ((compare p).nat j) x) ((compare p).nat k) =
      (compare p).nat (floorAt (fun x => ¬ OpenAt (innerReal p) j x) k) := by
  simpa only [compare_parameter] using
    And.intro ((compare p).compact_strict_upper_iff (innerReal p) j k b)
      (And.intro ((compare p).compact_lower_iff (innerReal p) j k b)
        ((compare p).compact_floor_eq (innerReal p) j k))

end IU222FO.ActualRelative
