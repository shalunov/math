import S223Capture
import S223OneResult
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

/-- Direct specialization of the unchanged original join. Every
internally countable input uses its own unrestricted real-list theorem. -/
theorem internal_with_slices (ad : AD M) (sl : FiniteSlices M)
    (c : CountableIn M I) (q : CountableIn M J) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Path.Conclusion M I J a H S₀ :=
  Path.internal_from_inputs ad (supplied_zero M ad) sl c q
    (fun _ => IU223FO.Lists.capture_of_ad ad c) a f

/-- Both the finite-set and the singleton closures now have the same
sole unresolved input. This is an application of the existing closure. -/
theorem support_with_slices (M : Model.{u}) (ad : AD M) (sl : FiniteSlices M) :
    Unordered M ∧ Singleton M :=
  support_of_inputs M (fair_facts_of_ad M ad) sl (fun _ c _ => IU223FO.Lists.capture_of_ad ad c)

/-- The unconditional alternative for the entire target on one model.
The decoder branch is unresolved. No selection or transfer premise
is needed to state either branch. -/
theorem common_lower_alternative (M : Model.{u}) (ad : AD M) :
    (∀ I J a H, CountableIn M I → CountableIn M J → Family M I J H →
      ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
        Least M I J a H S₀ ∧ Path.Conclusion M I J a H S₀) ∨
    ∃ x : Real M, ∃ G C E, Obstruction x 1 G C E := by
  apply or_iff_not_imp_right.mpr
  intro h I J a H c q f
  exact (common_lower_or_one ad c q a f).resolve_right h

end IU223FO.Slice
