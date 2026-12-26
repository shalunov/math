import Pattern1633
import KunenBorelCantorCatalogExact

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open InvariantsUniversality.KunenBorel
universe u

variable {B E I : Type u} {X : I → Type u}

/-- Lift the indexed §16.2.6 Cantor identity by testing against singletons. -/
@[simp] theorem row_bundle (f : ℕ → RealName B) (n : ℕ) : row (bundle f) n = f n := by
  classical
  funext i
  let c : ℕ → Cantor := fun k j => decide (f k j = f n i)
  have h := congrFun (cantorRow_join c n) i
  change decide (row (bundle f) n i = f n i) = decide (f n i = f n i) at h
  exact of_decide_eq_true (h.trans (decide_eq_true rfl))

end IU1633
