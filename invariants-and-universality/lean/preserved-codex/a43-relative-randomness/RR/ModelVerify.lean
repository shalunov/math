import RR.ModelFamily
import RR.ModelContract
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

/-- Uniform verification on a candidate word with no access to an oracle. -/
theorem sampleRule (w : Computes (Null M) a) (t : Computes (Null M) b)
    (v : Computes (Null M) c) (i : Computes (Null M) d) (r : Computes (Null M) f) :
    Check (Null M) (fun z => Rule (sample (a z)) (b z) (c z) (d z) (f z)) := by
  apply Check.congr (selectPC (Check.eq v.left (kon 0)) (Check.eq r (samplePC w i))
    (rulePC (X:=blank M) t v i r))
  intro z
  by_cases u : lo (c z) = 0 <;> simp only [Rule,u,ite_true,ite_false]

theorem sampleVerified (w : Computes (Null M) a) (t : Computes (Null M) b) :
    Check (Null M) (fun z => Verified (sample (a z)) (b z)) := by
  apply Check.congr (P:=fun z => ∀ j, j < lo (b z) → ∀ i, i < lo (b z) →
    ∀ y, y < lo (b z) → Row (b z) j i y → Rule (sample (a z)) (b z) j i y)
  · apply checkEvery _ t.left
    apply checkEvery _ (t.ap ident.left).left
    apply checkEvery _ (t.ap ident.left.left).left
    have p := t.ap ident.left.left.left
    exact impliesPC (rowPC p ident.left.left.right ident.left.right ident.right)
      (sampleRule (w.ap ident.left.left.left) p ident.left.left.right ident.left.right ident.right)
  exact fun _ => ⟨fun h e i y p => h e (range_row p).1 i (range_row p).2.1 y
    (range_row p).2.2 p,fun h e _ i _ y _ => h e i y⟩

theorem verified_local {t : N M} (h : Agree x y (lo t)) :
    Verified x t → Verified y t := by
  intro v e i z q
  have p := v e i z q
  by_cases l : lo e = 0
  · simpa only [Rule,l,ite_true,h i (range_row q).2.1] using p
  simpa only [Rule,l,ite_false] using p

end Listing
end RR.Internal
