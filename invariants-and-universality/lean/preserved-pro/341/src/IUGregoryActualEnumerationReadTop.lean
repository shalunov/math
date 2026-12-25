import IUGregoryActualEnumerationBooleanCore

namespace InvariantsUniversality.HomogeneousHost
open Set Function
open InvariantsUniversality.GregoryFragment
open scoped Classical
universe codeU
variable {B : Type codeU} [CompleteBooleanAlgebra B]
theorem enumerationBooleanValue_top_of_reads (V : ℕ→ℕ→B) (c : EnumerationTest)
    (D : Set (Set B)) (hD : D.Countable) (top : ∀ S∈D,sSup S=⊤)
    (H : ∀ R : BooleanRead B,R.respects D→c.eval (booleanReadEnumeration R V)) :
    enumerationBooleanValue V c=⊤ := by
  by_contra hn
  let b := (enumerationBooleanValue V c)ᶜ
  have hb : b≠⊥ := by simpa [b] using hn
  obtain ⟨R,rB,rs⟩:=exists_booleanRead_respecting (hD.union (enumerationBooleanCovers_countable V c))
    (by rintro S (h|h); exact top S h; exact enumerationBooleanCovers_top V c h) hb
  have semantic := H R (fun S h=>rs S (Or.inl h))
  have v := (enumerationBoolean_read V c R (fun S h=>rs S (Or.inr h))).mpr semantic
  exact R.not_compl v rB


end InvariantsUniversality.HomogeneousHost
