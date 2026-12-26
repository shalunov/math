import IU892DCategoryRestrict

/-! Choosing small tests, lines 1405–1424. Ordered countable closure
and selection for every internally finite prefix whose tags are empty.
The induction runs over the membership model's own omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
open CategoryPrefix
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S Q W K g h v C T D' : M}

theorem large_seq_meet_category (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hP : Prefix P n c w)
    (cat : ∀ i q, Get P i q → EmptySet q)
    (hF : Graph F w) (h : ∀ i a, Get F i a → Large P n a c w) :
    ∃ b, Large P n b c w ∧ ∀ x, MapTo x n c → x ∈ₘ b → ∀ i a, Get F i a → x ∈ₘ a :=
  initial_meet Z hw hP.2.1 (fun i q u => closes_empty Z hw ad hc (cat i q u))
    hP.1 (BM.sub_refl n) F hF h

theorem large_seq_meet_category_before (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hP : Prefix P m c w) (hm : Succ m n)
    (cat : ∀ i q, Get P i q → EmptySet q)
    (hF : Graph F w) (h : ∀ i a, Get F i a → Large P n a c w) :
    ∃ b, Large P n b c w ∧ ∀ x, MapTo x n c → x ∈ₘ b → ∀ i a, Get F i a → x ∈ₘ a :=
  initial_meet Z hw hP.2.1 (fun i q u => closes_empty Z hw ad hc (cat i q u))
    (hw.closed Z hP.1 n (BM.succ_hit hm)) (BM.succ_le hm) F hF h

/-- Assemble the grouped choices on their common large event. -/
theorem category_select_step (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hP : Prefix P m c w) (hm : Succ m n)
    (cat : ∀ i q, Get P i q → EmptySet q) (ih : SelectAt P n c w) :
    SelectAt P m c w := by
  intro A hA hl
  obtain ⟨q,hq⟩ := hP.2.1.2.1 n (BM.succ_hit hm)
  obtain ⟨g,h,S,_,hS,large,finish⟩ :=
    category_grouped Z hw ad hc hP hm hq (cat n q hq) ih hA hl
  exact ⟨g,h,finish (large_seq_meet_category_before Z hw ad hc hP hm cat hS large)⟩

/-- No external assumption on the length of P, its test banks, or
countable closure is made. The earlier selection statement is transported
from the restricted graph back to the corresponding coordinates of P. -/
theorem category_select (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hP : Prefix P n c w) (cat : ∀ i q, Get P i q → EmptySet q) :
    SelectAt P n c w := by
  refine hw.induct Z (fun e => ∀ P, Prefix P (e arg) (e (param c)) (e (param w)) →
    (∀ i q, Get P i q → EmptySet q) → SelectAt P (e arg) (e (param c)) (e (param w)))
    ?_ ?_ ?_ n hP.1 P hP cat
  · apply D.all; apply D.imp; apply D.Prefix; apply D.imp
    · apply D.all; apply D.all; apply D.imp; apply D.Get; apply D.EmptySet
    apply D.SelectAt
  · intro i hi P _ _
    exact empty_select Z hw ad hi P c
  · intro i j hi hj ih P hp hcat
    obtain ⟨Q,hQ,hsub,same⟩ := CategoryPrefix.restrict Z hp hi (BM.succ_le hj)
    have prev : SelectAt Q i c w := ih Q hQ (fun k q e => hcat k q (BM.sub_read hsub e))
    exact category_select_step Z hw ad hc hp hj hcat (select_same same prev)

#check large_seq_meet_category
#check large_seq_meet_category_before
#check category_select_step
#check category_select
#print axioms large_seq_meet_category
#print axioms large_seq_meet_category_before
#print axioms category_select_step
#print axioms category_select
end IU.SmallTests
