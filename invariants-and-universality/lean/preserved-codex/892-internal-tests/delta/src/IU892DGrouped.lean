import IU892DGroupedUnion

/-! Lines 1417–1424 of Choosing small tests. The entire allocation,
selection, and category implication are internal. For an arbitrary mixed
preceding prefix the remaining input is the common large set for this
one sequence of actual selected events. For an empty preceding prefix
the common set is supplied here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S : M}

open Grouped

theorem category_grouped (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hP : Prefix P m c w) (hm : Succ m n) (hq : Get P n q) (hem : EmptySet q)
    (ih : SelectAt P n c w) (hA : BankAt A w) (hl : Limiting P m A c w) :
    ∃ g h S, Picks A g h w ∧ Graph S w ∧ (∀ i a, Get S i a → Large P n a c w) ∧
      ((∃ b, Large P n b c w ∧ ∀ x, MapTo x n c → x ∈ₘ b → ∀ i a, Get S i a → x ∈ₘ a) →
        Selected P m A g h c w) := by
  obtain ⟨J,hJ,inj⟩ := bijection Z hw
  obtain ⟨W,_,_,hW,ew,_⟩ := Pairing.enumerations Z hw
  have words : Paste.ListsWords W w := ⟨hW,ew⟩
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨t,ht⟩ := Avoid.child_table Z n c
  obtain ⟨H,hH⟩ := Z.maps n c
  obtain ⟨F,hF,code⟩ := family Z hw words hJ inj hA z t H c
  obtain ⟨G,K,hG,hK,sel⟩ :=
    select_family Z hw ad hc hP hm hq hem words hJ hA hz ht hH hF code hl ih
  obtain ⟨g,mg⟩ := merge Z hJ hG (by
    intro i g hg
    obtain ⟨_,hb⟩ := hF.2.1 i (hG.domain hg)
    obtain ⟨_,hh⟩ := hK.2.1 i (hG.domain hg)
    exact (sel _ _ _ _ hb hg hh).1.1)
  obtain ⟨h,mh⟩ := merge Z hJ hK (by
    intro i h hh
    obtain ⟨_,hb⟩ := hF.2.1 i (hK.domain hh)
    obtain ⟨_,hg⟩ := hG.2.1 i (hK.domain hh)
    exact (sel _ _ _ _ hb hg hh).1.2.1)
  obtain ⟨S,hS,large,he⟩ := events Z hH hF hG hK sel
  exact ⟨g,h,S,mg.picks Z hJ hA hF hG hK code sel mh,hS,large,
    assemble Z hw ad hc hP hm hq hem hJ words hA hz ht hF hG hK code sel mg mh hS he⟩

/-- The full one-category-variable selection rule, with no ordered
countable-intersection hypothesis. -/
theorem category_first_select (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hP : Prefix P m c w) (hm : Succ m n) (hn : EmptySet n)
    (hq : Get P n q) (hem : EmptySet q) : SelectAt P m c w := by
  intro A hA hl
  obtain ⟨g,h,S,_,_,large,finish⟩ :=
    category_grouped Z hw ad hc hP hm hq hem (empty_select Z hw ad hn P c) hA hl
  obtain ⟨b,hb⟩ := Z.sing n
  refine ⟨g,h,finish ⟨b,(large_empty Z hn).mpr ((hb n).mpr rfl),?_⟩⟩
  intro x _ hx i a ha
  have e := (hb x).mp hx
  subst x
  exact (large_empty Z hn).mp (large i a ha)

#check category_grouped
#check category_first_select
#print axioms category_grouped
#print axioms category_first_select
end IU.SmallTests
