import IU611RootBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

/-- In a reflected counterexample the first branch yields a reduction.
    In the second branch we construct the assignment directly on the *same*
    model by using pairs (root, point), bypassing relative OD membership. -/
theorem noRemainder : ¬ Remainder M c q s := by
  rintro ⟨nat,ad,hc,hq,hs,ni,no,_,_,_,_,_,e,nr,gap⟩
  rcases gap with ⟨_,h⟩|_
  · exact nr (hjorthFusion nat ad hc e h)
  exact no (simultaneousForward ad hc hq hs ni)

theorem noReflected : ¬ Reflected M c q s := by
  rintro ⟨_,ht,hz,_,_,_,_,_,_,h⟩
  exact @noRemainder (model ht.2.1) hz _ _ _ h

end IU611.Fusion

namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

/-- The literal unfolded type of IU621.HCForward at Binding621.lean
    acd4c4232de62e92936ba6b9f7f95a0144cb06ad. -/
theorem hcForward_6_1_1 (ad : ADPlus M) :
    ∀ c q S, IU611.Cantor M c → IU611.Quotient M c q → IU611.SubHC M S →
      ¬ M.AtMost q S → IU611.Simultaneous M S := by
  intro c q s hc hq hs ni
  exact Classical.byContradiction fun bad =>
    Fusion.noReflected (Hjorth.pointwiseProgress ad hc hq hs ni bad)

/-- The full native statement, including attainment. -/
theorem native_qhc_6_1_1 (ad : ADPlus M) : QHC M :=
  (F.statementH M).mp ((Hjorth.forwardIff ad.ad).mp (hcForward_6_1_1 ad))

/-- Independent direct proof of the very same formula without reflection. -/
theorem direct_qhc_6_1_1
    (ad : Formula.holds M.mem (F.params M) F.positiveDeterminacy) :
    Formula.holds M.mem (F.qhcParams M) F.qhc := by
  have a := (F.adPlusH M).mp ad
  exact (Hjorth.forwardIff a.ad).mp (fun _ _ _ => Fusion.simultaneousForward a)

/-- The full printed implication for arbitrary membership models. -/
theorem printed_qhc_6_1_1
    (ad : Formula.holds M.mem (F.params M) F.positiveDeterminacy) :
    Formula.holds M.mem (F.qhcParams M) F.qhc := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := Hjorth.languageProgress ad bad
  exact Fusion.noReflected r

theorem quantified_qhc_6_1_1 (ad : ADPlus M) :
    ∃ c q w, Cantor M c ∧ Quotient M c q ∧ IsW M w ∧
      SubHC M w ∧ ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
      ∀ s, SubHC M s →
        ((¬ M.AtMost q s) ↔ Simultaneous M s) ∧ (Simultaneous M s ↔ M.AtMost s w) :=
  native_qhc_6_1_1 ad
end IU611

namespace IU611.Fusion

end IU611.Fusion
