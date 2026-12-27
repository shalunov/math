import IU611PatternAssignment

/-! Concrete consequences of a failure of §6.1.1. Neither Hjorth's dichotomy nor countable OD membership is postulated here. This is not the numbered equivalence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

theorem failedImplication (ad : ADPlus M) (bad : ¬ QHC M) :
    ∃ c q s, Cantor M c ∧ Quotient M c q ∧ SubHC M s ∧ ¬ M.AtMost q s ∧
      ¬ Simultaneous M s := by
  obtain ⟨c,q,w,hc,hq,hw,m,no,u,v,k⟩ := qhc_verified ad.ad
  apply Classical.byContradiction
  intro ne
  apply bad
  refine ⟨_,_,_,hc,hq,hw,m,no,u,v,fun s hs => ?_⟩
  have back (l : ¬ M.AtMost q s) : Simultaneous M s :=
    Classical.byContradiction fun e => ne ⟨_,_,_,hc,hq,hs,l,e⟩
  obtain ⟨a,b⟩ := k s hs
  exact ⟨⟨back,fun h => b (a h)⟩,⟨a,fun h => back (b h)⟩⟩

def InnerObstruction (M : Sets.{u}) [ZF M] (c q s : M.obj) :=
  Natural M c ∧ ADPlus M ∧ Cantor M c ∧ Quotient M c q ∧ SubHC M s ∧
    ¬ M.AtMost q s ∧ ¬ Simultaneous M s ∧
    ∃ p r, M.Map p c s ∧ M.Onto p c s ∧ Kernel M c p r ∧ EquivalenceOn M c r ∧
      ¬ Reduction M c r ∧ (Indistinguishable M c r ∨ PatternException M c p r s)

theorem counterexampleAnalysis (ad : ADPlus M) (bad : ¬ QHC M) :
    ∃ C Q S, Cantor M C ∧ Quotient M C Q ∧ SubHC M S ∧ ¬ M.AtMost Q S ∧
      ¬ Simultaneous M S ∧
      ∃ T, ∃ ht : TC M (M.power C) T,
        let N := model ht.2.1
        let j := inc ht.2.1
        ∃ _z : ZF N, ∃ c q s, j.up c = C ∧ j.up q = Q ∧ j.up s = S ∧
          InnerObstruction N c q s := by
  obtain ⟨C,Q,S,hC,hQ,hS,ne,no⟩ := failedImplication ad bad
  obtain ⟨T,ht,hz,hAD,_,c,ec,shared,_,_,_,_,q,hq,hq',_,pass⟩ := sharpHC ad hC
  let N := model ht.2.1
  let j := inc ht.2.1
  haveI : ZF N := hz
  have eq := z.ext _ _ (fun x => (hq' x).trans (hQ x).symm)
  have ni : ¬ M.AtMost (j.up q) S := fun g => ne (eq ▸ g)
  obtain ⟨s,es,hs,noInj,up,h⟩ := pass S hS ni
  obtain ⟨p,r,mp,o,k,e,l⟩ := h.resolve_left no
  have n : ¬ Simultaneous N s := fun g => no (up g)
  have w := Kernel.obstructions hAD shared.cantor k mp o hs n
  exact ⟨_,_,_,hC,hQ,hS,ne,no,_,ht,hz,_,_,_,ec,eq,es,naturalModel ht shared ec,
    hAD,shared.cantor,hq,hs,noInj,n,_,_,mp,o,k,e,l,w⟩

theorem languageObstructions
    (ad : Formula.holds M.mem (F.params M) F.positiveDeterminacy)
    (bad : ¬ Formula.holds M.mem (F.qhcParams M) F.qhc) :
    ∃ C Q S, Cantor M C ∧ Quotient M C Q ∧ SubHC M S ∧ ¬ M.AtMost Q S ∧
      ¬ Simultaneous M S ∧
      ∃ T, ∃ ht : TC M (M.power C) T,
        let N := model ht.2.1
        let j := inc ht.2.1
        ∃ _z : ZF N, ∃ c q s, j.up c = C ∧ j.up q = Q ∧ j.up s = S ∧
          InnerObstruction N c q s :=
  counterexampleAnalysis ((F.adPlusH M).mp ad) (fun h => bad ((F.statementH M).mpr h))

end IU611.L
