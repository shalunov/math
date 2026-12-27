import IU611ProductWorld

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


/-- The exact arrow in the public Binding621 consumer, without importing it. -/
def Forward (M : Sets.{u}) :=
  ∀ c q s, Cantor M c → Quotient M c q → SubHC M s → ¬ M.AtMost q s → Simultaneous M s

theorem forwardIff (ad : AD M) :
    Forward M ↔ Formula.holds M.mem (F.qhcParams M) F.qhc := by
  rw [F.statementH M]
  constructor
  · intro h
    obtain ⟨c,q,w,hc,hq,hw,wh,ni,u,v,k⟩ := qhc_verified ad
    refine ⟨_,_,_,hc,hq,hw,wh,ni,u,v,?_⟩
    intro s hs
    have e := h _ _ _ hc hq hs
    obtain ⟨l,t⟩ := k _ hs
    exact ⟨⟨e,fun a => t (l a)⟩,⟨l,fun a => e (t a)⟩⟩
  rintro ⟨c,q,_,hc,hq,_,_,_,_,_,k⟩ v w s hv hw hs
  obtain rfl := z.ext c v (fun x => (hc _).trans (hv _).symm)
  obtain rfl := z.ext q w (fun x => (hq _).trans (hw _).symm)
  exact (k _ hs).1.mp

def Remainder (M : Sets.{u}) [ZF M] (c q s : M.obj) :=
  Natural M c ∧ ADPlus M ∧ Cantor M c ∧ Quotient M c q ∧ SubHC M s ∧
    ¬ M.AtMost q s ∧ ¬ Simultaneous M s ∧
    ∃ p r, M.Map p c s ∧ M.Onto p c s ∧ Kernel M c p r ∧ EquivalenceOn M c r ∧
      ¬ Reduction M c r ∧
      ((Indistinguishable M c r ∧ FusionGap M c r) ∨ PatternGap M c p r s)

theorem progress (h : MartinObstruction M c q s) : Remainder M c q s := by
  obtain ⟨nat,ad,hc,hq,hs,ni,no,_,_,m,o,k,e,nr,t⟩ := h
  exact ⟨nat,ad,hc,hq,hs,ni,no,_,_,m,o,k,e,nr,
    t.imp (fun p => ⟨p.1,fusionGap ad hc e p.2⟩) (patternGap ad hc)⟩

def Reflected (M : Sets.{u}) [ZF M] (C Q S : M.obj) :=
  ∃ T, ∃ ht : TC M (M.power C) T,
    let N := model ht.2.1
    let j := inc ht.2.1
    ∃ _z : ZF N, ∃ c q s, j.up c = C ∧ j.up q = Q ∧ j.up s = S ∧
      Remainder N c q s

theorem pointwiseProgress (ad : ADPlus M) (hc : Cantor M c) (hq : Quotient M c q)
    (hs : SubHC M s) (ne : ¬ M.AtMost q s) (bad : ¬ Simultaneous M s) :
    Reflected M c q s := by
  obtain ⟨_,ht,hz,hAD,_,_,ec,shared,_,_,_,_,Q,hQ,kq,_,pass⟩ := sharpHC ad hc
  let N := model ht.2.1
  let j := inc ht.2.1
  haveI : ZF N := hz
  have eq := z.ext _ _ (fun x => (kq x).trans (hq x).symm)
  have ni : ¬ M.AtMost (j.up Q) s := fun g => ne (eq ▸ g)
  obtain ⟨_,es,hS,noInj,up,h⟩ := pass s hs ni
  obtain ⟨_,_,mp,o,k,e,l⟩ := h.resolve_left bad
  have n := fun g => bad (up g)
  have w := Kernel.obstructions hAD shared.cantor k mp o hS n
  exact ⟨_,ht,hz,_,_,_,ec,eq,es,progress (sharpen
    ⟨naturalModel ht shared ec,hAD,shared.cantor,hQ,hS,noInj,n,_,_,mp,o,k,e,l,w⟩)⟩

theorem languageProgress
    (ad : Formula.holds M.mem (F.params M) F.positiveDeterminacy)
    (bad : ¬ Formula.holds M.mem (F.qhcParams M) F.qhc) :
    ∃ C Q S, Cantor M C ∧ Quotient M C Q ∧ SubHC M S ∧ ¬ M.AtMost Q S ∧
      ¬ Simultaneous M S ∧ Reflected M C Q S := by
  obtain ⟨_,_,_,hc,hq,hs,ni,no,_,ht,hz,_,_,_,i,j,l,h⟩ := languageResult ad bad
  haveI : ZF (model ht.2.1) := hz
  exact ⟨_,_,_,hc,hq,hs,ni,no,_,ht,hz,_,_,_,i,j,l,progress h⟩

end IU611.Hjorth
