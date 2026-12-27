import IU611MartinTwins

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


/- The Case I construction composes with the old kernel injection
and decoder, on exactly the existing model. The second branch still
requires the countable relative OD membership theorem. -/

variable {u : M.obj}

theorem caseITransfer (ad : ADPlus M) (hc : Cantor M c) (k : Kernel M c p r)
    (m : M.Map p c s) (o : M.Onto p c s) (hs : SubHC M s) (h : CaseI M c r u) :
    ∃ d f b w, Separates M c r d f ∧ RealImage M c d ∧
      (∀ θ, IsTheta M c θ → M.mem d θ) ∧ PatternData M c p s d f b w ∧
      ∃ a, CoveredPart M s b w a ∧ Simultaneous M a ∧
        (a = s ∨ CountableException M s b w) := by
  obtain ⟨_,_,e,sm,lt⟩ := caseI ad.ad ad.dc hc h
  obtain ⟨_,_,g⟩ := k.patternData ad hc m o hs e sm
  exact ⟨_,_,_,_,e,sm,lt,g,g.assignment e.1 hs⟩

def CodedFailure (M : Sets.{u}) [ZF M] (c r : M.obj) :=
  ∃ u d b l f n, ReadsGraph M c r u d b l f n ∧ DescribesRelation M u c r ∧
    RelativeOD M u u r ∧ ∃ x y, M.mem x c ∧ M.mem y c ∧ ¬ M.atPair r x y ∧
      Large M (LocalPair M c r u x y)

theorem codedAlternative (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r) :
    (∃ t v, Separates M c r t v ∧ RealImage M c t ∧
      ∀ θ, IsTheta M c θ → M.mem t θ) ∨ CodedFailure M c r := by
  obtain ⟨u,_,_,_,_,_,k⟩ := codedRelation ad hc r
  rcases alternative ad.ad ad.dc hc r u with h|⟨x,y,hx,hy,ne,bad⟩
  · exact .inl h
  obtain ⟨desc,od⟩ := k.defines hc e.1
  exact .inr ⟨_,_,_,_,_,_,k,desc,od,_,_,hx,hy,ne,
    bad.mp (fun _ b => localPair hc e k hx hy ne b)⟩

def MartinObstruction (M : Sets.{u}) [ZF M] (c q s : M.obj) :=
  Natural M c ∧ ADPlus M ∧ Cantor M c ∧ Quotient M c q ∧ SubHC M s ∧
    ¬ M.AtMost q s ∧ ¬ Simultaneous M s ∧
    ∃ p r, M.Map p c s ∧ M.Onto p c s ∧ Kernel M c p r ∧ EquivalenceOn M c r ∧
      ¬ Reduction M c r ∧
      ((Indistinguishable M c r ∧ CodedFailure M c r) ∨ PatternException M c p r s)

theorem sharpen (h : InnerObstruction M c q s) : MartinObstruction M c q s := by
  obtain ⟨nat,ad,hc,hq,hs,ni,no,_,_,m,o,k,e,nr,alt⟩ := h
  refine ⟨nat,ad,hc,hq,hs,ni,no,_,_,m,o,k,e,nr,alt.imp_left fun bad => ⟨bad,?_⟩⟩
  exact (codedAlternative ad hc e).resolve_left (fun ⟨_,_,l,_⟩ => bad.1 ⟨_,_,l⟩)

/-- Actual first-order failure implies either a fixed pair of locally
indistinguishable reals on a cone, or the countable OD obstruction.
This theorem does not exclude those cases. -/
theorem languageResult
    (ad : Formula.holds M.mem (F.params M) F.positiveDeterminacy)
    (bad : ¬ Formula.holds M.mem (F.qhcParams M) F.qhc) :
    ∃ C Q S, Cantor M C ∧ Quotient M C Q ∧ SubHC M S ∧ ¬ M.AtMost Q S ∧
      ¬ Simultaneous M S ∧
      ∃ T, ∃ ht : TC M (M.power C) T,
        let N := model ht.2.1
        let j := inc ht.2.1
        ∃ _z : ZF N, ∃ c q s, j.up c = C ∧ j.up q = Q ∧ j.up s = S ∧
          MartinObstruction N c q s := by
  obtain ⟨_,_,_,hc,hq,hs,ni,no,_,ht,hz,_,_,_,i,j,l,h⟩ := languageObstructions ad bad
  haveI : ZF (model ht.2.1) := hz
  exact ⟨_,_,_,hc,hq,hs,ni,no,_,ht,hz,_,_,_,i,j,l,sharpen h⟩

end IU611.Martin
