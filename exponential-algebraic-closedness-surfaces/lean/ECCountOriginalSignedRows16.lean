module
public import ECCountRawPresentation16
public import ECCountPaidPhysicalTail16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Block16 Phase15 StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {n k b m:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def RowBudget (w:WeightedContact V)(H:Rows b n)(d:ℕ):Prop:=∀i j,(H*w.H) i j≠0→scaleWeights w j≤d
theorem append_budget {w:WeightedContact V}{A:Rows k n}{B:Rows m n}{d:ℕ}(ha:RowBudget w A d)(hb:RowBudget w B d):
    RowBudget w (Fin.append A B) d:=by
  intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · intro v ne;apply ha j v;change (∑l,(Fin.append A B) (Fin.castAdd m j) l*w.H l v)≠0 at ne;rw [show Fin.append A B (Fin.castAdd m j)=A j from Fin.append_left ..] at ne;exact ne
  · intro v ne;apply hb j v;change (∑l,(Fin.append A B) (Fin.natAdd k j) l*w.H l v)≠0 at ne;rw [show Fin.append A B (Fin.natAdd k j)=B j from Fin.append_right ..] at ne;exact ne
theorem both_budget {w:WeightedContact V}{A:Rows k n}{d:ℕ}(ha:RowBudget w A d):RowBudget w (bothRows A) d:=by
  apply append_budget ha;intro i j nz;apply ha i j
  simpa only [Matrix.neg_mul,Matrix.neg_apply,neg_ne_zero] using nz
theorem encOn.flat {H:Rows b n}{g:Vec 3→Vec n→ℂ}(h:encOn H g)(w:WeightedContact V):
    ∃p:MvPolynomial (RawVars 3 n b) ℂ,∀t z,flatRead (jointPhysical w) H p t z=g (vecClock (t,z)) (restored w t (pairVec z)):=by
  obtain ⟨p,r⟩:=h;refine ⟨p,fun t z=>?_⟩
  exact r (vecClock (t,z)) (jointPhysical w (vecClock (t,z)))
theorem original_signed_rows (w:WeightedContact V)(A:Rows k n)(B:Rows m n)(d a:ℕ)(ad:a≤d)
    (lo:RowBudget w A a)(hi:RowBudget w B d):
    let H:=bothRows A
    let N:=bothRows B
    RowBudget w H a ∧RowBudget w (jointRows H N) d ∧
    (∀f:LaurentOver (baseRing q (noneRows n)) k,∃p,∀t z,flatRead (jointPhysical w) H p t z=
      physicalCut (noneRows n) A f (graph (restored w t (pairVec z)))) ∧
    (∀P:Presentation n k,∃p,∀t z,flatRead (jointPhysical w) H p t z=ambientRead A P t (restored w t (pairVec z))) ∧
    (∀g:LaurentOver (baseRing q A) m,∃p,∀t z,flatRead (jointPhysical w) (jointRows H N) p t z=
      physicalCut A B g (graph (restored w t (pairVec z)))) ∧
    (∀(L:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T L.L) m)(D:ResidualPresentation A L P),∃p,∀t z,
      flatRead (jointPhysical w) (jointRows H N) p t z=D.atPoint B t (restored w t (pairVec z))):=by
  let H:=bothRows A;let N:=bothRows B
  have left:SignedCover H A:=encOn.covered_old A
  have empty:SignedCover H (noneRows n):=fun i=>i.elim0
  have lo' := both_budget lo
  exact ⟨lo',append_budget (fun i j ne=>(lo' i j ne).trans ad) (both_budget hi),
    fun f=>(encOn.cut empty left f).flat w,fun P=>(encOn.ambient left P).flat w,
    fun g=>(encOn.cut (signed_left A B) (signed_right A B) g).flat w,
    fun L P D=>(encOn.residual (signed_left A B) (signed_right A B) L P D).flat w⟩
end EAC.ResultI.Weighted15.Divisor16
end
