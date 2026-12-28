import IU4102PairAxes
import IU4102AllIncidences
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V] {w u v S T : V}

/-- For generic (x,y), a generic replacement of x on S leaves the pair in
the given test domain. The second coordinate y stays fixed. Membership of
the output r' in the tape space follows from its first projection. -/
theorem StreamProduct.prefixSections (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (_mask : sub S w) (test : RealTests w T) :
    ∃ A, RealTests w A ∧ ∀ r x y, Passes w A r → val u r x → val v r y →
      ∃ B, RealTests w B ∧ ∀ l, maps l w w → Passes w B l →
        ∃ x' r', FixedHead w l S x x' ∧ val u r' x' ∧ val v r' y ∧ Passes w T r' := by
  -- Transpose ((x,y),(l,c)) to ((x,l),(y,c)), splice (l,x), and project y.
  obtain ⟨_,mix⟩ := splicer H prod.swap S
  obtain ⟨_,ot,axes⟩ := prod.transpose H hw
  obtain ⟨_,oh,step⟩ := prod.openCoupling H hw prod mix.openMap prod.openProjection
  obtain ⟨_,of',comp⟩ := ot.after H oh
  obtain ⟨_,gu,read⟩ := doubleTests H hw test of' of'
  obtain ⟨A,ga,section'⟩ := prod.sections H hw ad gu
  refine ⟨A,ga,?_⟩
  intro r x y pass rx ry
  have gr := (typed prod.fst rx).1
  obtain ⟨_,gt,get⟩ := section' r gr pass
  obtain ⟨B,gb,right'⟩ := prod.sections H hw ad gt
  refine ⟨B,gb,?_⟩
  intro l gl pl
  obtain ⟨_,gc,ok⟩ := right' l gl pl
  obtain ⟨c,cw,pc⟩ := passRealTests H hw ad gc
  obtain ⟨s,sl,sc⟩ := prod.pair l c gl cw
  obtain ⟨q,qr,qs⟩ := prod.pair r s gr (typed prod.fst sl).1
  obtain ⟨i,ix,il⟩ := prod.pair x l (typed prod.fst rx).2 gl
  obtain ⟨j,jy,jc⟩ := prod.pair y c (typed prod.snd ry).2 cw
  obtain ⟨d,di,dj⟩ := prod.pair i j (typed prod.fst ix).1 (typed prod.fst jy).1
  have qd := (axes q d).mpr ⟨r,s,i,j,x,y,l,c,qr,qs,di,dj,rx,ry,sl,sc,ix,il,jy,jc⟩
  obtain ⟨x',ix'⟩ := total mix.openMap.fn (typed prod.fst ix).1
  obtain ⟨r',r'x,r'y⟩ := prod.pair x' y (typed mix.openMap.fn ix').2 (typed prod.snd ry).2
  have out := (comp q r').mpr ⟨d,qd,step d i j x' y r' di dj ix' jy r'x r'y⟩
  exact ⟨x',r',(mix.atPair il ix).mp ix',r'x,r'y,
    (read q r' r' out out ((get q s qr qs).mp ((ok s c sl sc).mp pc))).1⟩

#print axioms StreamProduct.prefixSections

end IU4102.Native
