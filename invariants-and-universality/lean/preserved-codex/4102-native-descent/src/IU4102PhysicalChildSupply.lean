import IU4102SuccessorMaskBank
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem appendIsPast (H : ZF V) {w h n d t : V} (hh : maps h n w) (ap : appendAt h n d t) :
    past t n h := by
  intro p
  constructor
  · intro ph
    obtain ⟨m,y,mn,_,py⟩ := hh.1 p ph
    exact ⟨(ap p).mpr (.inl ph),m,mn,y,py⟩
  · rintro ⟨pt,m,mn,y,py⟩
    exact ((ap p).mp pt).elim id fun pd => (irr H n ((pairInj py pd).1 ▸ mn)).elim

/-- For every real previous physical slot m and every specified
logical mask U there is a genuine child slot with both the prescribed
U and exactly m as its original word parent. No slot-surjectivity
over the semantic value or compatibility with a false parent-blind
full rank code is used. -/
theorem physicalChildMaskFromParent (H : ZF V)
    {w a L W i l n q r m b S D U digit : V}
    (hw : omega w) (bank : PhysicalWordBijections w a L W) (la : l ∈ a)
    (nw : n ∈ w) (qw : q ∈ w) (sq : succ q n)
    (ni : rel L l n i) (nr : rel L l q r) (mw : m ∈ w)
    (ib : val W i b) (mask : ChildMaskGraph w b S n D)
    (dw : digit ∈ w) (dU : val S digit U) :
    ∃ k, k ∈ w ∧ PhysicalParent w a L W i k r m ∧ val D k U := by
  obtain ⟨ell,_,se⟩ := hw.1.2 n nw
  obtain ⟨e,ie,ge,_,_⟩ := bank.slots l n i ell la ni se
  obtain ⟨e',ie',ge',on',_⟩ := bank.slots l q r n la nr sq
  obtain ⟨h,hm⟩ := on' m mw
  have ee := bank.distinct i e b ie ib
  subst e
  obtain ⟨t,k,ap,tk,kU⟩ := childMaskEveryPhysicalParent H se ge mask (typed ge' hm).1 dw dU
  exact ⟨k,(typed ge tk).2,⟨n,q,t,h,b,e',⟨l,la,nw,qw,sq,ni,nr⟩,ib,tk,
    appendIsPast H (typed ge' hm).1 ap,ie',hm⟩,kU⟩

theorem physicalChildMaskFromPlan (H : ZF V)
    {w a L W i l n q r m b S D U digit P : V}
    (hw : omega w) (bank : PhysicalWordBijections w a L W) (la : l ∈ a)
    (nw : n ∈ w) (qw : q ∈ w) (sq : succ q n)
    (ni : rel L l n i) (nr : rel L l q r) (mw : m ∈ w)
    (ib : val W i b) (mask : ChildMaskGraph w b S n D) (dw : digit ∈ w) (dU : val S digit U)
    (plan : ∀ k t v, ParentCoord P k t v ↔ PhysicalParent w a L W i k t v) :
    ∃ k, k ∈ w ∧ ParentCoord P k r m ∧ val D k U := by
  obtain ⟨k,kw,par,km⟩ := physicalChildMaskFromParent H hw bank la nw qw sq ni nr mw ib mask dw dU
  exact ⟨k,kw,(plan k r m).mpr par,km⟩

end IU4102.Native
