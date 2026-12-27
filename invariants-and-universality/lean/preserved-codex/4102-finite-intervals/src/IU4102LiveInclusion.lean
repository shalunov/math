import IU4102VariableParent
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- Projection to logical symbols always reflects inclusion. The forward
direction needs matching of the previous rosters, including any addressed
parent. This also covers unaddressed and parentless slots. -/
theorem liveSuccessorHit (H : ZF V)
    {w a L W C E Q A G K M P D D' i j R S f f' t t' b b' m m' raw raw' : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (h : FixedHardware w a L C E W P A G K M) (ia : i ∈ a) (sj : succ j i)
    (pr : ReadPast w C i R) (ps : ReadPast w C i S)
    (rd : RawAddressData w a D) (rd' : RawAddressData w a D')
    (v : LiveSuccessor w C E A G K M P D i j R f t b m raw)
    (v' : LiveSuccessor w C E A G K M P D' i j S f' t' b' m' raw')
    (ph : PhysicalMaskAt w a L W i m raw) (ph' : PhysicalMaskAt w a L W i m' raw') :
    (hit E i f f' → hit E i b b') ∧
    ((∀ r s u, val R r s → val S r u → hit E r s u) → hit E i b b' → hit E i f f') := by
  have gs := rd.successor i j raw v.raw sj
  have gt := rd'.successor i j raw' v'.raw sj
  constructor
  · intro incl d x dx
    obtain ⟨U,du⟩ := total v.mask.1 (typed v.logical dx).1
    obtain ⟨k,kw,ku⟩ := maskAppears H hw lad h.spaced h.words ph (typed v.logical dx).1 du
    obtain ⟨p,kp⟩ := total v.ranked kw
    obtain ⟨l,q,lq,pq⟩ := incl k p kp
    obtain ⟨V',lv⟩ := total gt (typed v'.ranked lq).1
    obtain ⟨e,ev⟩ := logicalOrigin ph' lv
    obtain ⟨y,ey⟩ := total v'.logical (typed v'.mask.1 ev).1
    obtain ⟨_,_,test⟩ := liveChildComparison H hw ha lad tw h ia sj pr ps rd rd' v v' dx ey du ev ku lv kp lq
    exact ⟨e,y,ey,(test.mp pq).1⟩
  · intro early incl k p kp
    obtain ⟨U,ku⟩ := total gs (typed v.ranked kp).1
    obtain ⟨d,du⟩ := logicalOrigin ph ku
    obtain ⟨x,dx⟩ := total v.logical (typed v.mask.1 du).1
    obtain ⟨e,y,ey,xy⟩ := incl d x dx
    obtain ⟨V',ev⟩ := total v'.mask.1 (typed v'.logical ey).1
    obtain ⟨l,lw,lv,par⟩ := maskAtMatchingParent H hw ha lad tw h ia sj pr ps early ph'
      (typed v.ranked kp).1 (typed v'.logical ey).1 ev
    obtain ⟨q,lq⟩ := total v'.ranked lw
    obtain ⟨Z,iz,test⟩ := liveChildComparison H hw ha lad tw h ia sj pr ps rd rd' v v' dx ey du ev ku lv kp lq
    exact ⟨l,q,lq,test.mpr ⟨xy,par Z iz⟩⟩

def SuccessorChange (w a L W E B i j D b U : V) : Prop :=
  ∃ J t p, val B D J ∧ val J j t ∧ LogicalStageRaw w a L W E i j b t p ∧ ChangeAt a D i p U

def successorChangeF (w a L W E B i j D b U : Nat) : F :=
  ex (ex (ex (both (valF (B+3) (D+3) 2) (both (valF 2 (j+3) 1)
    (both (logicalStageRawF (w+3) (a+3) (L+3) (W+3) (E+3) (i+3) (j+3) (b+3) 1 0)
      (changeAtF (a+3) (D+3) (i+3) 0 (U+3)))))))

theorem successorChangeS (s : Nat → V) (w a L W E B i j D b U : Nat) :
    sat (successorChangeF w a L W E B i j D b U) s ↔
      SuccessorChange (s w) (s a) (s L) (s W) (s E) (s B) (s i) (s j) (s D) (s b) (s U) := by
  simp only [successorChangeF,SuccessorChange,exS,andS,valS,logicalStageRawS,changeAtS,push]

theorem FixedBank.successorChangeExists (H : ZF V)
    {w a L W C E P A G K M X B i j D b : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (ia : i ∈ a) (sj : succ j i) (dx : D ∈ X) (gb : RankedRoster w C i b) :
    ∃ U, U ∈ X ∧ ∀ U', SuccessorChange w a L W E B i j D b U' ↔ U' = U := by
  obtain ⟨J,dj⟩ := total h.family dx
  have ev := ((h.eval D J).mp dj).2
  obtain ⟨t,jt⟩ := total ev.1 (ha.1 i ia j (succMem sj))
  obtain ⟨p,gp,ep⟩ := actualLogicalStageRaw (E := E) (prev := t) H hw lad h.spaced h.words ia sj gb
  have rd := (h.raw D).mp dx
  obtain ⟨U,eu⟩ := changeAtExists H rd.family i p
  have fit : EntryFits w i p :=
    ⟨fun z => (z j (succMem sj)).elim,fun _ => gp,fun li => (li.2 ⟨j,sj⟩).elim⟩
  refine ⟨U,(h.raw U).mpr (changeAtTyped rd fit ((eu U).mpr rfl)),fun U' =>
    ⟨?_,fun e => ⟨J,t,p,dj,jt,(ep p).mpr rfl,(eu U').mpr e⟩⟩⟩
  rintro ⟨J',t',p',dj',jt',pl,ch⟩
  have e := unique h.family dj' dj
  subst J'
  have e := unique ev.1 jt' jt
  subst t'
  exact (eu U').mp (((ep p').mp pl) ▸ ch)

end IU4102.Native
