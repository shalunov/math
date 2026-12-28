import IU4102OuterSeed
import IU4102JointTransport
import IU4102EditRow
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D B T Y m n u : V}
variable {priv₀ local₀ local₂ : Prop}

/-- At a shared lower slot, a middle class without a partner reads
its own class number from the background. -/
def FreeCentre (i c p q T B : V) : Prop :=
  ∀ m n u, val p m u → Incident c n → ¬ Incident q u → (LinkBit B i m n ↔ LinkBit T i u n)

def freeCentreF (i c p q T B : Nat) : F :=
  .all (.all (.all (.imp (valF (p+3) 2 0) (.imp (incidentF (c+3) 1)
    (.imp (.imp (incidentF (q+3) 0) .bot)
      (iffF (linkBitF (B+3) (i+3) 2 1) (linkBitF (T+3) (i+3) 0 1)))))))

theorem freeCentreS (s : Nat → V) (i c p q T B : Nat) :
    sat (freeCentreF i c p q T B) s ↔
      FreeCentre (s i) (s c) (s p) (s q) (s T) (s B) := by
  simp only [freeCentreF,FreeCentre,sat,valS,incidentS,Not,iffS,linkBitS,push]

theorem WingBit.unpaired
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (mu : val p₀ m u) (inc : Incident c₀ n) (free : ¬ Incident q₀ u) :
    WingBit D T i c₃ c₀ p₂ p₀ q₂ q₀ m n ↔ LinkBit T i u n := by
  have miss : ¬ ∃ b, MemberPair p₂ p₀ q₂ q₀ b m := by
    rintro ⟨_,_,v,_,mv,t,_,tv⟩
    exact free ⟨t,unique mid.classes.labels mv mu ▸ tv⟩
  constructor
  · rintro ⟨_,_,_,mv,h⟩
    have loose := h.resolve_left fun ⟨b,pair',_⟩ => miss ⟨b,pair'⟩
    exact unique mid.classes.labels mv mu ▸ loose.2
  intro link
  obtain ⟨t,tn⟩ := inc
  obtain ⟨r,tr⟩ := total wing.common.labels (typed mid.common.labels tn).1
  exact ⟨r,u,⟨t,tr,tn⟩,mu,.inr ⟨miss,link⟩⟩

/-- The cross constraints and the background together determine every
incident link, including those not mentioned by any cross constraint. -/
theorem FreeCentre.pins
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (pair' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D B)
    (free : FreeCentre i c₀ p₀ q₀ T B) (mw : m ∈ w) (inc : Incident c₀ n) :
    LinkBit B i m n ↔ WingBit D T i c₃ c₀ p₂ p₀ q₂ q₀ m n := by
  obtain ⟨u,mu⟩ := total mid.classes.labels mw
  by_cases used : Incident q₀ u
  · obtain ⟨s,su⟩ := used
    obtain ⟨v,sv⟩ := total wing.sharedClasses.labels (typed mid.sharedClasses.labels su).1
    obtain ⟨b,bv⟩ := wing.classes.covers v (typed wing.sharedClasses.labels sv).2
    obtain ⟨t,tn⟩ := inc
    obtain ⟨r,tr⟩ := total wing.common.labels (typed mid.common.labels tn).1
    have mem : MemberPair p₂ p₀ q₂ q₀ b m := ⟨v,u,bv,mu,s,sv,su⟩
    have sh : SharedIndex c₃ c₀ r n := ⟨t,tr,tn⟩
    exact (pair'.2.2.2.2.1 b m r n mem sh).symm.trans
      (WingBit.cross wing mid pair'.2.2.1 mem sh)
  exact (free m n u mu inc used).trans (WingBit.unpaired wing mid mu inc used).symm

theorem freeCentreOfWingBits
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (bits : ∀ m n, m ∈ w → Incident c₀ n →
      (LinkBit B i m n ↔ WingBit D T i c₃ c₀ p₂ p₀ q₂ q₀ m n)) :
    FreeCentre i c₀ p₀ q₀ T B := by
  intro m n u mu inc no
  exact (bits m n (typed mid.classes.labels mu).1 inc).trans (WingBit.unpaired wing mid mu inc no)

structure CentrePatch (w a i c₃ c₀ p₂ p₀ q₂ q₀ D T B Y : V) : Prop where
  raw : RawAddressData w a Y
  outside : OffSplit i B Y
  below : RawBelow B Y i
  incident : ∀ m n, m ∈ w → Incident c₀ n →
    (LinkBit Y i m n ↔ WingBit D T i c₃ c₀ p₂ p₀ q₂ q₀ m n)
  other : ∀ m n, ¬ Incident c₀ n → (LinkBit Y i m n ↔ LinkBit B i m n)
  classes : ClassBits Y i c₀ p₀
  cross : CrossBits D Y i c₃ c₀ p₂ p₀ q₂ q₀
  free : FreeCentre i c₀ p₀ q₀ T Y

theorem patchCentre (H : ZF V) (ki : succ k i) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rb : RawAddressData w a B) (bits : ClassBits D i c₃ p₂) (T : V) :
    ∃ Y, CentrePatch w a i c₃ c₀ p₂ p₀ q₂ q₀ D T B Y := by
  obtain ⟨Y,ry,out,read⟩ := editLinks H ki rb
    (fun m n => WingBit D T i c₃ c₀ p₂ p₀ q₂ q₀ m n ∨ ¬ Incident c₀ n ∧ LinkBit B i m n)
    (alt (wingBitF 4 5 6 7 8 9 10 11 12 2 0)
      (both (.imp (incidentF 8 0) .bot) (linkBitF 13 6 2 0)))
    (push D (push T (push i (push c₃ (push c₀ (push p₂ (push p₀ (push q₂ (push q₀ fun _ => B)))))))))
    (by intros; simp only [orS,wingBitS,andS,sat,incidentS,Not,linkBitS,push])
    (fun no => (no ia).elim)
  have pin (m n : V) (mw : m ∈ w) (inc : Incident c₀ n) :
      LinkBit Y i m n ↔ WingBit D T i c₃ c₀ p₂ p₀ q₂ q₀ m n := by
    obtain ⟨s,sn⟩ := id inc
    exact (read m n mw (typed mid.common.labels sn).2).trans
      ⟨fun h => h.resolve_right (fun bad => bad.1 inc),Or.inl⟩
  refine ⟨Y,ry,out,fun r ri => out r (fun eq => noSelfMem H i (eq ▸ ri)),pin,
    ?_,?_,?_,freeCentreOfWingBits wing mid pin⟩
  · intro m n no
    constructor
    · rintro ⟨v,⟨f,df,mv⟩,nv⟩
      have type' := typed (ry.roster df) mv
      have hit := (read m n type'.1 (type'.2.2.1 _ ki _ nv)).mp ⟨v,⟨f,df,mv⟩,nv⟩
      exact (hit.resolve_left (fun h => no h.incident)).2
    rintro ⟨v,⟨f,df,mv⟩,nv⟩
    have type' := typed (rb.roster df) mv
    exact (read m n type'.1 (type'.2.2.1 _ ki _ nv)).mpr (.inr ⟨no,v,⟨f,df,mv⟩,nv⟩)
  · rintro m r n group ⟨s,sn,_⟩
    have inc : Incident c₀ n := ⟨s,sn⟩
    obtain ⟨mw,rw⟩ := InGroup.types mid.classes m r group
    obtain ⟨u,mu,ru⟩ := id group
    exact (pin m n mw inc).trans
      (Iff.trans ⟨WingBit.copy mid.classes.labels group,WingBit.copy mid.classes.labels ⟨u,ru,mu⟩⟩
        (pin r n rw inc).symm)
  intro b m r n mem sh
  obtain ⟨s,_,sn⟩ := id sh
  exact (WingBit.cross wing mid bits mem sh).trans
    (pin m n (mem.types wing.classes mid.classes).2 ⟨s,sn⟩).symm

/-- The lower agreement and the wing constraints are the only data
needed to extend the new incident links to a typed pair. -/
theorem CentrePatch.typedPair (ki : succ k i)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (patch : CentrePatch w a i c₃ c₀ p₂ p₀ q₂ q₀ D T B Y)
    (pre : RawBelow D B k) (share : SharedData D B k c₃ c₀)
    (bits : ClassBits D i c₃ p₂) (extra : ExtraBits D j p₂ q₂ e₂) :
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D Y := by
  refine ⟨fun r rk f => (pre r rk f).trans (patch.below _ ((ki _).mpr (.inl rk)) f),
    fun m n sh x => (share m n sh x).trans (relReplace (patch.below k (succMem ki)) n x),
    bits,patch.classes,patch.cross,extra,?_⟩
  rintro m n b ⟨u,mu,nu⟩ _
  cases mid.extra.unique (fun h => h.1 trivial) m n u mu nu
  exact Iff.rfl

/-- In the realized triple the incident bits are read directly from
the middle mask. Away from k, agreement of the wing up to l transfers
those bits to the other typed pair. -/
theorem FreeCentre.protectFromWingBits (H : ZF V) {l D₀ D₂ : V}
    (ki : succ k i) (il : i ∈ l)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (pair' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D B)
    (free : FreeCentre i c₀ p₀ q₀ T B)
    (actual : ∀ m n, m ∈ w → Incident c₀ n →
      (LinkBit D₂ i m n ↔ WingBit D₀ T i c₃ c₀ p₂ p₀ q₂ q₀ m n))
    (left : ∀ r, r ∈ l → r ≠ k → ∀ g, val D₀ r g ↔ val D r g)
    (low : RawBelow D₂ B k) : Protected w k i l c₀ D₀ D₂ D B := by
  have rank : SameSplit i D₀ D :=
    left i il (by intro h; subst i; exact noSelfMem H k (succMem ki))
  refine ⟨left,low,?_⟩
  intro m n mw inc
  refine (actual _ _ mw inc).trans (Iff.trans ?_ (free.pins wing mid pair' mw inc).symm)
  simp only [WingBit,rank.links]

#print axioms FreeCentre.protectFromWingBits
#print axioms freeCentreS
#print axioms WingBit.unpaired
#print axioms FreeCentre.pins
#print axioms freeCentreOfWingBits
#print axioms patchCentre
#print axioms CentrePatch.typedPair
end IU4102.Native
