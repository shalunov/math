import IU4102OffsetPack
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- The same internally defined translation works at every height below a,
including limit heights. It is constructed anew on each whole prefix class. -/
theorem FixedDiagram.properOffsetCoding (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (td : tail u v d) (da : d ∈ a) :
    RelativeCoding X R C E u v d := by
  intro Z cl
  have ua := subOfLe ha va u uv
  have zx := classMembers cl
  obtain ⟨T,hist⟩ := h.offsetHistory H hw ad ha cnt lad tw ua cl
  obtain ⟨od,f,gf,onto,mon⟩ := td
  obtain ⟨U,gu,types,read⟩ := hist.transposeBank H ha va od gf onto mon
  obtain ⟨m,gm,em⟩ := packOffsetBank H hw ha lad tw cnt da h.layout.omegaSlots gu types
  refine ⟨m,gm,?_⟩
  intro D D' x y dx dy
  have dz := (typed gm dx).1
  have dz' := (typed gm dy).1
  obtain ⟨J,dj⟩ := total h.family (zx D dz)
  obtain ⟨J',dj'⟩ := total h.family (zx D' dz')
  have one {b r : V} (br : val f b r) : rel R r D D' ↔ EvaluatedMatch U E b D D' := by
    have ra := subOfLe ha va r (typed gf br).2.1
    have bd := (typed gf br).1
    obtain ⟨l,rl⟩ := total hist.1 ra
    obtain ⟨gl,el'⟩ := hist.read H rl (restrictTail H (leOrd ha va) od gf onto mon br)
    obtain ⟨g,jg⟩ := total ((h.eval D J).mp dj).2.1 ra
    obtain ⟨g',jg'⟩ := total ((h.eval D' J').mp dj').2.1 ra
    have gg := h.toFixedBank.typedAt dj jg
    have gg' := h.toFixedBank.typedAt dj' jg'
    have atSlots {p p' s s' : V} (dp : val U D p) (dp' : val U D' p')
        (bs : val p b s) (bs' : val p' b s') :
        rel R r D D' ↔ hit E b s s' ∧ hit E b s' s := by
      have ds := read D p b r l s dp br rl bs
      have ds' := read D' p' b r l s' dp' br rl bs'
      exact (h.cutRead ra dj dj' jg jg').trans (and_congr
        (alignedHit gg gg' gl el' dj dj' jg jg' ds ds')
        (alignedHit gg' gg gl el' dj' dj jg' jg ds' ds))
    constructor
    · intro e
      obtain ⟨p,dp⟩ := total gu dz
      obtain ⟨p',dp'⟩ := total gu dz'
      obtain ⟨s,bs⟩ := total (types D p dp).1 bd
      obtain ⟨s',bs'⟩ := total (types D' p' dp').1 bd
      exact ⟨p,p',s,s',dp,dp',bs,bs',(atSlots dp dp' bs bs').mp e⟩
    · rintro ⟨p,p',s,s',dp,dp',bs,bs',eq⟩
      exact (atSlots dp dp' bs bs').mpr eq
  rw [em D D' x y dx dy]
  constructor
  · intro eq b bd
    obtain ⟨r,br⟩ := total gf bd
    exact (one br).mp (eq r (typed gf br).2.1)
  · intro eq r rv
    by_cases ru : r ∈ u
    · obtain ⟨D₀,d₀,ed⟩ := cl
      obtain ⟨dX,ed₁⟩ := (ed D).mp dz
      obtain ⟨dX',ed₂⟩ := (ed D').mp dz'
      have e := h.equivalence (ha.1 u ua) (show sub X X from fun _ e => e)
      exact e.2.2 D D₀ D' dX d₀ dX' (e.2.1 D₀ D d₀ dX ed₁) ed₂ r ru
    · obtain ⟨b,br⟩ := onto r rv ru
      exact (one br).mpr (eq b (typed gf br).1)

theorem FixedDiagram.infiniteUpper (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) :
    InfiniteUpper w a X R C E := by
  intro u v d uv va td _ ne
  have dv := (lengthLe H (leOrd ha va) td).resolve_right ne
  exact h.properOffsetCoding H hw ad ha cnt lad tw uv va td (subOfLe ha va d dv)

end IU4102.Native
