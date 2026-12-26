import IU4102MessagePath
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The raw path chooses its digits once, internally. Every target
rank bound is met simultaneously by actual scheduled rungs, while
the same fixed earlier physical word and reserved header survive. -/
theorem actualCofinalMessagePath (H : ZF V)
    {w a L M p₀ d header dflt B : V} {D : V → Prop}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (dom : ∀ n, LadderDomain L a n ↔ n ∈ w) (gM : maps M w a)
    (pre : maps p₀ d w) (dw : d ∈ w) (hw' : header ∈ w) (fw : dflt ∈ w)
    (gB : graph B D (el w)) :
    ∃ K p, maps K w w ∧ inj K ∧ maps p w w ∧ past p d p₀ ∧ val p d header ∧
      (∀ n k, val K n k → d ∈ k ∧ ∀ t, val M n t → ∃ r, rel L a k r ∧ le t r) ∧
      (∀ n k y, val K n k → val B n y → val p k y) ∧
      ∀ k, k ∈ w → d ∈ k → (¬ ∃ x, ScheduledDigit K B k x) → val p k dflt := by
  obtain ⟨K,gK,iK,_,time⟩ := actualCofinalMessageSlots H hw ha la lad dom gM dw
  obtain ⟨p,gp,pread⟩ := actualScheduledMessagePath H hw pre dw hw' fw gB iK
  obtain ⟨fixed,mark,sched,unused⟩ := scheduledMessagePathReads H hw dw pre gK gB gp
    (fun n k nk => (time n k nk).1) pread
  exact ⟨K,p,gK,iK,gp,fixed,mark,time,sched,unused⟩

/-- A requested digit read from the actual physical limit path gives
the literal chosen mask at that rung's node, not an assumed image
law or parent-independent entire code. -/
theorem actualPathMaskRead (_H : ZF V)
    {w a L W R i p f n j b S D digit U x : V}
    (_hw : omega w) (lad : ladder w a L) (hW : PhysicalWordBank w L i W)
    (out : PathOutput w L W R i p f) (nj : rel L i n j)
    (wb : val W j b) (mask : ChildMaskGraph w b S n D)
    (pnd : val p n digit) (dU : val S digit U) (nx : val f n x) :
    ∃ g k, val R j g ∧ val g k x ∧ val D k U := by
  obtain ⟨_,j',t,b',g,k,nj',⟨ell,_,se,pref⟩,wb',bk,jg,gx⟩ := (out.2 n x).mp nx
  have e := ladderRankUnique lad nj' nj
  subst j'
  have e := hW.distinct j b' b wb' wb
  subst b'
  obtain ⟨b₀,wb₀,gb₀⟩ := hW.wordSlots n j ell nj se
  have e := hW.distinct j b₀ b wb₀ wb
  subst b₀
  have d' := (valPast pref).mpr ⟨succMem se,pnd⟩
  exact ⟨g,k,jg,gx,childMaskAtPhysicalWord gb₀ bk mask d' dU⟩

/-- The cofinal logical message is physically bound to the exact
mask-selected child as seen by the preserved raw address evaluator.
At each scheduled term the attained physical rung rank satisfies
the original requested lower bound. -/
theorem actualScheduledMaskRead (H : ZF V)
    {w a L W R raw i path f K B M n k t digit U x : V}
    (hw : omega w) (lad : ladder w a L) (hW : PhysicalWordBank w L i W)
    (out : PathOutput w L W R i path f) (nk : val K n k)
    (time : ∀ n k t, val K n k → val M n t → ∃ r, rel L i k r ∧ le t r)
    (schedule : ∀ n k y, val K n k → val B n y → val path k y)
    (nt : val M n t) (nd : val B n digit) (kx : val f k x)
    (supply : ∀ r, rel L i k r → ∃ b S D, val W r b ∧ val raw r D ∧ ChildMaskGraph w b S k D ∧ val S digit U) :
    ∃ r D g l, rel L i k r ∧ le t r ∧ val raw r D ∧ val R r g ∧ val g l x ∧ val D l U := by
  obtain ⟨r,kr,tr⟩ := time n k t nk nt
  obtain ⟨b,S,D,rb,rD,mask,dU⟩ := supply r kr
  obtain ⟨g,l,rg,lx,lU⟩ := actualPathMaskRead H hw lad hW out kr rb mask (schedule n k digit nk nd) dU kx
  exact ⟨r,D,g,l,kr,tr,rD,rg,lx,lU⟩

/-- The same-original nominal join: the mask graph at the marked
physical rung is taken from the supplied actual raw data graph. A
separate logical bank supplies the requested digit's mask, but
the checked raw mask representation does the actual readback. -/
theorem actualScheduledMaskReadFromRaw (H : ZF V)
    {w a L W R raw Logic i path f K B M n k t digit U x : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (space : SpacedLadders w a L)
    (hW : PhysicalWordBank w L i W) (ia : i ∈ a) (data : RawAddressData w a raw)
    (link : ∀ r D, val raw r D → (∃ q, succ q r) → SuccessorMaskAt w a L W Logic r D)
    (rungs : ∀ r, rel L i k r → ∃ q, succ q r)
    (need : ∀ r S, rel L i k r → val Logic r S → val S digit U)
    (out : PathOutput w L W R i path f) (nk : val K n k)
    (time : ∀ n k t, val K n k → val M n t → ∃ r, rel L i k r ∧ le t r)
    (schedule : ∀ n k y, val K n k → val B n y → val path k y)
    (nt : val M n t) (nd : val B n digit) (kx : val f k x) :
    ∃ r D g l, rel L i k r ∧ le t r ∧ val raw r D ∧ val R r g ∧ val g l x ∧ val D l U := by
  refine actualScheduledMaskRead H hw lad hW out nk time schedule nt nd kx ?_
  intro r kr
  have ra := ha.1 i ia r (ladderRankBelow lad kr)
  obtain ⟨D,rD⟩ := total data.family ra
  rcases link r D rD (rungs r kr) with ⟨i',k',b,S,⟨i'a,k'r⟩,rb,rS,mask⟩|⟨no,_⟩
  · obtain ⟨_,e'⟩ := space.noOverlap i' i k' k r i'a ia k'r kr
    subst k'
    exact ⟨b,S,D,rb,rD,mask,need r S kr rS⟩
  · exact (no ⟨i,k,ia,kr⟩).elim

end IU4102.Native
