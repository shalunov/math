import IU4102FreeTopRead
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem FlagMatch.reflect (H : ZF V) {w a d S C E Q U z J₀ t t' X I Y J : V}
    (left : FlagMatch w S E d z t t' X I Y J)
    (right : FlagMatch w S E d z t' t Y J X I) (hw : omega w) (hd : ord d)
    (pd : ¬ void d) (zz : void z) (lad : ladder w d S) (tw : tower w d S C E Q)
    (v : Letters w d S C X I) (v' : Letters w d S C Y J)
    (slots : ∀ i, le i d → lim i → ∀ n, LadderDomain S i n ↔ n ∈ w)
    (h : NamedLetters w d S U z J₀ t X I) (h' : NamedLetters w d S U z J₀ t' Y J)
    (ct : row C d t) (ct' : row C d t') (tri : ∀ n r, rel S d n r → TripleRank w a z r) :
    rel E d t t' := by
  by_cases next : ∃ b, succ b d
  · obtain ⟨b,bd⟩ := next
    have ty := successorDiagramRow H tw (.inr rfl) bd
    exact (successorRosterKernel H tw (.inr rfl) bd ((ty t).mp ct) ((ty t').mp ct')).mpr
      ⟨left.factor H hw hd zz lad tw v v' slots h h' ct ct' (.inr rfl) bd (.inl ⟨rfl,rfl,rfl⟩),
        right.factor H hw hd zz lad tw v' v slots h' h ct' ct (.inr rfl) bd (.inl ⟨rfl,rfl,rfl⟩)⟩
  · have ld : lim d := ⟨pd,next⟩
    apply (limitValueKernel H tw (.inr rfl) ld ct ct').mpr
    intro n r T T' nr nt nt'
    obtain ⟨b,br⟩ := tripleRankIsSucc H hw zz (tri n r nr)
    have sj := triplePredecessor H hw zz (tri n r nr) br
    have rd : le r d := .inl (ladderRankBelow lad nr)
    have ty := successorDiagramRow H tw rd br
    have ct₁ := ((limitDiagramRow tw (.inr rfl) ld t).mp ct).2 n r T nr nt
    have ct₂ := ((limitDiagramRow tw (.inr rfl) ld t').mp ct').2 n r T' nr nt'
    exact (successorRosterKernel H tw rd br ((ty T).mp ct₁) ((ty T').mp ct₂)).mpr
      ⟨left.factor H hw hd zz lad tw v v' slots h h' ct ct' rd br (.inr ⟨ld,n,nr,nt,nt',sj⟩),
       right.factor H hw hd zz lad tw v' v slots h' h ct' ct rd br (.inr ⟨ld,n,nr,nt',nt,sj⟩)⟩

theorem SlotReflect.extract (H : ZF V)
    {w a L W E S E' d z t t' X I Y I' b i F₀ F₁ C C' : V}
    (h : SlotReflect a L W E S E' d z t t' X I Y I' b i F₀ F₁) (hw : omega w) (lad : ladder w a L)
    (sp : SpacedLadders w a L) (wd : PhysicalWordBijections w a L W)
    (arr : Letters w d S C' X I)
    (src : RankedRoster w C i F₀) (tgt : RankedRoster w C i F₁)
    (inc : hit E i F₀ F₁) {k x : V} (kw : k ∈ w) (act : ActiveLetter X I b k x) :
    ∃ l y, ActiveLetter Y I' b l y ∧ rel E' b x y ∧
      (Flagged S E' d z t X I b k → Flagged S E' d z t' Y I' b l) := by
  obtain ⟨r,rw,rk⟩ := freeSlotSurjective (i := i) H hw lad sp wd kw
  obtain ⟨p,rp⟩ := total src rw
  obtain ⟨s,q,sq,eq⟩ := inc r p rp
  obtain ⟨l,sl⟩ := freeSlotTotal (i := i) hw lad sp wd (typed tgt sq).1
  obtain ⟨eq',flags⟩ := h k l r s p q rk sl rp sq eq
  obtain ⟨x',y,ax',ay,xy⟩ := eq'.resolve_left (fun no => no.1 ⟨x,act⟩)
  exact ⟨l,y,ay,(arr.unique H ax' act) ▸ xy,flags.mp⟩

def FreeLinks (w a L W E S E' d z t t' X I Y I' f J J' : V) : Prop :=
  ∀ b i F₀ F₁, val f b i → val J i F₀ → val J' i F₁ →
    LetterLink w a L W E S E' d z t t' X I Y I' b i F₀ F₁

theorem FixedDiagram.readFreeLinks (H : ZF V)
    {w a L C E Q W P A G K M X₀ B F' R Y₀ q O u v d f S C' E' Q' z g e D₀ U J₀ t t' X I Y I' J J' D D' : V}
    (h : FixedDiagram w a L C E Q W P A G K M X₀ B F' R Y₀ q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (free : FreeLadder w a L u v d f S) (tw' : tower w d S C' E' Q') (zz : void z)
    (dom : ∀ p, p ∈ U ↔ RankedCode C' d p)
    (tr : ∀ i n r, rel L i n r → TripleRank w a z r)
    (run : FreeRun w a L W u v d f S C' E' z g e D₀ U J₀ B t D X I J)
    (run' : FreeRun w a L W u v d f S C' E' z g e D₀ U J₀ B t' D' Y I' J')
    (early : meet R u D D')
    (p : FreeLinks w a L W E S E' d z t t' X I Y I' f J J')
    (p' : FreeLinks w a L W E S E' d z t' t Y I' X I f J' J) :
    rel E' d t t' ↔ meet R v D D' := by
  obtain ⟨uv,va,da⟩ := free.bounds
  have od := leOrd ha da
  have ord' := free.order
  have jb := ((h.eval D J).mp run.eval).2.1
  have jb' := ((h.eval D' J').mp run'.eval).2.1
  have pd : ¬ void d := strictTailPositive H uv ⟨od,f,ord'.dom,ord'.onto,ord'.mono⟩
  constructor
  · intro top i iv
    by_cases iu : i ∈ u
    · exact early i iu
    obtain ⟨b,bi⟩ := ord'.onto i iv iu
    have ia := subOfLe ha va i iv
    obtain ⟨F₀,if₀⟩ := total jb ia
    obtain ⟨F₁,if₁⟩ := total jb' ia
    obtain ⟨r,rD,rt,rd,rx,_⟩ := run.names
    obtain ⟨s,sD,st,sd,sy,_⟩ := run'.names
    obtain ⟨s₀,s₁⟩ := allDescendantsEquivalent H hw od free.ladder' tw' zz dom rd sd rx sy
      ((dom r).mpr ⟨d,t,.inr rfl,run.root,rt⟩) ⟨d,t,t',rt,st,top⟩
    have rev := (towerEquiv H tw' free.ladder' od (.inr rfl)).2.1 t t' top
    exact (h.cutRead ia run.eval run'.eval if₀ if₁).mpr
      ⟨(p b i F₀ F₁ bi if₀ if₁).surject hw lad h.spaced h.words (h.toFixedBank.typedAt run.eval if₀)
        s₀ run'.letters.numbers top,
       (p' b i F₁ F₀ bi if₁ if₀).surject hw lad h.spaced h.words (h.toFixedBank.typedAt run'.eval if₁)
        s₁ run.letters.numbers rev⟩
  · intro eq
    refine FlagMatch.reflect H ?_ ?_ hw od pd zz free.ladder' tw' run.letters run'.letters
      free.slots run.names run'.names run.root run'.root (fun n r nr => tr d n r ((free.top n r).mp nr))
    all_goals
      intro b k x bd kw act
      obtain ⟨i,bi⟩ := total ord'.dom bd
      have iv := (typed ord'.dom bi).2.1
      have ia := subOfLe ha va i iv
      obtain ⟨F₀,if₀⟩ := total jb ia
      obtain ⟨F₁,if₁⟩ := total jb' ia
      have match' := (h.cutRead ia run.eval run'.eval if₀ if₁).mp (eq i iv)
      have g₀ := h.toFixedBank.typedAt run.eval if₀
      have g₁ := h.toFixedBank.typedAt run'.eval if₁
    · exact (p b i F₀ F₁ bi if₀ if₁).1.extract H hw lad h.spaced h.words run.letters g₀ g₁ match'.1 kw act
    · exact (p' b i F₁ F₀ bi if₁ if₀).1.extract H hw lad h.spaced h.words run'.letters g₁ g₀ match'.2 kw act

end IU4102.Native
