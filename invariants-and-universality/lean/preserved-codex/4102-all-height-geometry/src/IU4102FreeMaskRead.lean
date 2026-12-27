import IU4102FreeRecovery
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def PointsTo (w E' S d z t t' X I Y I' b c k l : V) : Prop :=
  ∀ m, m ∈ w → LetterMember S E' d z t X I b c k m →
    ∃ n, n ∈ w ∧ LetterMember S E' d z t' Y I' b c l n ∧ LetterEq E' X I Y I' c m n

theorem projectFreeMask (H : ZF V)
    {w a L W C E S E' d z t t' X I Y I' b c j F₀ F₁ k l U V' : V}
    (hw : omega w) (lad : ladder w a L)
    (sp : SpacedLadders w a L) (wd : PhysicalWordBijections w a L W)
    (gf : RankedRoster w C j F₀) (_gf' : RankedRoster w C j F₁)
    (link : LetterLink w a L W E S E' d z t t' X I Y I' c j F₀ F₁)
    (mask : FreeMask w a L W S E' d z t X I b c j k U)
    (mask' : FreeMask w a L W S E' d z t' Y I' b c j l V')
    (sel : SelectedMatch E j U V' F₀ F₁) :
    PointsTo w E' S d z t t' X I Y I' b c k l := by
  intro m mw mem
  obtain ⟨r,rw,rm⟩ := freeSlotSurjective (i := j) H hw lad sp wd mw
  obtain ⟨x,rx⟩ := total gf rw
  obtain ⟨s,y,sv,sy,xy⟩ := sel r x ((mask r).mpr ⟨rw,m,rm,mem⟩) rx
  obtain ⟨sw,n,sn,mem'⟩ := (mask' s).mp sv
  exact ⟨n,freeSlotWord hw lad sp wd sw sn,mem',(link.1 m n r s x y rm sn rx sy xy).1⟩

theorem PointsTo.read (H : ZF V)
    {w d S C E Q z t t' X I Y J b c k l : V}
    (p : PointsTo w E S d z t t' X I Y J b c k l) (hw : omega w)
    (zz : void z) (sym : Letters w d S C X I) (sym' : Letters w d S C Y J)
    (tw : tower w d S C E Q) (bd : le b d) (cb : succ c b) :
    (∀ x, ActiveLetter X I b k x → ∃ y, ActiveLetter Y J b l y ∧ hit E c x y) ∧
      (Flagged S E d z t X I b k → Flagged S E d z t' Y J b l) := by
  have pick {x r u : V} (ax : ActiveLetter X I b k x) (ru : val x r u) :
      ∃ y, ActiveLetter Y J b l y ∧ ∃ s v, val y s v ∧ rel E c u v := by
    obtain ⟨m,mw,mu⟩ := sym.child hw ax (show CodeChild S b x r c u from .inl ⟨cb,ru⟩)
    obtain ⟨n,_,⟨y,ay,q⟩,eq⟩ := p m mw ⟨x,ax,.inr ⟨r,u,ru,mu⟩⟩
    rcases q with ⟨_,blank⟩|⟨s,v,sv,nv⟩
    · exact (eq.blank.mpr blank ⟨u,mu⟩).elim
    · exact ⟨y,ay,s,v,sv,(sym.eqActive H sym' mu nv).mp eq⟩
  constructor
  · intro x ax
    obtain ⟨r,rw,_⟩ := hw.1.1
    obtain ⟨u,ru⟩ := total ((successorDiagramRow H tw bd cb x).mp (sym.letterCode ax)) rw
    obtain ⟨y,ay,_⟩ := pick ax ru
    refine ⟨y,ay,?_⟩
    intro s v sv
    obtain ⟨y',ay',r',u',ru',e⟩ := pick ax sv
    exact ⟨r',u',(sym'.unique H ay' ay) ▸ ru',e⟩
  · rintro ⟨s,x,ax,flag⟩
    obtain ⟨m,mw,zm⟩ := hw.1.1
    have zw : z ∈ w := (emptyEq H zm zz) ▸ mw
    obtain ⟨n,_,⟨y,ay,q⟩,eq⟩ := p z zw ⟨x,ax,.inl ⟨flag,blankZero zz⟩⟩
    rcases q with ⟨flag',_⟩|⟨_,v,_,nv⟩
    · exact ⟨s,y,ay,flag'⟩
    · exact (eq.blank.mp (blankZero zz) ⟨v,nv⟩).elim

theorem maskReflectPair (H : ZF V)
    {w a L W C E S C' E' Q' d z t t' X I Y I' b c j F₀ F₁ k l U V' : V}
    (hw : omega w) (lad : ladder w a L)
    (sp : SpacedLadders w a L) (wd : PhysicalWordBijections w a L W)
    (zz : void z) (tw' : tower w d S C' E' Q')
    (sym : Letters w d S C' X I) (sym' : Letters w d S C' Y I')
    (bd : le b d) (cb : succ c b)
    (gf : RankedRoster w C j F₀) (gf' : RankedRoster w C j F₁)
    (link : LetterLink w a L W E S E' d z t t' X I Y I' c j F₀ F₁)
    (mask : FreeMask w a L W S E' d z t X I b c j k U)
    (mask' : FreeMask w a L W S E' d z t' Y I' b c j l V')
    (rev : LetterLink w a L W E S E' d z t' t Y I' X I c j F₁ F₀)
    (sel : SelectedMatch E j U V' F₀ F₁ ∧ SelectedMatch E j V' U F₁ F₀) :
    LetterEq E' X I Y I' b k l ∧ (Flagged S E' d z t X I b k ↔ Flagged S E' d z t' Y I' b l) := by
  have fw := (projectFreeMask H hw lad sp wd gf gf' link mask mask' sel.1).read
    H hw zz sym sym' tw' bd cb
  have bw := (projectFreeMask H hw lad sp wd gf' gf rev mask' mask sel.2).read
    H hw zz sym' sym tw' bd cb
  refine ⟨?_,fw.2,bw.2⟩
  by_cases active : ∃ x, ActiveLetter X I b k x
  · obtain ⟨x,ax⟩ := active
    obtain ⟨y,ay,h⟩ := fw.1 x ax
    obtain ⟨x',ax',h'⟩ := bw.1 y ay
    have e := sym.unique H ax' ax
    subst x'
    have ty := successorDiagramRow H tw' bd cb
    exact .inr ⟨x,y,ax,ay,(successorRosterKernel H tw' bd cb
      ((ty x).mp (sym.letterCode ax)) ((ty y).mp (sym'.letterCode ay))).mpr ⟨h,h'⟩⟩
  · refine .inl ⟨active,?_⟩
    rintro ⟨y,ay⟩
    obtain ⟨x,ax,_⟩ := bw.1 y ay
    exact active ⟨x,ax⟩

end IU4102.Native
