import IU4102FreeMaskRead
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem supplyFreeMask (H : ZF V)
    {w a L W C E S C' E' Q' d z t t' X I Y I' b c j F₀ F₁ k l U V' : V}
    (hw : omega w) (_lad : ladder w a L)
    (_sp : SpacedLadders w a L) (_wd : PhysicalWordBijections w a L W)
    (hd : ord d) (lad' : ladder w d S) (tw' : tower w d S C' E' Q')
    (sym : Letters w d S C' X I) (sym' : Letters w d S C' Y I')
    (bd : le b d) (cb : succ c b)
    (zw : z ∈ w) (zz : void z) (gf' : RankedRoster w C j F₁)
    (link : LetterLink w a L W E S E' d z t t' X I Y I' c j F₀ F₁)
    (mask : FreeMask w a L W S E' d z t X I b c j k U)
    (mask' : FreeMask w a L W S E' d z t' Y I' b c j l V')
    (top : rel E' d t t') (eq : LetterEq E' X I Y I' b k l) :
    SelectedMatch E j U V' F₀ F₁ := by
  intro r x ru rx
  obtain ⟨_,m,rm,v,kv,req⟩ := (mask r).mp ru
  obtain ⟨v',u,kv',lu,vu⟩ := eq.resolve_left (fun no => no.1 ⟨v,kv⟩)
  have ev := sym.unique H kv' kv
  subst v'
  have get : ∃ n, n ∈ w ∧ LetterMember S E' d z t' Y I' b c l n ∧ LetterEq E' X I Y I' c m n := by
    rcases req with ⟨flag,blank⟩|⟨h,y,hy,my⟩
    · exact ⟨z,zw,⟨u,lu,.inl ⟨flag.pass H hd lad' tw' top vu,blankZero zz⟩⟩,
        .inl ⟨blank,blankZero zz⟩⟩
    · have ty := successorDiagramRow H tw' bd cb
      have pair' := (successorRosterKernel H tw' bd cb ((ty v).mp (sym.letterCode kv))
        ((ty u).mp (sym'.letterCode lu))).mp vu
      obtain ⟨h',y',hy',yy'⟩ := pair'.1 h y hy
      obtain ⟨n,nw,ny⟩ := sym'.child hw lu (show CodeChild S b u h' c y' from .inl ⟨cb,hy'⟩)
      exact ⟨n,nw,⟨u,lu,.inr ⟨h',y',hy',ny⟩⟩,.inr ⟨y,y',my,ny,yy'⟩⟩
  obtain ⟨n,nw,mem,eq'⟩ := get
  obtain ⟨s,y,sn,sy,xy⟩ := link.2 top m n r x nw rm rx eq'
  exact ⟨s,y,(mask' s).mpr ⟨(typed gf' sy).1,n,sn,mem⟩,sy,xy⟩

def PairedMasks (E j F₀ F₁ U V' : V) : Prop :=
  SelectedMatch E j U V' F₀ F₁ ∧ SelectedMatch E j V' U F₁ F₀

def LocalTest (S E d z t t' X I Y J b k l : V) (p : Prop) : Prop :=
  (p → LetterEq E X I Y J b k l ∧ (Flagged S E d z t X I b k ↔ Flagged S E d z t' Y J b l)) ∧
    (rel E d t t' → LetterEq E X I Y J b k l → p)

theorem testFreeMasks (H : ZF V)
    {w a L W C E S C' E' Q' d z t t' X I Y I' b c j F₀ F₁ k l U V' : V}
    (hw : omega w) (lad : ladder w a L)
    (sp : SpacedLadders w a L) (wd : PhysicalWordBijections w a L W)
    (hd : ord d) (lad' : ladder w d S) (tw' : tower w d S C' E' Q')
    (sym : Letters w d S C' X I) (sym' : Letters w d S C' Y I')
    (bd : le b d) (cb : succ c b)
    (gf : RankedRoster w C j F₀) (gf' : RankedRoster w C j F₁)
    (link : LetterLink w a L W E S E' d z t t' X I Y I' c j F₀ F₁)
    (mask : FreeMask w a L W S E' d z t X I b c j k U)
    (mask' : FreeMask w a L W S E' d z t' Y I' b c j l V')
    (rev : LetterLink w a L W E S E' d z t' t Y I' X I c j F₁ F₀)
    (zw : z ∈ w) (zz : void z) :
    LocalTest S E' d z t t' X I Y I' b k l (PairedMasks E j F₀ F₁ U V') := by
  refine ⟨maskReflectPair H hw lad sp wd zz tw' sym sym' bd cb gf gf' link mask mask' rev,?_⟩
  intro top eq
  have top' := (towerEquiv H tw' lad' hd (.inr rfl)).2.1 t t' top
  have eq' := eq.swap (towerEquiv H tw' lad' hd bd)
  exact ⟨supplyFreeMask H hw lad sp wd hd lad' tw' sym sym' bd cb zw zz gf' link mask mask' top eq,
    supplyFreeMask H hw lad sp wd hd lad' tw' sym' sym bd cb zw zz gf rev mask' mask top' eq'⟩

theorem FreeMasks.read {w a L W S E d z t X I b c i j V₀ r k U : V}
    (bank : FreeMasks w a L W S E d z t X I b c i j V₀)
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (wd : PhysicalWordBijections w a L W) (rk : FreeSlot a L W i r k) (ru : val V₀ r U) :
    FreeMask w a L W S E d z t X I b c j k U := by
  obtain ⟨k',rk',m⟩ := bank.2 r U ru
  exact (freeSlotUnique hw lad sp wd rk' rk) ▸ m


end IU4102.Native
