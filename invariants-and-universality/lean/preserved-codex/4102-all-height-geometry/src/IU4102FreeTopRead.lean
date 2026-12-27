import IU4102FreeRoot
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem NamedLetters.root {w d S U z J₀ t X I : V} (h : NamedLetters w d S U z J₀ t X I) :
    ∃ p, p ∈ X ∧ pair p d t := by
  obtain ⟨p,_,pt,run,desc,_⟩ := h
  exact ⟨p,(desc p).mpr (descendantRoot run),pt⟩

theorem NamedLetters.unstep (H : ZF V) {w d S C E Q U z J₀ t X I c y : V}
    (h : NamedLetters w d S U z J₀ t X I) (hw : omega w) (zz : void z)
    (lad : ladder w d S) (tw : tower w d S C E Q)
    (a : Letters w d S C X I) (_cd : le c d) (source : ∃ p, p ∈ X ∧ pair p c y) :
    (c = d ∧ y = t) ∨
    ∃ b x n, (∃ q, q ∈ X ∧ pair q b x) ∧ c ∈ b ∧ CodeChild S b x n c y := by
  obtain ⟨p,px,pc⟩ := source
  obtain ⟨q,D,qt,run,desc,_⟩ := h
  obtain ⟨n,V₀,nv,pv⟩ := (desc p).mp px
  rcases natCases H hw n (typed run.1 nv).1 with zn|⟨m,mw,mn⟩
  · have e := emptyEq H zn zz
    subst n
    obtain ⟨T,zt,et⟩ := run.2.1
    have pq := ((et p).mp ((unique run.1 nv zt) ▸ pv)).elim id id
    subst p
    exact .inl (pairInj pc qt)
  · obtain ⟨T,mt⟩ := total run.1 mw
    obtain ⟨_,r,rt,b,x,j,y',l,rb,pj,ch⟩ := (run.2.2 m n T V₀ mn mt nv p).mp pv
    obtain ⟨ec,ey⟩ := pairInj pj pc
    subst j; subst y'
    have rx := (desc r).mpr ⟨m,T,mt,rt⟩
    obtain ⟨bd,cx⟩ := a.code r b x rx rb
    have cb := (codeChildTyped H lad tw bd cx ch).1
    exact .inr ⟨b,x,l,⟨r,rx,rb⟩,cb,ch⟩

theorem NamedLetters.direct (H : ZF V) {w d S C E Q U z J₀ t X I b l y : V}
    (h : NamedLetters w d S U z J₀ t X I) (hw : omega w) (hd : ord d)
    (zz : void z) (lad : ladder w d S) (tw : tower w d S C E Q)
    (a : Letters w d S C X I) (bd : succ b d) (act : ActiveLetter X I b l y) :
    ∃ n, val t n y := by
  obtain ⟨_,_,p,px,pb,_⟩ := act
  have ne : b ≠ d := by intro e; subst b; exact noSelfMem H d (succMem bd)
  obtain ⟨c,x,n,occ,bc,ch⟩ := (h.unstep H hw zz lad tw a (.inl (succMem bd))
    ⟨p,px,pb⟩).resolve_left (fun e => ne e.1)
  have eq : c = d := by
    obtain ⟨r,rx,rc⟩ := occ
    refine (a.code r c x rx rc).1.resolve_left ?_
    intro cd
    rcases (bd c).mp cd with cb|e
    · exact noSelfMem H c ((ordMember hd cd).1 b bc c cb)
    · exact noSelfMem H b (e ▸ bc)
  subst c
  have ex' : x = t := by
    rcases h.unstep H hw zz lad tw a (.inr rfl) occ with e|⟨r,v,_,⟨q,qx,qr⟩,dr,_⟩
    · exact e.2
    · exact (noSelfMem H d ((a.code q r v qx qr).1.elim
        (fun rd => hd.1 r rd d dr) (fun e => e ▸ dr))).elim
  subst x
  exact ⟨n,(ch.resolve_right (fun r => r.1.2 ⟨b,bd⟩)).2⟩

def FlagMatch (w S E d z t t' X I Y J : V) : Prop :=
  ∀ b k x, b ∈ d → k ∈ w → ActiveLetter X I b k x →
    ∃ l y, ActiveLetter Y J b l y ∧ rel E b x y ∧
      (Flagged S E d z t X I b k → Flagged S E d z t' Y J b l)

theorem FlagMatch.factor (H : ZF V) {w d S C E Q U z J₀ t t' X I Y J b r T T' : V}
    (match' : FlagMatch w S E d z t t' X I Y J) (hw : omega w) (hd : ord d)
    (zz : void z) (lad : ladder w d S) (tw : tower w d S C E Q)
    (a : Letters w d S C X I) (a' : Letters w d S C Y J)
    (slots : ∀ i, le i d → lim i → ∀ n, LadderDomain S i n ↔ n ∈ w)
    (h : NamedLetters w d S U z J₀ t X I) (h' : NamedLetters w d S U z J₀ t' Y J)
    (_ct : row C d t) (ct' : row C d t') (rd : le r d) (br : succ b r)
    (source : (r = d ∧ T = t ∧ T' = t') ∨
      (lim d ∧ ∃ n, rel S d n r ∧ val t n T ∧ val t' n T' ∧ ∃ j, succ j b)) :
    hit E b T T' := by
  intro k x kx
  obtain ⟨m,act⟩ : ∃ m, ActiveLetter X I d m t := by
    obtain ⟨p,px,pt⟩ := h.root
    obtain ⟨m,_,a₀⟩ := a.slot hw px pt
    exact ⟨m,a₀⟩
  have bd := subOfLe hd rd b (succMem br)
  rcases source with ⟨er,et,et'⟩|⟨ld,n,nr,nt,nt',sj⟩
  · subst r; subst T; subst T'
    obtain ⟨v,vw,vx⟩ := a.child hw act (show CodeChild S d t k b x from .inl ⟨br,kx⟩)
    obtain ⟨l,y,ay,e,_⟩ := match' b v x bd vw vx
    obtain ⟨j,jy⟩ := h'.direct H hw hd zz lad tw a' br ay
    exact ⟨j,y,jy,e⟩
  · obtain ⟨m',_,act'⟩ := a.child hw act (show CodeChild S d t n r T from .inr ⟨ld,nr,nt⟩)
    obtain ⟨v,vw,vx⟩ := a.child hw act' (show CodeChild S r T k b x from .inl ⟨br,kx⟩)
    obtain ⟨l,y,ay,e,pass⟩ := match' b v x bd vw vx
    have eqv := towerEquiv H tw lad hd (.inl bd)
    obtain ⟨_,y',ay',flag⟩ := pass ⟨sj,x,vx,ld,n,x,.inr ⟨ld,r,T,nr,br,nt,k,kx⟩,
      eqv.1 x (a.letterCode vx)⟩
    have ey := a'.unique H ay' ay
    subst y'
    obtain ⟨j,u,ju,yu⟩ := flag.recover H hw lad tw ct' slots nr br nt'
    exact ⟨j,u,ju,eqv.2.2 x y u e yu⟩

end IU4102.Native
