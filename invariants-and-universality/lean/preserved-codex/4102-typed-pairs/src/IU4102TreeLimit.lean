import IU4102TreeSuccessor
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def PathsMeet (w L W E J J' i p q : V) : Prop :=
  ∀ n r m b, PhysicalLocation w L W i p n r m → PhysicalLocation w L W i q n r b →
    SameNode E J J' r m b

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.atZero (H : ZF V) (zi : void i) (df : val D i f) : val J i f := by
  have ia := (typed dgm.lraw.family df).1
  obtain ⟨g,jg⟩ := total dgm.leval.1 ia
  obtain ⟨_,_,_,step⟩ := dgm.leval.2 i g ia jg
  rcases step with ⟨eq,_⟩|⟨_,⟨_,dg⟩|⟨j,ji,_⟩|⟨li,_⟩⟩
  · exact (noSelfMem H a (eq ▸ ia)).elim
  · exact (unique dgm.lraw.family dg df) ▸ jg
  · exact (zi j (succMem ji)).elim
  · exact (li.1 zi).elim

theorem ReadDiagrams.zero (H : ZF V) (zi : void i)
    (df : val D i f) (dg : val D' i g) (kx : val f k x) (ly : val g l y) :
    SameNode E J J' i k l ↔ x = y := by
  have ia := (typed dgm.lraw.family df).1
  have jf := dgm.atZero H zi df
  have jg := dgm.swap.atZero H zi dg
  rw [dgm.readNode jf jg kx ly,rankZeroEquality H dgm.rows (.inl ia) zi]
  exact ⟨fun e => e.2.2,fun e => ⟨(typed (dgm.bank.typedAt dgm.left jf) kx).2,
    (typed (dgm.bank.typedAt dgm.right jg) ly).2,e⟩⟩

theorem ReadDiagrams.atLimit (H : ZF V) (li : lim i) (df : val D i f) (kp : val f k p) :
    ∃ r x T, val J i r ∧ val r k x ∧ past J i T ∧ PathOutput w L W T i p x := by
  have ia := (typed dgm.lraw.family df).1
  obtain ⟨g,jg⟩ := total dgm.leval.1 ia
  obtain ⟨T,pt,_,step⟩ := dgm.leval.2 i g ia jg
  rcases step with ⟨eq,_⟩|⟨_,⟨zi,_⟩|⟨j,ji,_⟩|⟨_,b,db,read⟩⟩
  · exact (noSelfMem H a (eq ▸ ia)).elim
  · exact (li.1 zi).elim
  · exact (li.2 ⟨j,ji⟩).elim
  · have eb := unique dgm.lraw.family db df
    subst b
    have gf := dgm.lraw.limit i f df li
    obtain ⟨x,kx⟩ := total read.1 (typed gf kp).1
    obtain ⟨q,kq,oq⟩ := ((read.2 k x).mp kx).2
    exact ⟨g,x,T,jg,kx,pt,(unique gf kq kp) ▸ oq⟩

theorem ReadDiagrams.pick (H : ZF V) (ia : i ∈ a) (pr : past J i T)
    (out : PathOutput w L W T i p x) (loc : PhysicalLocation w L W i p n r k)
    (nu : val x n u) : ∃ f, val J r f ∧ val f k u := by
  obtain ⟨r',l,f,loc',rf,lu⟩ := physicalLocationOfPick ((out.2 n u).mp nu).2
  obtain ⟨er,el'⟩ := physicalLocationUnique H dgm.nats dgm.ladders (dgm.trees.wordBank ia) loc' loc
  subst r'; subst l
  exact ⟨f,((valPast pr).mp rf).2,lu⟩

theorem ReadDiagrams.limit (H : ZF V) (li : lim i)
    (df : val D i f) (dg : val D' i g) (kp : val f k p) (lq : val g l q) :
    SameNode E J J' i k l ↔ PathsMeet w L W E J J' i p q := by
  have ia := (typed dgm.lraw.family df).1
  obtain ⟨b,x,T,jb,kx,pt,ox⟩ := dgm.atLimit H li df kp
  obtain ⟨c,y,S,jc,ly,ps,oy⟩ := dgm.swap.atLimit H li dg lq
  rw [dgm.readNode jb jc kx ly,relSame H dgm.rows (.inl ia)]
  constructor
  · rintro ⟨_,_,⟨z,_⟩|⟨j,ji,_⟩|⟨_,eq⟩⟩
    · exact (li.1 z).elim
    · exact (li.2 ⟨j,ji⟩).elim
    intro n r m h pm qh
    obtain ⟨t,e,nr,other⟩ := pm
    have nw := (dgm.trees.spaced.omegaSlots i ia li n).mp ⟨r,nr⟩
    obtain ⟨u,nu⟩ := total ox.1 nw
    obtain ⟨v,nv⟩ := total oy.1 nw
    obtain ⟨F₀,rf,mu⟩ := dgm.pick H ia pt ox (show PhysicalLocation w L W i p n r m from
      ⟨t,e,nr,other⟩) nu
    obtain ⟨F₁,rg,hv⟩ := dgm.swap.pick H ia ps oy qh nv
    exact ⟨F₀,F₁,u,v,rf,rg,mu,hv,eq n r u v nr nu nv⟩
  · intro ok
    refine ⟨(typed (dgm.bank.typedAt dgm.left jb) kx).2,
      (typed (dgm.bank.typedAt dgm.right jc) ly).2,.inr (.inr ⟨li,?_⟩)⟩
    intro n r u v nr nu nv
    have nw := (typed ox.1 nu).1
    obtain ⟨m,_,pm⟩ := dgm.trees.locate H ia (typed (dgm.lraw.limit i f df li) kp).2 nr nw
    obtain ⟨h,_,qh⟩ := dgm.trees.locate H ia (typed (dgm.swap.lraw.limit i g dg li) lq).2 nr nw
    obtain ⟨_,rf,mu⟩ := dgm.pick H ia pt ox pm nu
    obtain ⟨_,rg,hv⟩ := dgm.swap.pick H ia ps oy qh nv
    exact (dgm.readNode rf rg mu hv).mp (ok n r m h pm qh)


end IU4102.Native
