import ICGame
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q v t s U B A T C : V}

def firstWins (z w U B A T : V) :=
  fn T (hist w) (N w) ∧ ∀ x y, play w x → play w y →
    followI w T x y w → wins z w U B A x y
def secondWins (z w U B A T : V) :=
  fn T (hist w) (N w) ∧ ∀ x y, play w x → play w y →
    followII w T x y w → ¬wins z w U B A x y

namespace ZF
variable (h : ZF z w)
include h

theorem firstLegal (win : firstWins z w U B A T) (ni : N w i)
    (px : seq w i x) (py : seq w i y) (ok : clean w U B x y i)
    (fl : followI w T x y i) (ya : G T y a) : allowed U x y a := by
  obtain ⟨v,pv,yv⟩ := h.lengthen py ni
  obtain ⟨u,pu,fu⟩ := h.firstPlay win.1 pv
  have xu := h.beforeI win.1 px ni fl pu pv fu yv
  have bu : bid w U u v i := by
    rcases win.2 _ _ pu pv fu with ⟨j,nj,cj,bj,rj⟩|⟨cv,_⟩
    · rcases h.tri ni nj with ij|eq|ji
      · exact (cj _ ij).1
      · exact eq.symm ▸ bj
      · exact (rj ((ok.lift xu yv) _ ji).2).elim
    · exact (cv _ ni).1
  obtain ⟨s,r,b,ps,su,pr,rv,ib,bo⟩ := bu
  obtain ⟨d,c,pd,dv,dc,ic⟩ := fu _ ni
  have se := h.seqSame ps px pu su xu
  have re := h.seqSame pr py pv rv yv
  have de := h.seqSame pd py pv dv yv
  subst s; subst r; subst d
  have bc := fn.unique pu ib ic ni
  have ca := win.1.unique dc ya (win.1.typed ya).1
  exact bc.trans ca ▸ bo

theorem secondLegal (win : secondWins z w U B A T) (ni : N w i) (ij : succ i j)
    (px : seq w i x) (py : seq w i y) (ok : clean w U B x y i)
    (fl : followII w T x y i) (pu : seq w j t) (xt : sub x t)
    (ia : G t i a) (bid' : allowed U x y a) (tb : G T t b) : G B a b := by
  obtain ⟨u,su,tu⟩ := h.lengthen pu (h.nextMem ni ij)
  obtain ⟨v,sv,fv⟩ := h.secondPlay win.1 su
  have xu := xt.trans tu
  have yv := h.beforeII win.1 py ni fl su sv fv xu
  have rp : reply B u v i := by
    by_contra bad
    exact win.2 _ _ su sv fv (.inl ⟨i,ni,ok.lift xu yv,
      ⟨x,y,a,px,xu,py,yv,ia.liftSub tu,bid'⟩,bad⟩)
  obtain ⟨c,d,ic,id',cd⟩ := rp
  obtain ⟨k,s,r,ik,ps,ss,sr,ir⟩ := fv _ ni
  have jk := h.uniqueSucc ij ik
  subst k
  have st := h.seqSame ps pu su ss tu
  subst s
  rw [fn.unique su ic (ia.liftSub tu) ni,fn.unique sv id' ir ni,
    win.1.unique sr tb (win.1.typed sr).1] at cd
  exact cd

omit h in
theorem firstOutcome (win : firstWins z w U B A T) (px : play w x) (py : play w y)
    (fl : followI w T x y w) (ok : clean w U B x y w) : outcome z A y := by
  rcases win.2 _ _ px py fl with ⟨i,ni,_,_,no⟩|⟨_,yes⟩
  · exact (no (ok _ ni).2).elim
  · exact yes

omit h in
theorem secondOutcome (win : secondWins z w U B A T) (px : play w x) (py : play w y)
    (fl : followII w T x y w) (ok : clean w U B x y w) : ¬outcome z A y :=
  fun out => win.2 _ _ px py fl (.inr ⟨ok,out⟩)

theorem append (px : seq w i x) (ij : succ i j) (na : N w a) :
    ∃! t, seq w j t ∧ sub x t ∧ G t i a := by
  obtain ⟨t,ft,pt⟩ := h.appendGraph px ij na
  have xt : sub x t := h.relSub px.1 fun _ _ u => (pt _ _).mpr (.inl u)
  refine ⟨t,⟨ft,xt,(pt _ _).mpr (.inr ⟨rfl,rfl⟩)⟩,?_⟩
  rintro u ⟨pu,xu,ua⟩
  symm
  apply h.fnExt ft pu
  intro k b kb
  rcases (pt _ _).mp kb with kb'|⟨rfl,rfl⟩
  · exact kb'.liftSub xu
  · exact ua

end ZF
end IU842
