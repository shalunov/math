import ICCharge
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D : V}

def firstWeight (z w U B T t g p q i a b c : V) :=
  ∃ x y, firstNode z w U B T t i a x y ∧ pending z w g p q x y i b c
def firstTable (z w U B T t g p q D : V) :=
  ∀ i a b c, N w i → (weight D i a b c ↔ firstWeight z w U B T t g p q i a b c)

theorem firstWeight.change (fw : firstWeight z w U B T t g p q i x a b)
    (xy : agrees i x y) : firstWeight z w U B T t g p q i y a b := by
  obtain ⟨u,v,⟨fu,fv,m,r⟩,pd⟩ := fw
  exact ⟨u,v,⟨fu,fv,fun j ji => (xy.symm j ji).trans (m j ji),r⟩,pd⟩

namespace ZF
variable (h : ZF z w)
include h
theorem firstTableExists (rules : Rules z w C m g U B p q) (T t : V) :
    ∃ D, firstTable z w U B T t g p q D := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨H,hH⟩ := h.product w C
  obtain ⟨R,hR⟩ := h.product w w
  let P := fun u v => ∃ i a b c, op i a u ∧ op b c v ∧ firstWeight z w U B T t g p q i a b c
  obtain ⟨D,_,pd⟩ := h.relSet H R P (by fm)
  refine ⟨D,?_⟩
  intro i a b c ni
  constructor
  · rintro ⟨x,u,v,_,xa,o,o',uv⟩
    obtain ⟨j,y,d,f,o1,o2,fw⟩ := ((pd _ _).mp uv).2.2
    rw [(opUnique o1 o).1,(opUnique o1 o).2,(opUnique o2 o').1,(opUnique o2 o').2] at fw
    exact fw.change xa
  · intro fw
    obtain ⟨x,xi,xa⟩ := h.trace a i
    have fx := fw.change xa.symm
    obtain ⟨u,iu⟩ := h.opExists i x
    obtain ⟨v,bv⟩ := h.opExists b c
    have uh := (hH _).mpr ⟨i,x,ni,(rules.cantor _).mpr (xi.trans (h.natSub ni)),iu⟩
    obtain ⟨r,s,node,pen⟩ := id fx
    obtain ⟨j,k,pen',rat',_⟩ := h.positiveCharge rules ni node.1 node.2.1 node.2.2.2.2.1 node.2.2.1
    obtain ⟨jb,kc⟩ := h.pendingUnique rules.ig node.1 node.2.1 pen' pen
    subst j; subst k
    exact ⟨x,u,v,xi,xa,iu,bv,(pd _ _).mpr ⟨uh,(hR _).mpr ⟨b,c,rat'.1,rat'.2.1,bv⟩,
      i,x,b,c,iu,bv,fx⟩⟩

theorem firstCoherent (rules : Rules z w C m g U B p q)
    (tb : firstTable z w U B T t g p q D) : coherent w C D := by
  rintro i j a nj ij _ ⟨b,c,wt⟩
  obtain ⟨x,y,node,_⟩ := (tb _ _ _ _ nj).mp wt
  obtain ⟨r,s,pn⟩ := h.prefixFirst nj ij node
  have ni := h.natSub nj i ij
  obtain ⟨u,v,pen,_⟩ := h.positiveCharge rules ni pn.1 pn.2.1 pn.2.2.2.2.1 pn.2.2.1
  exact ⟨u,v,(tb _ _ _ _ ni).mpr ⟨r,s,pn,pen⟩⟩

theorem firstRoot (tb : firstTable z w U B T t g p q D) (a : V) :
    weight D z a p q := by
  have e0 := (h.emptySeq z).1
  exact (tb _ _ _ _ h.zero).mpr ⟨z,z,⟨e0,e0,fun _ iz => (h.empty _ iz).elim,
    fun _ _ ib => (h.noEmptyEntry _ _ ib).elim,fun _ iz => (h.empty _ iz).elim,
    fun _ iz => (h.empty _ iz).elim⟩,.inl ⟨rfl,rfl,rfl⟩⟩

theorem firstBody (rules : Rules z w C m g U B p q) (win : firstWins z w U B A T)
    (tb : firstTable z w U B T t g p q D) (nt : N w t) (tz : t ≠ z)
    (bo : body w C D s) : sub s A := by
  intro a as'
  obtain ⟨ac,live'⟩ := (bo a).mp as'
  obtain ⟨y,py,by',ay⟩ := h.canonical nt tz ((rules.cantor _).mp ac)
  obtain ⟨x,px,fl⟩ := h.firstPlay win.1 py
  have ok : clean w U B x y w := by
    intro i ni
    obtain ⟨j,nj,ij⟩ := h.next ni
    obtain ⟨b,c,wt⟩ := live' _ nj
    obtain ⟨u,v,⟨pu,pv,ma,bv,cl,fu⟩,_⟩ := (tb _ _ _ _ nj).mp wt
    have vy := h.prefixBinary pv py nj bv by' ma ay
    have ux := h.beforeI win.1 pu nj fu px py fl vy
    exact cl.lift ux vy i ((ij _).mpr (.inr rfl))
  obtain ⟨b,bb,ba⟩ := firstOutcome win px py fl ok
  exact h.bitsUnique bb ay ▸ ba
end ZF
end IU842
