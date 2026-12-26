import IU4103Collapse
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}

variable {Q θ R C U Z : V}

/-- Exact monotonicity needed from the external tower proof. -/
def rowMono (Q a : V) := ∀ d e, le d e → le e a → emb (row Q d) (row Q e)

theorem allowDown (H : ZF V) (mo : rowMono Q a) (de : le d e)
    (ea : le e a) (l : allows Q e Z) : allows Q d Z :=
  compose H (mo d e de ea) l

theorem pullSup (g : vector j θ a) (p : vector k θ t)
    (m : ∀ i x y, val j i x → val k i y → pullCut f x y)
    (u : sup j U s) (v' : sup k U r) : pullCut f s r := by
  intro i
  constructor
  · intro h
    obtain ⟨l,y,lU,ly,iy⟩ := (v' i).mp h
    obtain ⟨x,lx⟩ := total g (typed p ly).1
    obtain ⟨z,iz,zx⟩ := (m _ _ _ lx ly i).mp iy
    exact ⟨z,iz,(u z).mpr ⟨l,x,lU,lx,zx⟩⟩
  · rintro ⟨z,iz,zs⟩
    obtain ⟨l,x,lU,lx,zx⟩ := (u z).mp zs
    obtain ⟨y,ly⟩ := total p (typed g lx).1
    exact (v' i).mpr ⟨l,y,lU,ly,(m _ _ _ lx ly i).mpr ⟨z,iz,zx⟩⟩

/-- Pulling all cuts back along one internal increasing map shortens every
rule interval and commutes with every supremum. -/
theorem project (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (sc : Scale a t f) (hj : adm Q a θ R j)
    (cap : obeysCaps C j) :
    ∃ k, competing Q a θ R C t k ∧
      (∀ i x y, val j i x → val k i y → pullCut f x y) ∧
      ∀ S u v, sup j S u → sup k S v → pullCut f u v := by
  obtain ⟨k,g,e⟩ := makeGraph (A:=el θ) (B:=fun y => le y t) H ⟨θ,fun _ => Iff.rfl⟩
    (fun i y => ∃ x, val j i x ∧ pullCut f x y)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (pullCutF 5 0 1)))))
    (push j (fun _ => f)) (by intros; simp only [exS,andS,pairS,valS,pullCutS,push])
    (fun _ _ _ ⟨_,ix,p⟩ =>
      leSub H (pullOrd ot sc (ordLe oa (typed hj.1 ix).2) p) ot (pullSub sc p)) (by
      intro i hi
      obtain ⟨x,ix⟩ := total hj.1 hi
      obtain ⟨y,q⟩ := sep H t (fun n => ∃ z, val f n z ∧ z ∈ x)
        (ex (both (valF 2 1 0) (.mem 0 3))) (push f (fun _ => x))
        (by intro; simp only [exS,andS,valS,sat,push])
      have p : pullCut f x y := fun n => (q n).trans
        (and_iff_right_of_imp fun ⟨_,nz,_⟩ => (typed sc.map nz).1)
      refine ⟨y,fun z => ⟨fun ⟨b,ib,l⟩ => ?_,fun e => ⟨x,ix,e.symm ▸ p⟩⟩⟩
      have eq := unique hj.1 ib ix
      subst b
      exact ext H fun a => (l a).trans (p a).symm)
  have pt (i x y : V) (ix : val j i x) (iy : val k i y) : pullCut f x y := by
    obtain ⟨_,z,iz,l⟩ := (e i y).mp iy
    exact unique hj.1 iz ix ▸ l
  have ps (S u v : V) (s : sup j S u) (p : sup k S v) : pullCut f u v :=
    pullSup hj.1 g pt s p
  refine ⟨k,⟨⟨vWide oa ta g,?_⟩,fun _ _ _ h => subOfLe ot (typed g h).2,?_⟩,pt,ps⟩
  · intro p S T Z hp hr
    obtain ⟨u,v,d,us,vt,td,h⟩ := hj.2 p S T Z hp hr
    obtain ⟨x,xs,_⟩ := supExists H ot g S
    obtain ⟨y,yt,_⟩ := supExists H ot g T
    obtain ⟨l,tl⟩ := tailExists H x (ordSup ot g yt)
    have ov := ordSup oa hj.1 vt
    have va := leSub H ov oa (subSup oa hj.1 vt)
    exact ⟨x,y,l,xs,yt,tl,allowDown H mo
      (collapseLength H sc (ps S u x us xs) (ps T v y vt yt) tl td)
      (leTrans oa (lengthLe H ov td) va) h⟩
  · intro S c v i y h iy
    obtain ⟨_,x,ix,l⟩ := (e _ _).mp iy
    exact subTrans (pullBelow H oa ot sc (ordLe oa (typed hj.1 ix).2) l)
      (cap S c v i x h ix)

def canReach (Q a θ R C t U : V) := ∃ j v, adm Q a θ R j ∧ obeysCaps C j ∧
  sup j U v ∧ sub t v

theorem projectionReach (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (sc : Scale a t f) (ft : ∀ z y, val f z y → y ∈ t)
    (hj : adm Q a θ R j) (cap : obeysCaps C j) (s : sup j U v) (tv : sub t v) :
    ∃ k, competing Q a θ R C t k ∧ sup k U t ∧
      ∀ i x y, val j i x → val k i y → pullCut f x y := by
  obtain ⟨k,g,p,r⟩ := project H oa ot ta mo sc hj cap
  obtain ⟨x,hx,_⟩ := supExists H oa g.1.1 U
  have m := r U v x s hx
  have xt := subEq H (pullSub sc m) (by
    intro i it
    obtain ⟨z,iz⟩ := total sc.map it
    exact (m i).mpr ⟨z,iz,tv _ (ft _ _ iz)⟩)
  exact ⟨k,g,xt ▸ hx,p⟩

theorem truncate (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (h : canReach Q a θ R C t U) :
    ∃ j, competing Q a θ R C t j ∧ sup j U t := by
  obtain ⟨f,g,e⟩ := makeGraph (A:=el t) (B:=el a) H
    ⟨t,fun _ => Iff.rfl⟩ (fun x y => y = x)
    (ex (both (pairF 1 2 0) (.eq 0 2))) (fun _ => t)
    (by intros; simp only [exS,andS,pairS,sat,push])
    (fun _ _ h k => k.symm ▸ subOfLe oa ta _ h) (fun x _ => ⟨x,fun _ => Iff.rfl⟩)
  have sc : Scale a t f := ⟨g,by
    intro i j x y ix jy h
    rw [((e _ _).mp ix).2,((e _ _).mp jy).2]
    exact h⟩
  obtain ⟨j,v,hj,c,s,tv⟩ := h
  obtain ⟨k,u,p,_⟩ := projectionReach H oa ot ta mo sc
    (fun _ _ v => ((e _ _).mp v).2.symm ▸ (typed g v).1) hj c s tv
  exact ⟨k,u,p⟩

def adds (C D U b : V) := ∀ T d, val D T d ↔ val C T d ∨ (T = U ∧ d = b)

theorem compression (H : ZF V) {D J S : V} (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (lb : lastBase t b)
    (sys : ∀ j, j ∈ J ↔ competing Q a θ R C t j)
    (sm : small J t S) (add : adds C D S b) (h : canReach Q a θ R C t U) :
    canReach Q a θ R D t U := by
  obtain ⟨j,g,q⟩ := truncate H oa ot ta mo h
  obtain ⟨x,xt,low⟩ := sm j ((sys j).mpr g)
  obtain ⟨m,mt,bm,xm⟩ := upperPair H ot lb.1 xt
  obtain ⟨d,bd⟩ := tailExists H b ot
  obtain ⟨f,sc,k⟩ := eraseInterval H oa ot ta lb.1 bm bd (lb.2.2 m mt bm d bd)
  obtain ⟨i,gi,u,p⟩ := projectionReach H oa ot ta mo sc (fun z y h => (k z y h).1)
    g.1 g.2.2 q (subId t)
  refine ⟨i,t,gi.1,?_,u,subId _⟩
  intro T c tc
  rcases (add _ _).mp tc with r|⟨rfl,rfl⟩
  · exact gi.2.2 _ _ r
  intro n y sn ny z zy
  obtain ⟨v,nv⟩ := total g.1.1 (typed gi.1.1 ny).1
  obtain ⟨l,zl,lv⟩ := (p n v y nv ny z).mp zy
  exact (k z l zl).2 (xm _ (low n v sn nv l lv))
end IU4103
