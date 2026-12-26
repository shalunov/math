import ICSecondFlow
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H F R J : V}

def strand (w M J : V) := ∀ i t, N w i → G J i t → ∃! u, G M t u ∧ seq w i u
def monoStep (w M J : V) :=
  ∀ i j t t' u v, N w i → succ i j → G J i t → G J j t' → G M t u → G M t' v → sub u v

namespace ZF
variable (h : ZF z w)
include h

theorem assemble {M : V} (pj : play w J) (len : strand w M J) (mono : monoStep w M J) :
    ∃ x, play w x ∧ ∀ i t u, G J i t → G M t u → seq w i u → sub u x := by
  have : Nonempty V := ⟨z⟩
  let P := fun i b => ∃ j t u, succ i j ∧ G J j t ∧ G M t u ∧ seq w j u ∧ G u i b
  have val {i j t u : V} (ni : N w i) (ij : succ i j)
      (jt : G J j t) (tu : G M t u) (pu : seq w j u) (b : V) : P i b ↔ G u i b := by
    refine ⟨?_,fun ib => ⟨j,t,u,ij,jt,tu,pu,ib⟩⟩
    rintro ⟨k,r,v,ik,kr,rv,pv,ib⟩
    have eq := h.uniqueSucc ik ij
    subst k
    have nj := h.nextMem ni ij
    have rt := fn.unique pj kr jt nj
    subst r
    exact (len _ _ nj jt).unique ⟨rv,pv⟩ ⟨tu,pu⟩ ▸ ib
  obtain ⟨x,px,defn⟩ := h.graph w w P (by fm) (by
    intro i ni
    obtain ⟨j,nj,ij⟩ := h.next ni
    obtain ⟨t,jt⟩ := fn.val pj nj
    obtain ⟨u,⟨tu,pu⟩,_⟩ := len _ _ nj jt
    have ein := (ij _).mpr (.inr rfl)
    obtain ⟨b,ib⟩ := fn.val pu ein
    exact ⟨b,⟨(fn.typed pu ib).2,(val ni ij jt tu pu _).mpr ib⟩,fun _ hb =>
      fn.unique pu ((val ni ij jt tu pu _).mp hb.2) ib ein⟩)
  have incl := h.induct (fun i => ∀ t u, G J i t → G M t u → seq w i u → sub u x)
    (by fm) (fun _ _ _ _ pu => h.relSub pu.1 fun _ _ ib => (h.empty _ (fn.typed pu ib).1).elim)
    (by
      intro i j ni ij ih t v jt tv pv
      obtain ⟨r,ir⟩ := fn.val pj ni
      obtain ⟨u,⟨ru,pu⟩,_⟩ := len _ _ ni ir
      have uv := mono i j r t u v ni ij ir jt ru tv
      apply h.relSub pv.1
      intro k b kb
      rcases (ij _).mp (fn.typed pv kb).1 with ki|rfl
      · exact G.liftSub (ih _ _ ir ru pu) (readSub pu pv uv ki kb)
      · exact (defn _ _).mpr ⟨ni,(fn.typed pv kb).2,(val ni ij jt tv pv _).mpr kb⟩)
  exact ⟨x,px,fun i t u it => incl i (fn.typed pj it).1 t u it⟩

variable (P : Policy z w C m g H p q U B T D F s)
include P

theorem runGraph (tab : routeTable z w g H F s R) (bx : ∀ i, N w i → live R i x) :
    ∃ J, play w J ∧ ∀ i t, G J i t → ride z w g H F s x i t := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨J,pj,defn⟩ := h.graph w w (ride z w g H F s x) (by fm) (by
    intro i ni
    obtain ⟨a,b,wt⟩ := bx i ni
    obtain ⟨t,r,_⟩ := (tab _ _ _ _ ni).mp wt
    have nt := ((P.reg _).mp (h.routeLocated P ni r).1).1
    exact ⟨t,⟨nt,r⟩,fun _ u => h.rideUnique P.co P.pf ni u.2 r⟩)
  exact ⟨J,pj,fun _ _ t => ((defn _ _).mp t).2.2⟩

theorem histories (pj : play w J) (run : ∀ i t, G J i t → ride z w g H F s x i t) :
    ∃ a b, play w a ∧ play w b ∧ ∀ i t u v c d, G J i t → state g H t u v c d →
      sub u a ∧ sub v b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨ht,ph⟩ := h.historySet
  obtain ⟨M,_,pm⟩ := h.relSet w ht (fun t u => ∃ v c d, state g H t u v c d) (by fm)
  obtain ⟨L,_,pl⟩ := h.relSet w ht (fun t v => ∃ u c d, state g H t u v c d) (by fm)
  have both {i t u v c d : V} (it : G J i t) (st : state g H t u v c d) :
      (G M t u ∧ seq w i u) ∧ (G L t v ∧ seq w i v) := by
    have ni := (fn.typed pj it).1
    have nt := (fn.typed pj it).2
    obtain ⟨_,u',v',_,_,st',pu,pv,_⟩ := h.routeLocated P ni (run i t it)
    obtain ⟨eu,ev,_⟩ := decode P.co st' st
    subst u'; subst v'
    exact ⟨⟨(pm _ _).mpr ⟨nt,(ph _).mpr ⟨i,ni,pu⟩,v,c,d,st⟩,pu⟩,
      ⟨(pl _ _).mpr ⟨nt,(ph _).mpr ⟨i,ni,pv⟩,u,c,d,st⟩,pv⟩⟩
  have lens : strand w M J ∧ strand w L J := by
    constructor
    · intro i t ni it
      obtain ⟨_,u,v,c,d,st,_⟩ := h.routeLocated P ni (run _ _ it)
      refine ⟨u,(both it st).1,?_⟩
      rintro u' ⟨tu,_⟩
      obtain ⟨_,_,_,st'⟩ := ((pm _ _).mp tu).2.2
      exact (decode P.co st' st).1
    · intro i t ni it
      obtain ⟨_,u,v,c,d,st,_⟩ := h.routeLocated P ni (run _ _ it)
      refine ⟨v,(both it st).2,?_⟩
      rintro v' ⟨tv,_⟩
      obtain ⟨_,_,_,st'⟩ := ((pl _ _).mp tv).2.2
      exact (decode P.co st' st).2.1
  have inc {i j t t' u v a b c d e' l : V} (ni : N w i) (ij : succ i j)
      (it : G J i t) (jt : G J j t') (st : state g H t u v a b)
      (st' : state g H t' c d e' l) : sub u c ∧ sub v d := by
    obtain ⟨r,ri,leg⟩ := h.rideLast ni ij (run j t' jt)
    have rt := h.rideUnique P.co P.pf ni ri (run i t it)
    subst r
    obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,sa,sb,_,_,_,ac,bd,_⟩,_⟩ := h.legStep P leg
    rw [(decode P.co sa st).1,(decode P.co sb st').1] at ac
    rw [(decode P.co sa st).2.1,(decode P.co sb st').2.1] at bd
    exact ⟨ac,bd⟩
  obtain ⟨a,pa,va⟩ := h.assemble pj lens.1 (by
    intro i j t t' u v ni ij it jt tu tv
    obtain ⟨_,_,_,st⟩ := ((pm _ _).mp tu).2.2
    obtain ⟨_,_,_,st'⟩ := ((pm _ _).mp tv).2.2
    exact (inc ni ij it jt st st').1)
  obtain ⟨b,pb,vb⟩ := h.assemble pj lens.2 (by
    intro i j t t' u v ni ij it jt tu tv
    obtain ⟨_,_,_,st⟩ := ((pl _ _).mp tu).2.2
    obtain ⟨_,_,_,st'⟩ := ((pl _ _).mp tv).2.2
    exact (inc ni ij it jt st st').2)
  refine ⟨a,b,pa,pb,?_⟩
  intro i t u v c d it st
  obtain ⟨⟨tu,pu⟩,⟨tv,pv⟩⟩ := both it st
  exact ⟨va i t u it tu pu,vb i t v it tv pv⟩
end ZF
end IU842
