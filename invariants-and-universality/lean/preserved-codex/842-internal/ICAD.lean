import ICHistory

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {l i j k m n f g p t r s : V}

def response (z w l t y v : V) :=
  ∃ i j x p, N w i ∧ lag z l i j ∧ seq w i x ∧ seq w j y ∧
    op x y p ∧ legal z w l t x y i ∧ G t p v

namespace ZF
variable (h : ZF z w)
include h

theorem responseUnique (ft : fn t (stage z w l) (N w))
    (r : response z w l t y a) (s : response z w l t y b) : a = b := by
  obtain ⟨i,j,x,p,ni,lij,sx,sy,opx,lx,pa⟩ := r
  obtain ⟨k,m,u,q,_,lkm,su,ty,opu,lu,qb⟩ := s
  have jm := h.seqLen sy ty
  subst m
  have ik := h.lagBack lij lkm
  subst k
  have xu := h.legalUnique ft ni sx su sy lx lu
  subst u
  have pq := h.opSingle opx opu
  subst q
  exact ft.unique pa qb (ft.typed pa).1

theorem separated (ft : fn t (stage z w l) (N w)) :
    ∃ s, fn s (hist w) (N w) ∧ ∀ x y, play w x → play w y →
      watches z w l s x y → legal z w l t x y w := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨H,hH⟩ := h.historySet
  let P := fun y v => response z w l t y v ∨ (v = z ∧ ¬∃ r, response z w l t y r)
  have uniq (y : V) (_ : e y H) : ∃! v, N w v ∧ P y v := by
    by_cases ex : ∃ r, response z w l t y r
    · obtain ⟨r,hr⟩ := ex
      have nr : N w r := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,pr⟩ := hr
        exact (ft.typed pr).2
      exact ⟨r,⟨nr,.inl hr⟩,fun _ h' => h.responseUnique ft
        (h'.2.resolve_right fun d => d.2 ⟨_,hr⟩) hr⟩
    · exact ⟨z,⟨h.zero,.inr ⟨rfl,ex⟩⟩,fun _ h' =>
        (h'.2.resolve_left fun d => ex ⟨_,d⟩).1⟩
  obtain ⟨s,fs,ps⟩ := h.graph H w P (by fm) uniq
  refine ⟨s,fs.dom (fun x => (hH x).symm),?_⟩
  intro x y px py read k nk
  by_contra bad
  obtain ⟨i,ni,no,first⟩ := h.subsetLeast (fun i => ¬atMove z w l t x y i)
    (by fm) ⟨k,nk,bad⟩
  obtain ⟨j,b,v,lij,sb,by',bv,iv⟩ := read i ni
  obtain ⟨a,⟨sa,ax⟩,_⟩ := h.restrictSeq x px ni
  obtain ⟨p,o⟩ := h.opExists a b
  obtain ⟨u,pu⟩ := ft.val (x := p) ⟨i,j,a,b,ni,lij,sa,sb,o⟩
  have earlier : legal z w l t a b i := by
    intro m mi
    obtain ⟨n,c,d,q,r,lmn,sc,cx,sd,dy,oc,qr,mr⟩ := not_not.mp (first m mi)
    have ca := h.seqBetween sc sa px cx ax (h.transNat ni m mi)
    have nj : sub n j := by
      rcases lmn with ⟨hl,rfl⟩ | ⟨hl,sn⟩
      · rw [← (lij.resolve_right fun t => t.1 hl).2]
        exact h.transNat ni m mi
      have sj := (lij.resolve_left fun t => hl t.1).2
      intro d dn
      exact (sj d).mpr (.inl (((sn d).mp dn).elim
        (h.transNat ni m mi d) (fun eq => eq.symm ▸ mi)))
    have db := h.seqBetween sd sb py dy by' nj
    obtain ⟨r',mr'⟩ := fn.val sa mi
    exact ⟨n,c,d,q,r,lmn,sc,ca,sd,db,oc,qr,
      fn.unique px (mr'.liftSub ax) mr (h.natSub ni m mi) ▸ mr'⟩
  have answer : response z w l t b u := ⟨i,j,a,p,ni,lij,sa,sb,o,earlier,pu⟩
  have vu := fs.unique bv ((ps b u).mpr ⟨(fs.typed bv).1,(ft.typed pu).2,
    .inl answer⟩) (fs.typed bv).1
  subst v
  exact no ⟨j,a,b,p,u,lij,sa,ax,sb,by',o,pu,iv⟩

theorem expanded (l : V) (fs : fn s (hist w) (N w)) :
    ∃ t, fn t (stage z w l) (N w) ∧ ∀ x y, legal z w l t x y w →
      watches z w l s x y := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨H,hH⟩ := h.stageSet l
  obtain ⟨t,ft,pt⟩ := h.graph H w (fun p v => ∃ a b, op a b p ∧ G s b v) (by fm) (by
    intro p hp
    obtain ⟨i,j,a,b,ni,lij,_,sb,o⟩ := (hH p).mp hp
    have hb : hist w b := ⟨j,h.lagNat ni lij,sb⟩
    obtain ⟨v,bv⟩ := fs.val hb
    refine ⟨v,⟨(fs.typed bv).2,a,b,o,bv⟩,?_⟩
    rintro r ⟨_,c,d,od,dr⟩
    rw [(opUnique od o).2] at dr
    exact fs.unique dr bv hb)
  refine ⟨t,ft.dom (fun x => (hH x).symm),?_⟩
  intro x y leg i ni
  obtain ⟨j,a,b,p,v,lij,_,_,sb,by',o,pv,iv⟩ := leg i ni
  obtain ⟨_,_,o',bv⟩ := ((pt p v).mp pv).2.2
  exact ⟨j,b,v,lij,sb,by',(opUnique o' o).2 ▸ bv,iv⟩

theorem AD_iff_fullAD : AD w ↔ fullAD z w := by
  constructor
  · intro ad A r
    rcases ad A r with ⟨s,fs,win⟩|⟨s,fs,win⟩
    · obtain ⟨t,ft,p⟩ := h.expanded z fs
      refine .inl ⟨t,ft,fun x y px py l => win x y px py ?_⟩
      intro i ni
      obtain ⟨j,a,v,lij,sa,ay,av,iv⟩ := p x y l i ni
      exact ⟨a,v,(lij.resolve_right fun v => v.1 rfl).2.symm ▸ sa,ay,av,iv⟩
    · obtain ⟨t,ft,p⟩ := h.expanded w fs
      refine .inr ⟨t,ft,fun x y px py l => win x y px py ?_⟩
      intro i ni
      obtain ⟨j,a,v,lij,sa,ax,av,iv⟩ := p y x l i ni
      exact ⟨j,a,v,(lij.resolve_left fun v => h.wne v.1).2,sa,ax,av,iv⟩
  · intro ad A r
    rcases ad A r with ⟨t,ft,win⟩|⟨t,ft,win⟩
    · obtain ⟨s,fs,p⟩ := h.separated ft
      refine .inl ⟨s,fs,fun x y px py l => win x y px py (p _ _ px py ?_)⟩
      intro i ni
      obtain ⟨a,v,sa,ay,av,iv⟩ := l i ni
      exact ⟨i,a,v,.inl ⟨rfl,rfl⟩,sa,ay,av,iv⟩
    · obtain ⟨s,fs,p⟩ := h.separated ft
      refine .inr ⟨s,fs,fun x y px py l => win x y px py (p _ _ py px ?_)⟩
      intro i ni
      obtain ⟨j,a,v,sj,sa,ax,av,iv⟩ := l i ni
      exact ⟨j,a,v,.inr ⟨h.wne,sj⟩,sa,ax,av,iv⟩
end ZF
end IU842
