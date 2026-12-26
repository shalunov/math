import IU845Quot
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {b : Base M}
open Localization
noncomputable section

def Code (p : M) (x : Fr b) := ∃ (a : N b) (d : Den b),
  OP a.val d.val.val p ∧ x = mk a d

def Has (A : M) (x : Fr b) := ∃ p, p ∈ₘ A ∧ Code p x
variable {x y z : Fr b} {p q r A B : M}

theorem codeEx (x : Fr b) : ∃ p, Code p x := by
  refine Localization.induction_on x ?_
  rintro ⟨a,d⟩
  obtain ⟨p,h⟩ := b.Z.hasOP a.val d.val.val
  exact ⟨p,a,d,h,rfl⟩

theorem Fr.toOne (a : N b) (d : Den b) : mk a d < (1 : Fr b) ↔ a < d.val := by
  rw [← mk_one (S := positiveDen b),Fr.lt,Submonoid.coe_one,mul_one,one_mul]

theorem Code.frac (h : Code p x) : Frac b.w p ↔ x < 1 := by
  obtain ⟨a,d,h,rfl⟩ := h
  rw [Fr.toOne]
  constructor
  · rintro ⟨i,j,_,_,ij,t⟩
    obtain ⟨rfl,rfl⟩ := opInj t h
    exact ij
  · exact fun e => ⟨_,_,a.mem,d.val.mem,e,h⟩

theorem codeFrac (b : Base M) (h : Frac b.w p) : ∃ x : Fr b, Code p x := by
  obtain ⟨a,d,aw,dw,ad,t⟩ := h
  have e : (0 : N b) < ⟨d,dw⟩ := lt_of_le_of_lt (N.nn ⟨a,aw⟩) ad
  exact ⟨_,⟨a,aw⟩,⟨⟨d,dw⟩,e⟩,t,rfl⟩

theorem Code.unique (h : Code p x) (k : Code p y) : x = y := by
  obtain ⟨a,d,h,rfl⟩ := h
  obtain ⟨u,v,k,rfl⟩ := k
  obtain ⟨l,r⟩ := opInj h k
  rw [N.ext l,show d = v from Subtype.ext (N.ext r)]

theorem Code.below (h : Code p x) (a : N b) (d : Den b) :
    Below b.w p a.val d.val.val ↔ x < mk a d := by
  obtain ⟨u,v,h,rfl⟩ := h
  rw [Fr.lt]
  constructor
  · rintro ⟨i,j,t,l,r,hl,hr,e⟩
    obtain ⟨e1,e2⟩ := opInj t h
    subst i j
    rw [hl.unique b.Z b.hw (N.times u d.val),hr.unique b.Z b.hw (N.times a v.val)] at e
    exact e
  · exact fun e => ⟨_,_,h,_,_,N.times u d.val,N.times a v.val,e⟩

theorem Code.less (h : Code p x) (k : Code q y) : Less b.w p q ↔ x < y := by
  obtain ⟨a,d,t,rfl⟩ := k
  rw [← h.below a d]
  constructor
  · rintro ⟨i,j,e,h'⟩
    obtain ⟨rfl,rfl⟩ := opInj e t
    exact h'
  · exact fun h' => ⟨_,_,t,h'⟩

theorem Code.sum (h : Code p x) (k : Code q y) :
    ∃ a : N b, ∃ d : Den b, SumFrac b.w p q a.val d.val.val ∧
      x+y = mk a d ∧ ∀ i j, SumFrac b.w p q i j → i = a.val ∧ j = d.val.val := by
  obtain ⟨a,d,t,rfl⟩ := h
  obtain ⟨c,e,u,rfl⟩ := k
  refine ⟨a*e.val+c*d.val,d*e,⟨_,_,_,_,_,_,t,u,N.times a e.val,
    N.times c d.val,N.plus _ _,N.times d.val e.val⟩,?_,?_⟩
  · rw [add_mk,mul_comm d.val,mul_comm e.val,add_comm]
  · rintro i j ⟨l,r,s,m,v,w,t',u',av,cw,ad,de⟩
    obtain ⟨rfl,rfl⟩ := opInj t' t
    obtain ⟨rfl,rfl⟩ := opInj u' u
    rw [av.unique b.Z b.hw (N.times a e.val),cw.unique b.Z b.hw (N.times c d.val)] at ad
    exact ⟨ad.unique b.Z b.hw (N.plus _ _),de.unique b.Z b.hw (N.times d.val e.val)⟩

theorem Code.prod (h : Code p x) (k : Code q y) (g : Code r z) :
    ProductBelow b.w p q r ↔ x*y < z := by
  obtain ⟨a,d,t,rfl⟩ := h
  obtain ⟨c,e,u,rfl⟩ := k
  obtain ⟨n,f,v,rfl⟩ := g
  rw [mk_mul,Fr.lt]
  constructor
  · rintro ⟨i,j,l,m,k,s,X,Y,S,U,t',u',v',hx,hy,hs,hu,lt⟩
    obtain ⟨rfl,rfl⟩ := opInj t' t
    obtain ⟨rfl,rfl⟩ := opInj u' u
    obtain ⟨rfl,rfl⟩ := opInj v' v
    rw [hx.unique b.Z b.hw (N.times a c)] at hs
    rw [hy.unique b.Z b.hw (N.times d.val e.val)] at hu
    rw [hs.unique b.Z b.hw (N.times (a*c) f.val),
      hu.unique b.Z b.hw (N.times n (d.val*e.val))] at lt
    exact lt
  · exact fun l => ⟨_,_,_,_,_,_,_,_,_,_,t,u,v,N.times a c,N.times d.val e.val,
      N.times (a*c) f.val,N.times n (d.val*e.val),l⟩

theorem Code.positive (h : Code p x) : (∃ a d, OP a d p ∧ ¬ EmptySet a) ↔ 0 < x := by
  obtain ⟨a,d,t,rfl⟩ := h
  rw [Fr.mp]
  constructor
  · rintro ⟨i,j,e,ne⟩
    obtain ⟨rfl,rfl⟩ := opInj e t
    exact (N.nn a).lt_of_ne (fun l => ne (l ▸ N.zero (b := b)))
  · exact fun pos => ⟨_,_,t,fun e => pos.ne (N.ext (b.Z.emptyEq N.zero e))⟩

def Good (b : Base M) (A : M) := UnitCut b.w A

theorem Good.lt (h : Good b A) (e : Has A x) : x < 1 := by
  obtain ⟨_,p,q⟩ := e
  exact q.frac.mp (h.1 _ p)
theorem Good.round (h : Good b A) (e : Has A x) : ∃ y, Has A y ∧ x < y := by
  obtain ⟨p,pa,c⟩ := e
  obtain ⟨q,qa,l⟩ := (h.2 p (h.1 p pa)).mp pa
  obtain ⟨y,g⟩ := codeFrac b (h.1 q qa)
  exact ⟨y,⟨q,qa,g⟩,(c.less g).mp l⟩
theorem Good.mem (h : Good b A) (c : Code p x) (e : Has A y) (l : x < y) : p ∈ₘ A := by
  obtain ⟨q,qa,g⟩ := e
  exact (h.2 p (c.frac.mpr (l.trans (g.frac.mp (h.1 q qa))))).mpr ⟨q,qa,(c.less g).mpr l⟩
theorem Good.down (h : Good b A) (e : Has A y) (l : x ≤ y) : Has A x := by
  obtain ⟨z,g,u⟩ := h.round e
  obtain ⟨p,c⟩ := codeEx x
  exact ⟨p,h.mem c g (lt_of_le_of_lt l u),c⟩
theorem Good.iff (h : Good b A) (c : Code p x) : p ∈ₘ A ↔ Has A x := by
  refine ⟨fun e => ⟨_,e,c⟩,?_⟩
  intro e
  obtain ⟨_,g,l⟩ := h.round e
  exact h.mem c g l
theorem Good.some (h : Good b A) (ne : ¬ EmptySet A) : ∃ x : Fr b, Has A x ∧ 0 < x := by
  obtain ⟨p,e⟩ := Classical.not_forall.mp ne
  have pa := Classical.byContradiction e
  obtain ⟨x,c⟩ := codeFrac b (h.1 _ pa)
  obtain ⟨y,hy,l⟩ := h.round (x := x) ⟨p,pa,c⟩
  exact ⟨y,hy,lt_of_le_of_lt (Fr.nn x) l⟩
end
end IU845
