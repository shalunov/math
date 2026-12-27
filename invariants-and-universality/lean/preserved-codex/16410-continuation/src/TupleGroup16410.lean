import TupleSpace16410

/-! All multiplication, inversion and identity graphs are internal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
namespace IU16410.Stage.Family
open ZFCModel
variable {M : ZFCModel.{0}} {D : Family M} {x y z p : M.obj}

def mulAt (M : ZFCModel.{0}) (p a b : M.obj) :=
  M.ev (op M p) (M.ordered a b)

theorem mulAt_eq {G : GroupCode M} (e : op M p=G.mul)
    {a b : M.obj} (u : M.mem a G.carrier) (v : M.mem b G.carrier) :
    mulAt M p a b=G.prod a b := by
  unfold mulAt
  rw [e]; exact group_ev (H := G) ⟨a,u⟩ ⟨b,v⟩

theorem mul_good (a : D.Good x) (b : D.Good y) :
    ∃ z, D.Good z ∧ ∀ p, M.mem p D.I →
      M.ev z p=mulAt M p (M.ev x p) (M.ev y p) := by
  obtain ⟨F,u,r⟩ := D.support_pair a b
  apply D.value _ (by unfold mulAt;stage16410) _ u
  · intro p h n
    obtain ⟨G,_,_,e,i,_,_⟩ := D.decode_at h
    obtain ⟨t,v⟩ := r _ h n
    rw [t,v,i,mulAt_eq e G.unit_mem G.unit_mem]
    exact (G.unit_law _ G.unit_mem).1
  · intro p h
    obtain ⟨G,_,d,e,_,_,_⟩ := D.decode_at h
    have j : M.mem (M.ev x p) G.carrier := d ▸ a.2.1 _ h
    have k : M.mem (M.ev y p) G.carrier := d ▸ b.2.1 _ h
    rw [d,mulAt_eq e j k]
    exact Point.pm (G := G) ⟨_,j⟩ ⟨_,k⟩

theorem inv_good (a : D.Good x) :
    ∃ z, D.Good z ∧ ∀ p, M.mem p D.I → M.ev z p=M.ev (neg M p) (M.ev x p) := by
  obtain ⟨F,u,r⟩ := a.2.2
  apply D.value _ (by stage16410) _ u
  · intro p h n
    obtain ⟨G,_,_,_,i,e,_⟩ := D.decode_at h
    rw [r _ h n,i,e,ev_map G.unary G.unit_mem]
    exact congrArg Point.v (inv_one (G := Point G))
  · intro p h
    obtain ⟨G,_,d,_,_,e,_⟩ := D.decode_at h
    rw [d,e]; exact ev_mem G.unary (d ▸ a.2.1 _ h)

structure Table (S : D.Space) where
  one : M.obj
  mul : M.obj
  inv : M.obj
  h1 : M.mem one S.C
  hm : ∃ P, M.Product S.C S.C P ∧ M.Map mul P S.C
  hi : M.Map inv S.C S.C
  e1 : ∀ p, M.mem p D.I → M.ev one p = unit M p
  em : ∀ x y, M.mem x S.C → M.mem y S.C → ∀ p, M.mem p D.I →
    M.ev (M.productAt mul x y) p = mulAt M p (M.ev x p) (M.ev y p)
  ei : ∀ x, M.mem x S.C → ∀ p, M.mem p D.I →
    M.ev (M.app inv x) p = M.ev (neg M p) (M.ev x p)

theorem Space.table (S : D.Space) : Nonempty (Table S) := by
  obtain ⟨o,u,e⟩ := D.value (unit M) (unit_df (DF.input M))
    (fun _ h => D.unit_in h) M.finite_empty (fun _ _ _ => rfl)
  obtain ⟨P,t⟩ := M.cartesian S.C S.C
  obtain ⟨a,b⟩ := M.defineRel P S.C (fun z w =>
    ∃ x y, z=M.ordered x y ∧ ∀ p, M.mem p D.I →
      M.ev w p=mulAt M p (M.ev x p) (M.ev y p)) (by unfold mulAt; stage16410)
  obtain ⟨m,k,q⟩ := select b fun z hz => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (t _).mp hz
    obtain ⟨w,v,l⟩ := mul_good ((S.spec _).mp hx) ((S.spec _).mp hy)
    exact ⟨w,(S.spec _).mpr v,_,_,rfl,l⟩
  obtain ⟨r,l⟩ := M.defineRel S.C S.C (fun x z =>
    ∀ p, M.mem p D.I → M.ev z p=M.ev (neg M p) (M.ev x p)) (by stage16410)
  obtain ⟨i,j,w⟩ := select l fun x hx => by
    obtain ⟨z,v,c⟩ := inv_good ((S.spec _).mp hx)
    exact ⟨z,(S.spec _).mpr v,c⟩
  refine ⟨⟨o,m,i,(S.spec _).mpr u,⟨P,t,k⟩,j,e,?_,w⟩⟩
  intro x y hx hy
  obtain ⟨x',y',eq,s⟩ := q _ ((t _).mpr ⟨_,_,hx,hy,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact s

namespace Table
variable {S : D.Space} (T : Table S)

theorem prod_mem (a : M.mem x S.C) (b : M.mem y S.C) :
    M.mem (M.productAt T.mul x y) S.C := by
  obtain ⟨_,h,t⟩ := T.hm
  exact (t.2 _ ((h _).mpr ⟨_,_,a,b,rfl⟩)).1

theorem read_mem {G : GroupCode M} (d : dom M p=G.carrier) (i : M.mem p D.I)
    (a : M.mem x S.C) : M.mem (M.ev x p) G.carrier :=
  d ▸ ((S.spec _).mp a).2.1 _ i

theorem read_mul {G : GroupCode M} (d : dom M p=G.carrier) (e : op M p=G.mul)
    (i : M.mem p D.I) (a : M.mem x S.C) (b : M.mem y S.C) :
    M.ev (M.productAt T.mul x y) p=G.prod (M.ev x p) (M.ev y p) :=
  (T.em _ _ a b _ i).trans (mulAt_eq e (read_mem d i a) (read_mem d i b))

theorem ext (a : M.mem x S.C) (b : M.mem y S.C)
    (h : ∀ p, M.mem p D.I → M.ev x p=M.ev y p) : x=y :=
  D.unique ((S.spec _).mp a) ((S.spec _).mp b) h

def group : GroupCode M where
  carrier := S.C
  mul := T.mul
  id := T.one
  inv := T.inv
  unit_mem := T.h1
  binary := T.hm
  unary := T.hi
  assoc := by
    intro x y z a b c
    apply ext (T.prod_mem (T.prod_mem a b) c) (T.prod_mem a (T.prod_mem b c))
    intro p h
    obtain ⟨G,_,d,e,_,_,_⟩ := D.decode_at h
    rw [T.read_mul d e h (T.prod_mem a b) c,T.read_mul d e h a (T.prod_mem b c),
        T.read_mul d e h a b,T.read_mul d e h b c]
    exact G.assoc _ _ _ (read_mem d h a) (read_mem d h b) (read_mem d h c)
  unit_law := by
    intro x a
    refine ⟨ext (T.prod_mem T.h1 a) a ?_,ext (T.prod_mem a T.h1) a ?_⟩
    · intro p h
      obtain ⟨G,_,d,e,u,_,_⟩ := D.decode_at h
      rw [T.read_mul d e h T.h1 a,T.e1 _ h,u]
      exact (G.unit_law _ (read_mem d h a)).1
    · intro p h
      obtain ⟨G,_,d,e,u,_,_⟩ := D.decode_at h
      rw [T.read_mul d e h a T.h1,T.e1 _ h,u]
      exact (G.unit_law _ (read_mem d h a)).2
  inv_law := by
    intro x a
    have b := (T.hi.2 _ a).1
    refine ⟨ext (T.prod_mem b a) T.h1 ?_,ext (T.prod_mem a b) T.h1 ?_⟩
    · intro p h
      obtain ⟨G,_,d,e,u,v,_⟩ := D.decode_at h
      rw [T.read_mul d e h b a,T.ei _ a _ h,v,ev_map G.unary (read_mem d h a),T.e1 _ h,u]
      exact (G.inv_law _ (read_mem d h a)).1
    · intro p h
      obtain ⟨G,_,d,e,u,v,_⟩ := D.decode_at h
      rw [T.read_mul d e h a b,T.ei _ a _ h,v,ev_map G.unary (read_mem d h a),T.e1 _ h,u]
      exact (G.inv_law _ (read_mem d h a)).2
end Table
end IU16410.Stage.Family
