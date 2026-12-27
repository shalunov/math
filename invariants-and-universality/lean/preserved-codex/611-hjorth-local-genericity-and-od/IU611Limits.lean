import IU611Rectangles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


def Live (M : Sets.{u}) (c g : M.obj) :=
  ∀ w, M.mem w g → ∃ x y, M.mem x c ∧ M.mem y c ∧ M.atPair w x y

def Fixed (M : Sets.{u}) (f i j k : M.obj) :=
  ∃ n w, M.mem n M.omega ∧ M.atPair f n w ∧ Locks M w i j k

def Resolves (M : Sets.{u}) (f : M.obj) :=
  (∀ i, M.mem i M.omega → ∃ j k, M.mem j M.two ∧ M.mem k M.two ∧ Fixed M f i j k) ∧
  ∃ i j k, M.mem i M.omega ∧ j ≠ k ∧ Fixed M f i j k

def Limits (M : Sets.{u}) (c f x y : M.obj) :=
  M.mem x c ∧ M.mem y c ∧ x ≠ y ∧
    ∀ i j k, M.mem i M.omega → Fixed M f i j k → M.app x i = j ∧ M.app y i = k

theorem locksUnique (hc : Cantor M c) (l : Live M c g) (h : GenericChain M g b p f)
    (a : Fixed M f i j k) (d : Fixed M f i v w) : j = v ∧ k = w := by
  obtain ⟨n,t,hn,t1,k1⟩ := a
  obtain ⟨m,s,hm,t2,k2⟩ := d
  rw [(val (graph h.1) t1).2] at k1
  rw [(val (graph h.1) t2).2] at k2
  have common : ∃ x y, M.mem x c ∧ M.mem y c ∧ M.atPair (M.app f n) x y ∧
      M.atPair (M.app f m) x y := by
    rcases (omegaOrdinal M).2.2 _ _ hn hm with e|e|e
    · subst m
      obtain ⟨_,_,x,y,t⟩ := l _ (h.1.2 _ hn).1
      exact ⟨_,_,x,y,t,t⟩
    · obtain ⟨_,_,x,y,t⟩ := l _ (h.1.2 _ hm).1
      exact ⟨_,_,x,y,chainBelow h hm (.inl e) _ t,t⟩
    obtain ⟨_,_,x,y,t⟩ := l _ (h.1.2 _ hn).1
    exact ⟨_,_,x,y,t,chainBelow h hn (.inl e) _ t⟩
  obtain ⟨x,y,hx,hy,tx,ty⟩ := common
  have m1 := graph ((hc _).mp hx)
  have m2 := graph ((hc _).mp hy)
  exact ⟨(val m1 (k1 _ _ tx).1).2.trans (val m1 (k2 _ _ ty).1).2.symm,
    (val m2 (k1 _ _ tx).2).2.trans (val m2 (k2 _ _ ty).2).2.symm⟩

theorem limitExists (hc : Cantor M c) (l : Live M c g)
    (h : GenericChain M g b p f) (r : Resolves M f) : ∃ x y, Limits M c f x y := by
  obtain ⟨x,m,a⟩ := makeGraph (P:=fun i j => ∃ k, Fixed M f i j k)
    (by apply D.binary;unfold Fixed Locks;repeat' foStep)
    (fun i hi => by obtain ⟨_,_,k,_,t⟩ := r.1 i hi;exact ⟨_,k,_,t⟩)
    (fun _ _ _ _ _ _ ⟨_,u⟩ ⟨_,v⟩ => (locksUnique hc l h u v).1)
  obtain ⟨y,n,d⟩ := makeGraph (P:=fun i k => ∃ j, Fixed M f i j k)
    (by apply D.binary;unfold Fixed Locks;repeat' foStep)
    (fun i hi => by obtain ⟨_,_,_,k,t⟩ := r.1 i hi;exact ⟨_,k,_,t⟩)
    (fun _ _ _ _ _ _ ⟨_,u⟩ ⟨_,v⟩ => (locksUnique hc l h u v).2)
  have eq (i j k) (hi : M.mem i M.omega) (e : Fixed M f i j k) :
      M.app x i = j ∧ M.app y i = k := by
    obtain ⟨_,u⟩ := a _ hi
    obtain ⟨_,v⟩ := d _ hi
    exact ⟨(locksUnique hc l h u e).1,(locksUnique hc l h v e).2⟩
  refine ⟨x,y,(hc _).mpr m,(hc _).mpr n,?_,eq⟩
  rintro rfl
  obtain ⟨i,j,k,hi,ne,t⟩ := r.2
  exact ne ((eq _ _ _ hi t).1.symm.trans (eq _ _ _ hi t).2)

theorem uniqueLimits (hc : Cantor M c) (r : Resolves M f)
    (h : Limits M c f x y) (l : Limits M c f p q) : x = p ∧ y = q := by
  have eq (i) (hi : M.mem i M.omega) : M.app x i = M.app p i ∧ M.app y i = M.app q i := by
    obtain ⟨_,_,_,_,t⟩ := r.1 i hi
    have a := h.2.2.2 _ _ _ hi t
    have b := l.2.2.2 _ _ _ hi t
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  exact ⟨graphExt (graph ((hc _).mp h.1)) (graph ((hc _).mp l.1)) (fun _ i => (eq _ i).1),
    graphExt (graph ((hc _).mp h.2.1)) (graph ((hc _).mp l.2.1)) (fun _ i => (eq _ i).2)⟩

end IU611.Hjorth
