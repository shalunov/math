import IU611InvariantTests

/-! Compress any well-ordered separating family to length below Θ.
Use the least distinguishing index for each pair, with no choice of a
representative of any quotient class. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

def Differs (M : Sets.{u}) (f x y i : M.obj) :=
  ∃ w, M.atPair f i w ∧ ¬ (M.mem x w ↔ M.mem y w)

def Distinction (M : Sets.{u}) (d f x y i : M.obj) :=
  M.mem i d ∧ Differs M f x y i ∧ ∀ j, M.mem j i → ¬ Differs M f x y j

theorem D.differs {f x y i : α → M.obj} (hf : E.V f) (hx : E.V x)
    (hy : E.V y) (hi : E.V i) :
    D E (fun z => Differs M (f z) (x z) (y z) (i z)) := by unfold Differs;fo

theorem D.distinction {d f x y i : α → M.obj} (hd : E.V d) (hf : E.V f)
    (hx : E.V x) (hy : E.V y) (hi : E.V i) :
    D E (fun z => Distinction M (d z) (f z) (x z) (y z) (i z)) := by
  unfold Distinction;repeat' first | apply D.differs | foStep

theorem Distinction.unique (o : M.Ordinal d)
    (h : Distinction M d f x y i) (k : Distinction M d f x y j) : i = j :=
  leastUnique (memberOrd o h.1) (memberOrd o k.1) h.2.1 k.2.1 h.2.2 k.2.2

theorem Separates.distinguish (e : Separates M c r d f)
    (hx : M.mem x c) (hy : M.mem y c) (n : ¬ M.atPair r x y) :
    ∃ i, Distinction M d f x y i := by
  have ex : ∃ i, M.mem i d ∧ Differs M f x y i := by
    apply Classical.byContradiction
    intro bad
    apply n
    apply (e.2.2.2 _ _ hx hy).mpr
    intro i hi
    exact Classical.byContradiction fun p => bad ⟨_,hi,_,(e.2.1.2 _ hi).2,p⟩
  obtain ⟨_,l,k⟩ := ex
  obtain ⟨_,m,q,u⟩ := minimal (P:=Differs M f x y)
    (by apply D.unary;apply D.differs <;> fo) l k
  exact ⟨_,m,q,fun j hj => u _ (e.1.1 _ m _ hj) hj⟩

theorem Separates.thin (h : Separates M c r d f) (hc : Cantor M c) :
    ∃ b, M.sub b d ∧ RealImage M c b ∧ ∀ x y, M.mem x c → M.mem y c →
      (M.atPair r x y ↔ ∀ i, M.mem i b → (M.mem x (M.app f i) ↔ M.mem y (M.app f i))) := by
  obtain ⟨b,hb⟩ := separate d (P:=fun i =>
    ∃ x y, M.mem x c ∧ M.mem y c ∧ Distinction M d f x y i)
    (by repeat' first | apply D.distinction | foStep)
  have sub : M.sub b d := fun _ k => ((hb _).mp k).1
  refine ⟨_,sub,?_,fun x y hx hy => ?_⟩
  · obtain ⟨t,k⟩ := productExists c c
    let R := fun z i => ∃ x y, z = M.ordered x y ∧ Distinction M d f x y i
    have dr : DefRel M R := by apply D.binary;unfold R;repeat' first | apply D.distinction | foStep
    apply partialRange dr ((realSelf c).product (realSelf c) hc k)
    · intro i hi
      obtain ⟨_,_,_,a,e,p⟩ := (hb _).mp hi
      exact ⟨_,(k _).mpr ⟨_,_,a,e,rfl⟩,_,_,rfl,p⟩
    rintro _ _ _ _ _ _ ⟨_,_,rfl,p⟩ ⟨_,_,eq,q⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
    exact p.unique h.1 q
  refine ⟨fun p i hi => (h.2.2.2 _ _ hx hy).mp p i (sub i hi),fun k => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨i,l⟩ := h.distinguish hx hy no
  have m := k _ ((hb _).mpr ⟨l.1,_,_,hx,hy,l⟩)
  obtain ⟨_,e,n⟩ := l.2.1
  rw [(val (graph h.2.1) e).2] at n
  exact n m

theorem Separates.shorten (h : Separates M c r d f) (hc : Cantor M c) :
    ∃ a g, Separates M c r a g ∧ RealImage M c a := by
  obtain ⟨b,sub,sm,eq⟩ := h.thin hc
  obtain ⟨a,p,o,mp,inj,onto⟩ := rankSubset h.1 sub
  obtain ⟨g,mg,e⟩ := makeGraph (P:=fun i y => ∃ j, M.atPair p j i ∧ M.atPair f j y)
    (a:=a) (b:=M.power c) (by apply D.binary;fo) (by
      intro i hi
      obtain ⟨_,hx,rfl⟩ := onto _ hi
      exact ⟨_,(h.2.1.2 _ (sub _ hx)).1,_,(mp.2 _ hx).2,(h.2.1.2 _ (sub _ hx)).2⟩)
    (by
      rintro _ _ _ _ _ _ ⟨_,r,l⟩ ⟨_,s,n⟩
      obtain rfl := inj _ _ (val (graph mp) r).1 (val (graph mp) s).1
        ((val (graph mp) r).2.symm.trans (val (graph mp) s).2)
      exact (val (graph h.2.1) l).2.trans (val (graph h.2.1) n).2.symm)
  have atIndex (i) (hi : M.mem i b) : M.app g (M.app p i) = M.app f i := by
    obtain ⟨_,l,n⟩ := e _ (mp.2 _ hi).1
    obtain rfl := inj _ _ hi (val (graph mp) l).1 (val (graph mp) l).2
    exact (val (graph h.2.1) n).2
  refine ⟨_,_,⟨o,mg,?_,?_⟩,sm.forward mp onto⟩
  · intro i hi
    obtain ⟨_,l,rfl⟩ := onto _ hi
    rw [atIndex _ l]
    exact h.2.2.1 _ (sub _ l)
  intro x y hx hy
  rw [eq _ _ hx hy]
  constructor
  · intro u i hi
    obtain ⟨_,l,rfl⟩ := onto _ hi
    rw [atIndex _ l]
    exact u _ l
  intro u i hi
  have k := u _ (mp.2 _ hi).1
  rw [atIndex _ hi] at k
  exact k

theorem RealImage.belowTheta (h : RealImage M c d) (o : M.Ordinal d)
    (ht : IsTheta M c t) : M.mem d t := by
  rcases ordinalCompare o ht.1 with rfl|l|l
  · exact (ht.2.2.1 (h.total ht.2.1)).elim
  · exact l
  exact (ht.2.2.1 ((h.sub (o.1 _ l)).total ht.2.1)).elim

end IU611.L
