import IU4101Columns
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- Read the unique bit at the coordinate obtained by interleaving
the child's position with its own bit index. -/
def ReadBit (J z o L i R x d b : V) :=
  ∃ k n u v, At J z o k n d ∧ val x k u ∧ Route L i R k u v ∧ val v n b
def readBitF (J z o L i R x d b : Nat) := ex <| ex <| ex <| ex <|
  both (atF (J+4) (z+4) (o+4) 3 2 (d+4)) <| both (valF (x+4) 3 1) <|
    both (routeF (L+4) (i+4) (R+4) 3 1 0) (valF 0 2 (b+4))

theorem readBitS (s : Nat → V) (J z o L i R x d b : Nat) :
    sat (readBitF J z o L i R x d b) s ↔
    ReadBit (s J) (s z) (s o) (s L) (s i) (s R) (s x) (s d) (s b) := by
  simp only [readBitF,ReadBit,exS,andS,atS,valS,routeS,push]

def Weave (w J z o L i R x y : V) := graph y (el w) Bits ∧
  ∀ d b, val y d b ↔ ReadBit J z o L i R x d b
def weaveF (w J z o L i R x y : Nat) := both (binaryGraphF w y) <|
  .all <| .all <| iffF (valF (y+2) 1 0)
    (readBitF (J+2) (z+2) (o+2) (L+2) (i+2) (R+2) (x+2) 1 0)
theorem weaveS (s : Nat → V) (w J z o L i R x y : Nat) :
    sat (weaveF w J z o L i R x y) s ↔
    Weave (s w) (s J) (s z) (s o) (s L) (s i) (s R) (s x) (s y) := by
  simp only [Weave,weaveF,andS,binaryGraphS,iffS,valS,readBitS,sat,push]
  rfl

variable {w J z o L i R C : V}
theorem weaveUnique (H : ZF V) {x y v : V} (a : Weave w J z o L i R x y)
    (b : Weave w J z o L i R x v) : y = v :=
  graphValUnique H a.1 b.1 (fun m n => (a.2 m n).trans (b.2 m n).symm)

theorem weaveExists (H : ZF V) (g : Grid w J z o)
    (base : ∀ x, row C z x ↔ graph x (el w) Bits)
    (D : Routes w L C i R z) {x : V} (hx : row C i x) :
    ∃ y, Weave w J z o L i R x y := by
  have gx := ((D.product x).mp hx).1
  have bits (d : V) (hd : d ∈ w) : ∃ b, Bits b ∧ ∀ e, ReadBit J z o L i R x d e ↔ e = b := by
    obtain ⟨k,n,a⟩ := g.unpair hd
    obtain ⟨u,v⟩ := total gx (g.typedAt a).1
    obtain ⟨t,m,c⟩ := D.existsFor hx v
    have gt := (base t).mp c
    obtain ⟨b,l⟩ := total gt (g.typedAt a).2.1
    refine ⟨b,(typed gt l).2,fun e => ⟨?_,fun h => ⟨k,n,u,t,a,v,m,h.symm ▸ l⟩⟩⟩
    rintro ⟨k',n',u',t',a',v',m',l'⟩
    obtain ⟨rfl,rfl⟩ := g.components a' a
    have eu := unique gx v' v
    subst u'
    have et := D.uniq m' m
    subst t'
    exact unique gt l' l
  obtain ⟨y,gy,e⟩ := makeGraph (A := el w) (B := Bits) H ⟨w,fun _ => Iff.rfl⟩
    (ReadBit J z o L i R x) (ex (both (pairF 1 2 0) (readBitF 3 4 5 6 7 8 9 2 0)))
    (push J (push z (push o (push L (push i (push R fun _ => x))))))
    (by intros; simp only [exS,andS,pairS,readBitS,push])
    (by intro d b dw h; obtain ⟨r,l,k⟩ := bits d dw; exact ((k b).mp h).symm ▸ l)
    (by intro d dw; obtain ⟨r,_,k⟩ := bits d dw; exact ⟨r,k⟩)
  exact ⟨y,gy,fun d b => (e d b).trans
    (and_iff_right_of_imp fun ⟨_,_,_,_,k,_⟩ => (g.typedAt k).2.2)⟩

theorem unweaveUnique (H : ZF V) (g : Grid w J z o)
    (base : ∀ x, row C z x ↔ graph x (el w) Bits)
    (D : Routes w L C i R z) {x u y : V} (hx : row C i x) (hu : row C i u)
    (a : Weave w J z o L i R x y) (b : Weave w J z o L i R u y) : x = u := by
  have gx := ((D.product x).mp hx).1
  have gu := ((D.product u).mp hu).1
  apply sameGraph H gx gu
  intro k s t m n
  have kw := (typed gx m).1
  obtain ⟨j,hj⟩ := D.existsAt k kw
  obtain ⟨f,hf,e⟩ := D.ofSlot hj
  obtain ⟨p,l,r⟩ := D.existsFor hx m
  obtain ⟨q,v,z'⟩ := D.existsFor hu n
  have p' : SectionAt w J z o y k p :=
    ⟨(base _).mp r,fun d h c idx val' => (a.2 h c).mpr ⟨k,d,s,p,idx,m,l,val'⟩⟩
  have q' : SectionAt w J z o y k q :=
    ⟨(base _).mp z',fun d h c idx val' => (b.2 h c).mpr ⟨k,d,t,q,idx,n,v,val'⟩⟩
  have eq := sectionUnique H g kw a.1 p' q'
  exact hf.2.1 s t q (eq ▸ (e s p).mp l) ((e t q).mp v)

def Unweave (w J z o L i R y k u : V) :=
  ∃ t, SectionAt w J z o y k t ∧ Route L i R k u t
def unweaveF (w J z o L i R y k u : Nat) :=
  ex (both (sectionF (w+1) (J+1) (z+1) (o+1) (y+1) (k+1) 0)
    (routeF (L+1) (i+1) (R+1) (k+1) (u+1) 0))
theorem unweaveS (s : Nat → V) (w J z o L i R y k u : Nat) :
    sat (unweaveF w J z o L i R y k u) s ↔
      Unweave (s w) (s J) (s z) (s o) (s L) (s i) (s R) (s y) (s k) (s u) := by
  simp only [unweaveF,Unweave,exS,andS,sectionS,routeS,push]

theorem unweaveExists (H : ZF V) (g : Grid w J z o)
    (base : ∀ x, row C z x ↔ graph x (el w) Bits)
    (D : Routes w L C i R z) {y : V} (gy : graph y (el w) Bits) :
    ∃ x, row C i x ∧ Weave w J z o L i R x y := by
  obtain ⟨x,gx,e⟩ := makeGraph (A := el w) (B := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (Unweave w J z o L i R y)
    (ex (both (pairF 1 2 0) (unweaveF 3 4 5 6 7 8 9 10 2 0)))
    (push w (push J (push z (push o (push L (push i (push R fun _ => y)))))))
    (by intros; simp only [exS,andS,pairS,unweaveS,push])
    (fun _ _ _ _ => trivial) (by
      intro k kw
      obtain ⟨j,r⟩ := D.existsAt k kw
      obtain ⟨f,m,p⟩ := D.ofSlot r
      obtain ⟨t,l⟩ := sectionExists H g kw gy
      obtain ⟨u,a⟩ := m.2.2 t ((base t).mpr l.1)
      refine ⟨u,fun v => ⟨fun ⟨t',l',b⟩ => ?_,fun h => ⟨t,l,(p v t).mpr (h.symm ▸ a)⟩⟩⟩
      exact m.2.1 v u t ((sectionUnique H g kw gy l' l) ▸ (p v t').mp b) a)
  have cx : row C i x := by
    refine (D.product x).mpr ⟨gx,?_⟩
    intro k j v r h
    obtain ⟨_,t,_,p⟩ := (e k v).mp h
    obtain ⟨f,m,q⟩ := D.ofSlot r
    exact (typed m.1 ((q v t).mp p)).1
  obtain ⟨z',q⟩ := weaveExists H g base D cx
  have eq : z' = y := by
    apply sameGraph H q.1 gy
    intro d b c u v
    obtain ⟨k,n,r,t,h,l,p,m⟩ := (q.2 d b).mp u
    obtain ⟨_,t',s',r'⟩ := (e k r).mp l
    exact unique gy (s'.2 _ _ _ h ((D.uniq p r') ▸ m)) v
  exact ⟨x,cx,eq ▸ q⟩
end IU4101.Charts
