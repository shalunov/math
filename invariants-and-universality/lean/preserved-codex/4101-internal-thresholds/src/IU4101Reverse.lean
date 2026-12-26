import IU4101Borel
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- Input from an interval reduction on raw diagrams. The surjectivity
of a quotient map to the larger height is never needed here. -/
def Represents (X P b Q q : V) := graph q (el X) (row Q b) ∧
  ∀ x y, x ∈ X → y ∈ X → (kernel q x y ↔ meet P b x y)

def Reduction (w X B P b C E c T g : V) :=
  graph g (el X) (row C c) ∧ Borel w B T g ∧
  ∀ x y u v, val g x u → val g y v → (meet P b x y ↔ rel E c u v)

/-- Total relation to which the generic selection theorem applies.
Each fiber must be the entire assigned class. -/
def FullRelation (X C c R : V) :=
  (∀ p, p ∈ R → ∃ x y, x ∈ X ∧ row C c y ∧ pair p x y) ∧
  ∀ x, x ∈ X → ∃ y, val R x y

def Selects (w X B C c T R : V) := ∃ D s,
  Core w X B D ∧ graph s (el D) (row C c) ∧ ContinuousOn w B T s ∧
    ∀ x y, val s x y → val R x y

def RangeInto (w X B P b D : V) := ∃ r,
  graph r (el X) (el D) ∧ Borel w B B r ∧
    ∀ x y u v, val r x u → val r y v → (meet P b x y ↔ meet P b u v)

theorem assignmentRelation (H : ZF V) {w a L C E Q c X f : V}
    (T : tower w a L C E Q) (hc : le c a) (pc : ¬ void c)
    (gf : graph f (el X) (row Q c))
    (lad : ladder w a L) (ha : ord a) :
    ∃ R, FullRelation X C c R ∧
      (∀ x y, val R x y ↔ ∃ A, val f x A ∧ y ∈ A) ∧
      ∀ x y u v, val R x u → val R y v → (kernel f x y ↔ rel E c u v) := by
  obtain ⟨q,gq,sq,kq,zq⟩ := quotientMap H T lad ha hc pc
  obtain ⟨Y,hY⟩ := rowSet T.1 hc
  have assign (x A y : V) (v : val f x A) : y ∈ A ↔ val q y A := by
    obtain ⟨t,l⟩ := sq A (typed gf v).2
    refine (zq t A l y).trans ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨Z,r,s⟩ := (kq t y (typed gq l).1 h.1).mpr h.2
      exact (unique gq r l) ▸ s
    · exact ⟨(typed gq h).1,(kq t y (typed gq l).1 (typed gq h).1).mp ⟨A,l,h⟩⟩
  obtain ⟨a',k⟩ := H.2.2.2.1 X Y
  obtain ⟨b,hb⟩ := H.2.2.2.2.1 a'
  obtain ⟨d,hd⟩ := H.2.2.2.2.2.1 b
  obtain ⟨e,he⟩ := H.2.2.2.2.2.1 d
  let R0 := fun p : V => ∃ x y A, pair p x y ∧ val f x A ∧ y ∈ A
  obtain ⟨R,hR⟩ := sep H e R0
    (ex (ex (ex (both (pairF 3 2 1) (both (valF 4 2 0) (.mem 1 0))))))
    (fun _ => f) (by intro; simp only [R0,exS,andS,pairS,valS,sat,push])
  have vr (x y : V) : val R x y ↔ ∃ A, val f x A ∧ y ∈ A := by
    constructor
    · rintro ⟨p,hp,t⟩
      obtain ⟨_,u,v,A,l,g,m⟩ := (hR p).mp hp
      obtain ⟨rfl,rfl⟩ := pairInj t l
      exact ⟨A,g,m⟩
    · rintro ⟨A,l,m⟩
      have xb := (hb x).mpr ⟨X,(k X).mpr (.inl rfl),(typed gf l).1⟩
      have yb := (hb y).mpr ⟨Y,(k Y).mpr (.inr rfl),
        (hY y).mpr (typed gq ((assign x A y l).mp m)).1⟩
      obtain ⟨p,hp⟩ := pairExists H x y
      refine ⟨p,(hR p).mpr ⟨?_,x,y,A,hp,l,m⟩,hp⟩
      obtain ⟨u,v,r,s,t⟩ := hp
      apply (he p).mpr
      intro z hz
      apply (hd z).mpr
      intro i hi
      rcases (t z).mp hz with h|h
      · subst z
        rcases (r i).mp hi with g|g <;> exact g.symm ▸ xb
      · subst z
        rcases (s i).mp hi with g|g
        · exact g.symm ▸ xb
        · exact g.symm ▸ yb
  refine ⟨R,⟨?_,?_⟩,vr,?_⟩
  · intro p hp
    obtain ⟨_,x,y,A,t,l,m⟩ := (hR p).mp hp
    exact ⟨x,y,(typed gf l).1,(typed gq ((assign x A y l).mp m)).1,t⟩
  · intro x hx
    obtain ⟨A,v⟩ := total gf hx
    obtain ⟨y,l⟩ := sq A (typed gf v).2
    exact ⟨y,(vr x y).mpr ⟨A,v,(assign x A y v).mpr l⟩⟩
  · intro x y u v xu yv
    obtain ⟨A,s,t⟩ := (vr x u).mp xu
    obtain ⟨D,l,m⟩ := (vr y v).mp yv
    have h := (assign x A u s).mp t
    have j := (assign y D v l).mp m
    exact (kerEq gf s l).trans ((kerEq gq h j).symm.trans
      (kq u v (typed gq h).1 (typed gq j).1))

/-- The two geometric inputs are independent of any injection.
The selector sees only the actual internal relation, and range recoding
sees only a dense Gδ set. -/
theorem reverseToBorel (H : ZF V) {w a L C E Q b c X B P q T : V}
    (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (hc : le c a) (pc : ¬ void c)
    (raw : Represents X P b Q q)
    (select : ∀ R, FullRelation X C c R → Selects w X B C c T R)
    (recoding : ∀ D, Core w X B D → RangeInto w X B P b D)
    (reverse : emb (row Q b) (row Q c)) :
    ∃ g, Reduction w X B P b C E c T g := by
  obtain ⟨f,gf,if'⟩ := reverse
  obtain ⟨h,gh,hh⟩ := chain H raw.1 gf
  obtain ⟨R,hR,_,kR⟩ := assignmentRelation H tw hc pc gh lad ha
  obtain ⟨D,s,core,gs,cs,rs⟩ := select R hR
  obtain ⟨r,gr,br,kr⟩ := recoding D core
  obtain ⟨g,gg,eg⟩ := chain H gr gs
  refine ⟨g,gg,borelPost H br cs (fun x y => (eg x y).mp),?_⟩
  intro x y u v xu yv
  obtain ⟨i,xi,iu⟩ := (eg x u).mp xu
  obtain ⟨j,yj,jv⟩ := (eg y v).mp yv
  have ai := core.1 i (typed gr xi).2
  have aj := core.1 j (typed gr yj).2
  refine (kr x y i j xi yj).trans ((raw.2 i j ai aj).symm.trans
    (Iff.trans ?_ (kR i j u v (rs i u iu) (rs j v jv))))
  constructor
  · rintro ⟨z,p,l⟩
    obtain ⟨A,m⟩ := total gf (typed raw.1 p).2
    exact ⟨A,(hh i A).mpr ⟨z,p,m⟩,(hh j A).mpr ⟨z,l,m⟩⟩
  · rintro ⟨A,l,n⟩
    obtain ⟨z,p,fz⟩ := (hh i A).mp l
    obtain ⟨z',p',fz'⟩ := (hh j A).mp n
    exact ⟨z,p,(if' z' z A fz' fz) ▸ p'⟩

end IU4101
