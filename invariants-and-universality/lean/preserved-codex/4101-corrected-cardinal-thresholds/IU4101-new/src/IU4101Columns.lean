import IU4101Concrete
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Below (L i k j : V) := succ j i ∨ rel L i k j

def belowF (L i k j : Nat) := alt (succF j i) (relF L i k j)
theorem belowS (s : Nat → V) (L i k j : Nat) :
    sat (belowF L i k j) s ↔ Below (s L) (s i) (s k) (s j) := by
  simp only [Below,belowF,orS,succS,relS]

structure Branch (w L C i : V) : Prop where
  existsAt : ∀ k, k ∈ w → ∃ j, Below L i k j
  lower : ∀ k j, Below L i k j → j ∈ i
  single : ∀ k j t, Below L i k j → Below L i k t → j = t
  product : ∀ x, row C i x ↔ fam x (el w) ∧
    ∀ k j v, Below L i k j → val x k v → row C j v

theorem branches (H : ZF V) {w a L C E Q i : V}
    (lad : ladder w a L) (tw : tower w a L C E Q) (ia : le i a)
    (dom : ∀ b, le b a → lim b → ∀ k, LadderDomain L b k ↔ k ∈ w)
    (pos : ¬ void i) : Branch w L C i := by
  have limit (k j : V) (h : rel L i k j) : lim i := by
    obtain ⟨_,v,_⟩ := h
    exact (typed lad.1 v).1.2
  have eq (k j t : V) (u : Below L i k j) (v : Below L i k t) : j = t := by
    rcases u with u|u <;> rcases v with v|v
    · exact succUniq H u v
    · exact ((limit k t v).2 ⟨j,u⟩).elim
    · exact ((limit k j u).2 ⟨t,v⟩).elim
    · obtain ⟨r,p,x⟩ := u
      obtain ⟨s,q,y⟩ := v
      have e := unique lad.1 q p
      subst s
      rcases lad.2 _ _ p with m|m <;> exact unique m.1 x y
  refine ⟨?_,?_,eq,?_⟩
  · intro k kw
    by_cases s : ∃ j, succ j i
    · obtain ⟨j,h⟩ := s
      exact ⟨j,.inl h⟩
    · obtain ⟨j,h⟩ := (dom i ia ⟨pos,s⟩ k).mpr kw
      exact ⟨j,.inr h⟩
  · rintro k j (h|⟨r,p,q⟩)
    · exact (h j).mpr (.inr rfl)
    · rcases lad.2 _ _ p with m|m <;> exact (typed m.1 q).2
  · intro x
    refine ((tw.2.2.2 i ia).1 x).trans ⟨?_,?_⟩
    · rintro (z|⟨j,s,g⟩|⟨l,g,t⟩)
      · exact (pos z.1).elim
      · exact ⟨retype g (fun _ _ _ => trivial),fun k u v h p =>
          (eq k j u (.inl s) h) ▸ (typed g p).2⟩
      · have e : LadderDomain L i = el w := funext fun k => propext (dom i ia l k)
        refine ⟨e ▸ (show fam x (LadderDomain L i) from g),?_⟩
        rintro k j v (s|rk) p
        · exact (l.2 ⟨j,s⟩).elim
        · exact t k j v rk p
    · rintro ⟨g,t⟩
      by_cases s : ∃ j, succ j i
      · obtain ⟨j,m⟩ := s
        exact .inr (.inl ⟨j,m,retype g (fun k y => t k j y (.inl m))⟩)
      · have l : lim i := ⟨pos,s⟩
        have e : (fun k => ∃ j, rel L i k j) = el w := funext fun k => propext (dom i ia l k)
        exact .inr (.inr ⟨l,e.symm ▸ g,fun k j v h => t k j v (.inr h)⟩)

def Iso (C z i f : V) := graph f (row C i) (row C z) ∧ inj f ∧ onto f (row C z)

def isoF (C z i f : Nat) := both (codeMapF C i z f)
  (both (.all (.all (.all (.imp (valF (f+3) 2 0) (.imp (valF (f+3) 1 0) (.eq 2 1))))))
    (.all (.imp (rowF (C+1) (z+1) 0) (ex (valF (f+2) 0 1)))))
theorem isoS (s : Nat → V) (C z i f : Nat) :
    sat (isoF C z i f) s ↔ Iso (s C) (s z) (s i) (s f) := by
  simp only [isoF,Iso,inj,onto,codeMapS,andS,exS,sat,rowS,valS,push]

def Route (L i R k x y : V) := ∃ j f, Below L i k j ∧ val R j f ∧ val f x y

def routeF (L i R k x y : Nat) := ex (ex (both (belowF (L+2) (i+2) (k+2) 1)
  (both (valF (R+2) 1 0) (valF 0 (x+2) (y+2)))))
theorem routeS (s : Nat → V) (L i R k x y : Nat) :
    sat (routeF L i R k x y) s ↔ Route (s L) (s i) (s R) (s k) (s x) (s y) := by
  simp only [routeF,Route,exS,andS,belowS,valS,push]

structure Routes (w L C i R z : V) : Prop extends Branch w L C i where
  famR : fam R (el i)
  isos : ∀ j f, val R j f → Iso C z j f

namespace Routes
variable {w L C i R z : V} (D : Routes w L C i R z)
include D

theorem ofSlot {k j : V} (h : Below L i k j) :
    ∃ f, Iso C z j f ∧ ∀ u v, Route L i R k u v ↔ val f u v := by
  obtain ⟨f,g⟩ := total D.famR (D.lower _ _ h)
  refine ⟨f,D.isos _ _ g,fun u v => ⟨?_,fun p => ⟨j,f,h,g,p⟩⟩⟩
  rintro ⟨l,t,m,n,r⟩
  have e := D.single _ _ _ m h
  subst l
  exact (unique D.famR n g) ▸ r

theorem existsFor {k x u : V} (h : row C i x) (v : val x k u) :
    ∃ y, Route L i R k u y ∧ row C z y := by
  have hx := (D.product x).mp h
  obtain ⟨j,m⟩ := D.existsAt k (typed hx.1 v).1
  obtain ⟨f,a,b⟩ := D.ofSlot m
  obtain ⟨y,p⟩ := total a.1 (hx.2 _ _ _ m v)
  exact ⟨y,(b u y).mpr p,(typed a.1 p).2⟩

theorem uniq {k x u v : V} (a : Route L i R k x u) (b : Route L i R k x v) :
    u = v := by
  obtain ⟨_,_,h,_,_⟩ := id a
  obtain ⟨f,m,e⟩ := D.ofSlot h
  exact unique m.1 ((e _ _).mp a) ((e _ _).mp b)
end Routes

def SectionAt (w J z o y k t : V) := graph t (el w) Bits ∧
  ∀ n d b, At J z o k n d → val t n b → val y d b

def sectionF (w J z o y k t : Nat) := both (binaryGraphF w t)
  (.all (.all (.all (.imp (atF (J+3) (z+3) (o+3) (k+3) 2 1)
    (.imp (valF (t+3) 2 0) (valF (y+3) 1 0))))))
theorem sectionS (s : Nat → V) (w J z o y k t : Nat) :
    sat (sectionF w J z o y k t) s ↔ SectionAt (s w) (s J) (s z) (s o) (s y) (s k) (s t) := by
  simp only [SectionAt,sectionF,binaryGraphS,andS,atS,valS,sat,push]
  rfl

theorem sectionExists (H : ZF V) {w J z o k y : V} (g : Grid w J z o)
    (kw : k ∈ w) (gy : graph y (el w) Bits) : ∃ t, SectionAt w J z o y k t := by
  obtain ⟨t,h,e⟩ := makeGraph (A := el w) (B := Bits) H ⟨w,fun _ => Iff.rfl⟩
    (fun n b => ∃ d, At J z o k n d ∧ val y d b)
    (ex (both (pairF 1 2 0) (ex (both (atF 4 5 6 7 3 0) (valF 8 0 1)))))
    (push J (push z (push o (push k fun _ => y))))
    (by intros; simp only [exS,andS,pairS,atS,valS,push])
    (fun _ _ _ ⟨_,_,v⟩ => (typed gy v).2) (by
      intro n nw
      obtain ⟨d,p⟩ := g.index H kw nw
      obtain ⟨b,v⟩ := total gy (g.typedAt p).2.2
      refine ⟨b,fun r => ⟨fun ⟨d',q,h⟩ => ?_,fun e => ⟨d,p,e.symm ▸ v⟩⟩⟩
      exact unique gy ((g.slot H q p) ▸ h) v)
  refine ⟨t,h,?_⟩
  intro n d b a v
  obtain ⟨_,d',p,q⟩ := (e n b).mp v
  exact (g.slot H p a) ▸ q

theorem sameGraph (H : ZF V) {X Y Z : V → Prop} {f g : V} (a : graph f X Y) (b : graph g X Z)
    (u : ∀ i x y, val f i x → val g i y → x = y) : f = g := by
  apply graphValUnique H a b
  intro i x
  constructor
  · intro m
    obtain ⟨y,n⟩ := total b (typed a m).1
    exact (u _ _ _ m n).symm ▸ n
  · intro n
    obtain ⟨y,m⟩ := total a (typed b n).1
    exact (u _ _ _ m n) ▸ m

theorem sectionUnique (H : ZF V) {w J z o k y s t : V} (g : Grid w J z o)
    (kw : k ∈ w) (gy : graph y (el w) Bits)
    (a : SectionAt w J z o y k s) (b : SectionAt w J z o y k t) : s = t := by
  apply sameGraph H a.1 b.1
  intro n x v m l
  obtain ⟨d,u⟩ := g.index H kw (typed a.1 m).1
  exact unique gy (a.2 _ _ _ u m) (b.2 _ _ _ u l)
end IU4101.Charts
