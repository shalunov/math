import DyaTapes
import IU11121Model
/-! The ground partial assignment order. The smaller condition extends the graph. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {p q x y v a b : V.obj}

def Has (V : ZFCModel.{0}) (p x : V.obj) := ∃ y, V.atPair p x y

def Good (V : ZFCModel.{0}) (c o z p : V.obj) :=
  (∀ t, V.mem t p → ∃ x y, V.mem x c ∧ V.mem y c ∧ t = V.ordered x y) ∧
  (∀ x y v, V.atPair p x y → V.atPair p x v → y = v) ∧
  (∃ A, V.AtMost A o ∧ ∀ x, V.mem x A ↔ Has V p x) ∧
  ∀ x, V.mem x c → Eventual V o x → V.atPair p x z

def Valid (V : ZFCModel.{0}) := Good V (C V) V.omega V.empty

theorem good_def (V : ZFCModel.{0}) (c o z p : Nat) :
    V.D (fun s => Good V (s c) (s o) (s z) (s p)) := by
  unfold Good Has Eventual Tail
  sets16410

theorem inputs (h : Valid V p) (e : V.atPair p x y) : V.mem x (C V) ∧ V.mem y (C V) := by
  obtain ⟨i,j,b,d,t⟩ := h.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
  exact ⟨b,d⟩

theorem asMap (h : Valid V p) :
    ∃ A, Count V A ∧ V.sub A (C V) ∧ V.Map p A (C V) := by
  obtain ⟨A,hA,e⟩ := h.2.2.1
  have sub (x) (hx : V.mem x A) : V.mem x (C V) := by
    obtain ⟨_,w⟩ := (e _).mp hx
    exact (inputs h w).1
  have rel : V.Rel A (C V) p (V.atPair p) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro t ht
    obtain ⟨x,y,_,hy,rfl⟩ := h.1 _ ht
    exact ⟨x,y,(e _).mpr ⟨y,ht⟩,hy,rfl⟩
  refine ⟨A,hA,sub,(rel.map ?_).1⟩
  intro x hx
  obtain ⟨y,w⟩ := (e _).mp hx
  exact ⟨y,(inputs h w).2,w,fun z _ t => h.2.1 x z y t w⟩

def first (V : ZFCModel.{0}) : IU11121.Forcing.Order V.toSets where
  valid := Valid V
  below := fun u v => V.sub v u
  refl := fun _ _ _ t => t
  trans := fun _ _ _ e d i t => e i (d i t)

theorem first_presentation (V : ZFCModel.{0}) : Nonempty (Presentation (first V)) := by
  obtain ⟨T,hT⟩ := V.cartesian (C V) (C V)
  obtain ⟨P,hP⟩ := V.cut (V.power T) (push (C V) (push V.omega (V.env V.empty)))
    (fun s => Good V (s 1) (s 2) (s 3) (s 0)) (by apply good_def)
  have val (p) : V.mem p P ↔ Valid V p := by
    refine ⟨fun h => ((hP _).mp h).2,fun h => (hP _).mpr ⟨?_,h⟩⟩
    exact (V.laws.power_spec _ _).mpr fun t m => (hT t).mpr (h.1 _ m)
  obtain ⟨L,hL⟩ := V.relate P P (V.env P) (fun s => V.sub (s 1) (s 0)) (by int16410)
  refine ⟨P,L,val,?_⟩
  intro p q
  constructor
  · intro t
    obtain ⟨u,v,h,k,e⟩ := hL.1 _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨(val _).mp h,(val _).mp k,(hL.2 _ _ h k).mp t⟩
  · exact fun t => (hL.2 _ _ ((val _).mpr t.1) ((val _).mpr t.2.1)).mpr t.2.2

noncomputable def pres (V : ZFCModel.{0}) : Presentation (first V) :=
  Classical.choice (first_presentation V)

theorem weakest (V : ZFCModel.{0}) :
    ∃ p, Valid V p ∧ (∀ x y, V.atPair p x y ↔
      V.mem x (C V) ∧ Eventual V V.omega x ∧ y = V.empty) ∧
      ∀ q, Valid V q → Refines (first V) q p := by
  obtain ⟨E,hE,e⟩ := dyadic_set V
  obtain ⟨p,hp⟩ := V.relate E (C V) (V.env V.empty) (fun s => s 1 = s 2) (by int16410)
  change V.Rel E (C V) p (fun _ y => y = V.empty) at hp
  have row (x y) : V.atPair p x y ↔ V.mem x (C V) ∧ Eventual V V.omega x ∧ y = V.empty := by
    constructor
    · intro h
      obtain ⟨i,j,a,b,t⟩ := hp.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
      exact ⟨((e _).mp a).1,((e _).mp a).2,(hp.2 _ _ a b).mp h⟩
    · rintro ⟨a,b,rfl⟩
      exact (hp.2 _ _ ((e _).mpr ⟨a,b⟩) (zero_real V)).mpr rfl
  have ok : Valid V p := by
    refine ⟨?_,fun i j k u v => ((row i j).mp u).2.2.trans ((row i k).mp v).2.2.symm,
      ⟨E,hE,?_⟩,fun x h t => (row _ _).mpr ⟨h,t,rfl⟩⟩
    · intro t m
      obtain ⟨x,y,u,b,k⟩ := hp.1 _ m
      exact ⟨x,y,((e _).mp u).1,b,k⟩
    · intro x
      rw [e]
      exact ⟨fun h => ⟨_,(row _ _).mpr ⟨h.1,h.2,rfl⟩⟩,fun ⟨_,w⟩ =>
        ⟨((row _ _).mp w).1,((row _ _).mp w).2.1⟩⟩
  refine ⟨p,ok,row,fun q h => ⟨h,ok,?_⟩⟩
  intro t m
  obtain ⟨x,y,u,b,rfl⟩ := hp.1 _ m
  have l := (hp.2 _ _ u b).mp m
  subst y
  exact h.2.2.2 x ((e x).mp u).1 ((e x).mp u).2

end IU13B2.Dyadic
