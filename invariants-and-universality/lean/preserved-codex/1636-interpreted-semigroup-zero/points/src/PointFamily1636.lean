import PointEmbedding1636

/-! Arbitrary internal semigroup families, with externally allowed
hosts. Only multiplication is preserved. A host need not have a zero. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

def Zeroed {V : Ultra A} (X F o : Obj V) :=
  o ∈ X ∧ ∀ x ∈ X, App F o x o ∧ App F x o o

def ZeroGuest {V : Ultra A} (X F o : Obj V) :=
  Binary X F ∧ SemigroupReduct X F F ∧ Zeroed X F o ∧ ∃ J, Inj J X (card V lam)

def SemiRow {V : Ultra A} (H i X G J : Obj V) :=
  Edge H i (opair X (opair G G)) ∧ Presented X G J

def Received {V : Ultra A} (H X F i : Obj V) :=
  ∃ Y G L, Edge H i (opair Y (opair G G)) ∧ MapsMul L X Y F G

def SemiFamily {V : Ultra A} (I H : Obj V) :=
  (∃ D, Arr H I D) ∧ ∀ i ∈ I, ∃ X G J, SemiRow H i X G J

def ZeroCovers {V : Ultra A} (I H : Obj V) :=
  SemiFamily I H ∧ ∀ X F o, ZeroGuest X F o → ∃ i ∈ I, Received H X F i

def ZeroExact (V : Ultra A) :=
  (∃ H, ZeroCovers (card V theta) H) ∧ ∀ I ∈ card V theta, ¬ ∃ H, ZeroCovers I H

namespace SectionName
theorem zero_guest (x f o : Name A) :
    Local (fun V => ZeroGuest (obj V x) (obj V f) (obj V o)) := by
  unfold ZeroGuest Zeroed
  exact ((raw x).binary (raw f)).and ((semigroup_class x f f).and
    ((((raw o).belongs (raw x)).and (Local.all fun y => ((raw y).belongs (raw x)).imp
      (((raw f).app (raw o) (raw y) (raw o)).and ((raw f).app (raw y) (raw o) (raw o))))).and
      (Local.ex fun j => (raw j).injective (raw x) (at_card lam))))

theorem semi_row (h i x g j : Name A) :
    Local (fun V => SemiRow (obj V h) (obj V i) (obj V x) (obj V g) (obj V j)) :=
  ((raw h).edge (raw i) ((raw x).ordered ((raw g).ordered (raw g)))).and (presented x g j)

theorem received (h x f i : Name A) :
    Local (fun V => Received (obj V h) (obj V x) (obj V f) (obj V i)) := by
  unfold Received
  exact Local.ex fun y => Local.ex fun g => Local.ex fun l =>
    ((raw h).edge (raw i) ((raw y).ordered ((raw g).ordered (raw g)))).and (maps_mul l x y f g)

theorem semi_family (i h : Name A) :
    Local (fun V => SemiFamily (obj V i) (obj V h)) := by
  unfold SemiFamily
  exact (Local.ex fun d => (raw h).arrow (raw i) (raw d)).and
    (Local.all fun t => ((raw t).belongs (raw i)).imp (Local.ex fun x =>
      Local.ex fun g => Local.ex fun j => semi_row h t x g j))

theorem zero_covers (i h : Name A) :
    Local (fun V => ZeroCovers (obj V i) (obj V h)) := by
  unfold ZeroCovers
  exact (semi_family i h).and (Local.all fun x => Local.all fun f =>
    Local.all fun o => (zero_guest x f o).imp (Local.ex fun t =>
      ((raw t).belongs (raw i)).and (received h x f t)))
end SectionName

theorem zero_upper (a : Arithmetic U) : ∃ H, ZeroCovers (card U theta) H := by
  obtain ⟨H,⟨D,h⟩,legal,hit⟩ := (three_covers a).2.2
  refine ⟨H,⟨⟨D,h⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨w,_,ew⟩ := h.value hi
    obtain ⟨X,F,G,rfl,f,_,⟨rfl,s⟩,j⟩ := legal i w ew
    obtain ⟨J,u⟩ := (small_iff a X).mp j
    exact ⟨X,F,J,ew,f,⟨rfl,s⟩,u⟩
  · rintro X F _ ⟨f,s,_,j⟩
    obtain ⟨i,hi,Y,B,C,ew,L,l,k,_⟩ := hit X F F ⟨f,f,s,(small_iff a X).mpr j⟩
    obtain ⟨Z,R,T,eq,_,_,⟨rfl,_⟩,_⟩ := legal i _ ew
    obtain ⟨_,e⟩ := (opair_eq U).mp eq
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp e
    exact ⟨i,hi,Y,_,L,ew,l,k⟩
end IU.Model1636.Extension
