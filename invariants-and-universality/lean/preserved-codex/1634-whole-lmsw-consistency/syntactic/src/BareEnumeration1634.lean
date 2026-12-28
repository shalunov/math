import BareSuccessor1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000
namespace IU1634.Bare
open IU16410 (Sets push)
open IU16410.CohenRealization.Weak
open IU1634.Syntax (OrdinaryZFC)
variable {M : Sets.{0}} (h : OrdinaryZFC M) {a b i j k f : M.obj}

def Inf (M : Sets.{0}) (w k : M.obj) := M.Card k ∧ (k = w ∨ M.mem w k)
def Enum (M : Sets.{0}) (w i k f : M.obj) :=
  Inf M w k ∧ Graph M i k f ∧
    (∀ x y u v, M.atPair f x u → M.atPair f y v → (M.mem x y ↔ M.mem u v)) ∧
    ∀ t, (M.mem t k ∧ Inf M w t) ↔ ∃ x, M.atPair f x t

def At (M : Sets.{0}) (w i k : M.obj) := ∃ f, Enum M w i k f

include h
theorem enumD (w i k f : Nat) : D M (fun s => Enum M (s w) (s i) (s k) (s f)) := by
  apply D.both (infD h w k)
  apply D.both (D.graph h.toValOperations i k f)
  apply D.both
  · apply D.every
    apply D.every
    apply D.every
    apply D.every
    exact (D.atPair h.toValOperations (f+4) 3 1).imp
      ((D.atPair h.toValOperations (f+4) 2 0).imp ((D.atom M 3 2).iff (D.atom M 1 0)))
  · apply D.every
    apply D.iff ((D.atom M 0 (k+1)).both (infD h (w+1) 0))
    exact D.some (D.atPair h.toValOperations (f+2) 0 1)

theorem atD (w i k : Nat) : D M (fun s => At M (s w) (s i) (s k)) :=
  D.some (enumD h (w+1) (i+1) (k+1) 0)

theorem aleph_of (a : At M M.omega i k) : M.IsAleph i k := by
  obtain ⟨g,c,m,inc,ran⟩ := a
  have u := m.toMap h.toValOperations
  refine ⟨c,g,u,fun x y hx hy => inc _ _ _ _ (u.2 _ hx).2 (u.2 _ hy).2,fun t => ?_⟩
  refine (ran t).trans ?_
  constructor
  · rintro ⟨x,r⟩
    exact ⟨x,(m.fields h.toValOperations r).1,m.app_eq h.toValOperations r⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,(u.2 _ hx).2⟩

theorem restrict_enum (e : Enum M M.omega i k f)
    (o : M.Ordinal i) (p : M.atPair f j b) : At M M.omega j b := by
  obtain ⟨cap,g,inc,ran⟩ := e
  obtain ⟨ji,bk⟩ := g.fields h.toValOperations p
  obtain ⟨F,r⟩ := cut h.toFragment f (env j)
    (fun s => ∃ x y, M.mem x (s 1) ∧ s 0 = M.ordered x y) (by
      apply D.some
      apply D.some
      exact (D.atom M 1 3).both (D.orderedEq h.toValOperations 2 1 0))
  have row {x y} : M.atPair F x y ↔ M.mem x j ∧ M.atPair f x y := by
    constructor
    · intro m
      obtain ⟨u,_,_,n,z⟩ := (r _).mp m
      obtain ⟨rfl,rfl⟩ := h.toValOperations.ordered_injective z
      exact ⟨n,u⟩
    · exact fun ⟨m,n⟩ => (r _).mpr ⟨n,x,y,m,rfl⟩
  refine ⟨F,((ran _).mpr ⟨j,p⟩).2,⟨?_,?_⟩,?_,?_⟩
  · intro t m
    obtain ⟨n,x,y,hx,rfl⟩ := (r _).mp m
    exact ⟨x,y,hx,(inc _ _ _ _ n p).mp hx,rfl⟩
  · intro x hx
    obtain ⟨y,m,u⟩ := g.2 _ (o.1 _ ji _ hx)
    exact ⟨y,row.mpr ⟨hx,m⟩,fun _ q => u _ (row.mp q).2⟩
  · exact fun _ _ _ _ l m => inc _ _ _ _ (row.mp l).2 (row.mp m).2
  · intro t
    constructor
    · rintro ⟨tb,inf⟩
      have kt := cap.1.1.1 _ bk _ tb
      obtain ⟨x,m⟩ := (ran t).mp ⟨kt,inf⟩
      exact ⟨x,row.mpr ⟨(inc _ _ _ _ m p).mpr tb,m⟩⟩
    · rintro ⟨x,m⟩
      obtain ⟨u,v⟩ := row.mp m
      exact ⟨(inc _ _ _ _ v p).mp u,((ran _).mpr ⟨x,v⟩).2⟩

theorem smaller_at (e : At M M.omega i k) (o : M.Ordinal i) (m : M.mem j i) :
    ∃ b, M.mem b k ∧ At M M.omega j b := by
  obtain ⟨f,t⟩ := e
  obtain ⟨b,v,_⟩ := t.2.1.2 _ m
  exact ⟨b,(t.2.1.fields h.toValOperations v).2,restrict_enum h t o v⟩

theorem index_of (e : At M M.omega i k) (o : M.Ordinal i)
    (t : M.mem b k) (inf : M.InfiniteCard b) :
    ∃ j, M.mem j i ∧ At M M.omega j b := by
  obtain ⟨f,u⟩ := e
  obtain ⟨x,r⟩ := (u.2.2.2 b).mp ⟨t,inf⟩
  exact ⟨x,(u.2.1.fields h.toValOperations r).1,restrict_enum h u o r⟩

end IU1634.Bare
