import SameLevels824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- The triangular lexicographic order of ordinal pairs. -/
def tri (M : Sets.{u}) (a b : M.obj) :=
  M.Ordinal a ∧ (b = a ∨ M.mem b a)
def before (M : Sets.{u}) (a b c d : M.obj) :=
  tri M c d ∧ (M.mem c a ∨ (c = a ∧ M.mem d b))
def earlier (M : Sets.{u}) (x y : M.obj) :=
  ∃ a b c d, x = M.ordered a b ∧ y = M.ordered c d ∧ before M a b c d
def frame (M : Sets.{u}) (X E : M.obj) :=
  (∀ x, M.mem x X → ∃ a b, tri M a b ∧ x = M.ordered a b) ∧
  (∀ x y, M.mem x X → (Rank.child M X E x y ↔ earlier M x y))

namespace F
def triF (a b : Nat) := both (Rank.F.ordinal a) (either (.eq b a) (.mem b a))
def beforeF (a b c d : Nat) := both (triF c d)
  (either (.mem c a) (both (.eq c a) (.mem d b)))
def earlierF (x y : Nat) := someQ (someQ (someQ (someQ (both (ord (x+4) 3 2)
  (both (ord (y+4) 1 0) (beforeF 3 2 1 0))))))
def frameF (X E : Nat) := both
  (.all (.imp (.mem 0 (X+1)) (someQ (someQ (both (triF 1 0) (ord 2 1 0))))))
  (.all (.all (.imp (.mem 1 (X+2)) (equiv (Rank.F.ch (X+2) (E+2) 1 0) (earlierF 1 0)))))

theorem tri_ok (v : Nat → M.obj) (a b : Nat) : (triF a b).holds M.mem v ↔ tri M (v a) (v b) := by
  simp only [triF,both_ok,Rank.F.ordinal_ok _,either_ok,eq_ok,mem_ok,tri]
include h
theorem earlier_ok (v : Nat → M.obj) (x y : Nat) :
    (earlierF x y).holds M.mem v ↔ earlier M (v x) (v y) := by
  simp only [earlierF,some_ok,both_ok,ord_ok _ h,beforeF,tri_ok _,either_ok,mem_ok,eq_ok,
    push,earlier,before]
theorem frame_ok (v : Nat → M.obj) (X E : Nat) :
    (frameF X E).holds M.mem v ↔ frame M (v X) (v E) := by
  simp only [frameF,both_ok,all_ok,imp_ok,mem_ok,some_ok,tri_ok _,ord_ok _ h,
    equiv_ok,Rank.F.ch_ok h _,earlier_ok h _,push,frame]
end F

variable {X E a b c d : M.obj}
include h
theorem earlier_iff : earlier M (M.ordered a b) (M.ordered c d) ↔ before M a b c d := by
  constructor
  · rintro ⟨_,_,_,_,u,v,e⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj u
    obtain ⟨rfl,rfl⟩ := h.ordered_inj v
    exact e
  · exact fun e => ⟨_,_,_,_,rfl,rfl,e⟩

omit h in
theorem tri_second (v : tri M a b) : M.Ordinal b := by
  rcases v with ⟨o,rfl|m⟩
  · exact o
  · exact ZF.downward o m

theorem frame_exists (u : tri M a b) :
    ∃ X E, frame M X E ∧ M.mem (M.ordered a b) X := by
  let B := M.succ a
  have o := h.succ_ord u.1
  let q := someQ (someQ (both (ord 2 1 0) (both (F.triF 1 0) (.mem 1 3))))
  obtain ⟨X,m⟩ := h.separation q (fun _ => B) (M.power (M.power B))
  have x : ∀ t, M.mem t X ↔ ∃ i j, t = M.ordered i j ∧ tri M i j ∧ M.mem i B := by
    intro t
    rw [m]
    simp only [q,some_ok,both_ok,ord_ok _ h,F.tri_ok _,mem_ok,push]
    refine ⟨And.right,fun v => ⟨?_,v⟩⟩
    obtain ⟨i,j,rfl,w,e⟩ := v
    exact h.ordered_in e (w.2.elim (fun z => z.symm ▸ e) (o.1 i e j))
  let r := someQ (someQ (both (ord 2 1 0) (F.earlierF 1 0)))
  obtain ⟨E,y⟩ := h.separation r (fun _ => X) (M.power (M.power X))
  refine ⟨X,E,⟨?_,?_⟩,(x _).mpr ⟨_,_,rfl,u,(h.succ_iff ..).mpr (.inl rfl)⟩⟩
  · intro t z
    obtain ⟨i,j,rfl,d,_⟩ := (x _).mp z
    exact ⟨i,j,d,rfl⟩
  · intro t v m
    constructor
    · rintro ⟨_,e⟩
      obtain ⟨_,g⟩ := (y _).mp e
      simp only [r,some_ok,both_ok,ord_ok _ h,F.earlier_ok h _,push] at g
      obtain ⟨i,j,k,e⟩ := g
      obtain ⟨rfl,rfl⟩ := h.ordered_inj k
      exact e
    · intro z
      have w : M.mem v X := by
        obtain ⟨i,j,rfl,_,n⟩ := (x _).mp m
        obtain ⟨_,_,k,l,e,rfl,t,g⟩ := z
        obtain ⟨rfl,rfl⟩ := h.ordered_inj e
        exact (x _).mpr ⟨k,l,rfl,t,g.elim (o.1 _ n _) (fun r => r.1.symm ▸ n)⟩
      refine ⟨w,(y _).mpr ⟨h.ordered_in m w,?_⟩⟩
      simp only [r,some_ok,both_ok,ord_ok _ h,F.earlier_ok h _,push]
      exact ⟨_,_,rfl,z⟩
end Brief824.Relative
