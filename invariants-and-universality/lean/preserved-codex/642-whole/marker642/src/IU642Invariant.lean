import IU642Signal

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


/-- Unordered diagrams of three distinct harmonic classes. -/
def Three (M : Model.{u}) (U a b c : M.obj) :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ d, M.mem d U ↔ d = a ∨ d = b ∨ d = c

def Reads (U : M.obj) (r : Real M) := ∃ x y z : Real M,
  Three M U (cls x) (cls y) (cls z) ∧ Signal r (num y z) (num x z) (num x y)

variable {U : M.obj} {a b c x y z r s : Real M}

theorem sumShift (u : Harm a x) (v : Harm b y) (w : Harm c z) :
    weightSum a b c ≼ₕ weightSum x y z :=
  ((shift_num v w).add (shift_num u w)).add (shift_num u v)

theorem reorder (h : Three M U (cls x) (cls y) (cls z))
    (k : Three M U (cls a) (cls b) (cls c)) :
    weightSum a b c ≼ₕ weightSum x y z ∧
    (num y z ≼ₕ num b c ∨ num x z ≼ₕ num b c ∨ num x y ≼ₕ num b c) := by
  have ha := (h.2.2.2 _).mp ((k.2.2.2 _).mpr (.inl (rfl : cls a = cls a)))
  have hb := (h.2.2.2 _).mp ((k.2.2.2 _).mpr (.inr (.inl (rfl : cls b = cls b))))
  have hc := (h.2.2.2 _).mp ((k.2.2.2 _).mpr (.inr (.inr (rfl : cls c = cls c))))
  obtain ⟨ab,ac,bc,_⟩ := k
  rcases ha with u|u|u <;> rcases hb with v|v|v <;> rcases hc with w|w|w
  all_goals try exact (ab (u.trans v.symm)).elim
  all_goals try exact (ac (u.trans w.symm)).elim
  all_goals try exact (bc (v.trans w.symm)).elim
  all_goals
    rw [cls_eq] at u v w
    have q := sumShift u v w
    have p := shift_num (hs v) (hs w)
    have p' := shift_num (hs w) (hs v)
    rw [show num c b = num b c from funext (num_flip c b)] at p'
    constructor
    · apply q.chain; apply bdd_of; intro n
      simp only [weightSum,more,num_flip,add_assoc,add_comm,add_left_comm,le_refl]
    first | exact .inl p | exact .inl p' | exact .inr (.inl p) | exact .inr (.inl p') |
      exact .inr (.inr p) | exact .inr (.inr p')

theorem readBound (h : Three M U (cls x) (cls y) (cls z))
    (k : Three M U (cls a) (cls b) (cls c))
    (u : Signal r (num y z) (num x z) (num x y))
    (v : Signal s (num b c) (num a c) (num a b)) (i : N M) :
    codeNum r i ≤ codeNum s i + 1 := by
  obtain ⟨p,q⟩ := reorder h k
  apply u.1.compare
  have f : codeNum r i ⊙ weightSum x y z ≼ₕ den i ⊙ num b c := by
    obtain ⟨d,e,g,_⟩ := u.2.2.2 i
    rcases q with t|t|t
    · exact d.chain (t.scale _)
    · exact e.chain (t.scale _)
    exact g.chain (t.scale _)
  exact (f.chain (v.2.2.2 i).2.2.2).chain (p.scale _)

theorem readUnique (h : Reads U r) (k : Reads U s) : r = s := by
  obtain ⟨_,_,_,a,b⟩ := h
  obtain ⟨_,_,_,c,d⟩ := k
  exact ratioUnique (readBound a c b d) (readBound c a d b)

def Output (M : Model.{u}) (U z : M.obj) := ∃ r : Real M, z = cls r ∧ Reads U r
def readout (M : Model.{u}) (U : M.obj) := pick (cls (blank M)) (Output M U)

theorem readout_eq (u : Reads U r) : readout M U = cls r := by
  apply pick_spec (p:=Output M U) ⟨r,rfl,u⟩
  rintro _ ⟨s,rfl,k⟩
  exact congrArg cls (readUnique k u)

theorem readout_color (M : Model.{u}) (U : M.obj) : ∃ r : Real M, readout M U = cls r := by
  by_cases h : ∃ r : Real M, Reads U r
  · obtain ⟨r,u⟩ := h; exact ⟨r,readout_eq u⟩
  refine ⟨blank M,?_⟩
  unfold readout pick
  split
  · rename_i e
    obtain ⟨_,⟨r,_,u⟩,_⟩ := e
    exact (h ⟨r,u⟩).elim
  rfl
end IU823FO.CM642
