import RR.ModelCellCode
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


def EndAt (x y : N M) :=
  ∃ t, x = cp t 1 ∧ (y = cp t 0 ∨ y = cp (S t) 0)

def StepAt (d x y i : N M) :=
  i < d ∧ EndAt (look x i) (look y i) ∧ ∀ j, j < d → j ≠ i → look x j = look y j

def Face (d l x y : N M) :=
  cell d l x ∧ cell d l y ∧ ∃ i, StepAt d x y i

theorem faceD (d l : N M) : SeqDef M (Face d l) := by
  intro Γ A i j a b
  apply D.and (cellD _ _ a)
  apply D.and (cellD _ _ b)
  unfold StepAt EndAt; fw

theorem ends (e : EndAt x y) : edge x ∧ point y := by
  obtain ⟨t,rfl,rfl|rfl⟩ := e <;> simp only [point,edge,hi_cp,and_self]

theorem excl (e : edge x) (p : point x) : False := nz (e.symm.trans p)

theorem axis_diff (u : StepAt d x y a) (v : StepAt d y z b) : a ≠ b := by
  rintro rfl
  exact excl (ends v.2.1).1 (ends u.2.1).2

theorem endpoint_unique (u : StepAt d x y a) (v : StepAt d x z a)
    (p : code d y) (q : code d z) (e : look y a = look z a) : y = z := by
  apply code_eq p q
  intro i t
  by_cases b : i = a
  · exact b.symm ▸ e
  exact (u.2.2 i t b).symm.trans (v.2.2 i t b)

theorem swap_face (w : cell d l x) (s : cell d l z)
    (u : StepAt d x y a) (v : StepAt d y z b) :
    ∃ t, cell d l t ∧ StepAt d x t b ∧ StepAt d t z a := by
  have e := axis_diff u v
  let t := changeAt d x b (look z b)
  have r : StepAt d x t b := by
    refine ⟨v.1,?_,fun i h f => (away h f _ _).symm⟩
    unfold t
    rw [at_same v.1,u.2.2 b v.1 e.symm]
    exact v.2.1
  refine ⟨t,change_cell w (s.2 _ v.1),r,u.1,?_,?_⟩
  · rw [← r.2.2 a u.1 e,← v.2.2 a u.1 e]
    exact u.2.1
  intro i h f
  by_cases g : i = b
  · subst i;exact at_same h _ _
  exact (r.2.2 i h g).symm.trans ((u.2.2 i h f).trans (v.2.2 i h g))

theorem two_faces (u : StepAt d x y a) (v : StepAt d y z b)
    (r : StepAt d x t b) (s : StepAt d t z a)
    (p : code d y) (q : code d t) (l : code d w)
    (m : StepAt d x w c) (n : StepAt d w z h) : w = y ∨ w = t := by
  by_cases ca : c = a
  · subst c
    exact .inl (endpoint_unique m u l p ((n.2.2 _ u.1 (axis_diff m n)).trans
      (v.2.2 _ u.1 (axis_diff u v)).symm))
  by_cases cb : c = b
  · subst c
    exact .inr (endpoint_unique m r l q ((n.2.2 _ v.1 (axis_diff m n)).trans
      (s.2.2 _ v.1 (axis_diff r s)).symm))
  have f := (ends m.2.1).1
  rw [u.2.2 _ m.1 ca,v.2.2 _ m.1 cb,← n.2.2 _ m.1 (axis_diff m n)] at f
  exact (excl f (ends m.2.1).2).elim

end RR.Internal.Cubical
