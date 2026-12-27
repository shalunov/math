import IU882RayDriver
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}


def two (M : Model.{u}) : N M := S 1
theorem two0 : two M ≠ 0 := sn _
theorem two1 : two M ≠ 1 := ne_of_lt (next (1 : N M)) |>.symm

def hue (s i j t : N M) :=
  if j = i then cp (opp s) t
  else cp s (lift (if j = (if i = 0 then 1 else if i = 1 then two M else 0) then 0 else 1) t)
def lens (s i x : N M) :=
  hue s i (if lo x = 0 then 0 else if lo x = 1 then 1 else two M) (hi x)
def legal (j : N M) := j = 0 ∨ j = 1 ∨ j = two M

theorem dLens (s j : N M) (d : Num A a) : Num A (fun i => lens s j (a i)) := by
  unfold lens hue lift; fd
theorem showHue {j : N M} (l : legal j) (s i t) : lens s i (cp j t) = hue s i j t := by
  rcases l with rfl|rfl|rfl <;>
    simp only [lens,lo_cp,hi_cp,ite_true,ite_eq_right nz,ite_eq_right two0,ite_eq_right two1]
theorem owned {j : N M} (l : legal j) (s t) : lens s j (cp j t) = cp (opp s) t := by
  rw [showHue l,hue,ite_eq_left rfl]
theorem foreign {i j : N M} (l : legal j) (d : j ≠ i) (s t) : lo (lens s i (cp j t)) = s := by
  rw [showHue l,hue,ite_eq_right d,lo_cp]

macro "wheel" : tactic => `(tactic| simp only [hue,ite_true,ite_eq_right nz,ite_eq_right two0,
  ite_eq_right two1,ite_eq_right (Ne.symm nz),ite_eq_right (Ne.symm two1),
  ite_eq_right (Ne.symm two0),rotA,rotB,rotC])

theorem spin (s x : N M) :
    turn s (lens s 1 x) = lens s 0 x ∧
    turn s (lens s (two M) x) = lens s 1 x ∧
    turn s (lens s 0 x) = lens s (two M) x := by
  unfold lens
  split <;> try split
  all_goals wheel <;> simp

theorem equalEdges (s x y : N M) :
    rel (lens s 0 x) (lens s 0 y) = rel (lens s 1 x) (lens s 1 y) ∧
    rel (lens s 0 x) (lens s 0 y) = rel (lens s (two M) x) (lens s (two M) y) := by
  obtain ⟨a,b,c⟩ := spin s y
  unfold lens at a b c ⊢
  generalize (if lo y = 0 then (0 : N M) else if lo y = 1 then 1 else two M) = k at a b c ⊢
  generalize hue s 0 k (hi y) = u at a b c ⊢
  generalize hue s 1 k (hi y) = v at a b c ⊢
  generalize hue s (two M) k (hi y) = w at a b c ⊢
  split <;> try split
  all_goals wheel <;> simp only [shift_rel,ite_true,ite_eq_right nz,a,b,c,and_self]
end IU882.Ray
