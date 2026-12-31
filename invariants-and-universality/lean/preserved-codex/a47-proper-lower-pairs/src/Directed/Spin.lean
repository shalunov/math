import Directed.Rotation
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

theorem spin_data (R : Real M) (i : N M) (x : Fn M) (k : N M) :
    data k (spin R i x k) = data k (x k) := by
  unfold data spin
  split
  · rfl
  exact half_twist _ _

theorem spin_bit (R : Real M) (i : N M) (π x : Fn M) (k : N M) :
    question π (spin R i x) k = IU823FO.bx (question π x k) (mark R i k) := by
  by_cases e : hi k = 0
  · have t : mark R i k = 0 := by simp [mark,e]
    have u : question π (spin R i x) k = question π x k := by
      simp only [question,ite_eq_left e,spin_data,spin_main]
    rw [u,t,bxc]
    exact (by simpa [IU823FO.bx] using (question_bool π x k).symm)
  simp only [question,ite_eq_right e,spin,phase_twist]

theorem spin_name (e : Effective π) (a : Inside x₀) (R : Real M) (i : N M) :
    name π (spin R i x₀) = perm R (name π x₀) i := by
  apply Real.by_bit
  intro k
  rw [name_bit e (spin_inside _ _ a),perm,toggle_bit,mask_bit,name_bit e a,spin_bit]

def presentation (e : Effective π) (a : Inside x₀) (R : Real M) (i : N M) :
    Digits (perm R (name π x₀) i) where
  value := spin R i x₀
  lookup := by rw [←spin_name e a];exact enter e (spin_inside _ _ a)
  encode := by rw [←spin_name e a];exact namePC e (Computes.self (spin_inside _ _ a))

def earlierLabel (h : N M) (j : N M) := lo (IU823FO.look h j)
def earlierInput (h : N M) (j : N M) := hi (IU823FO.look h j)

theorem pairedInside (a : Inside r₀) (b : Inside x₀) : Inside (fun k => cp (r₀ k) (x₀ k)) :=
  let n := Num.norm (V.root M)
  graph_exists (((FnV.fixed a).call n).cp ((FnV.fixed b).call n))

theorem earlier_label (a : Inside r₀) (b : Inside x₀) (l : i < k) :
    earlierLabel (past r₀ x₀ k) i = r₀ i := by
  rw [earlierLabel,past,look_tab (pairedInside a b) l,lo_cp]

theorem earlier_input (a : Inside r₀) (b : Inside x₀) (l : i < k) :
    earlierInput (past r₀ x₀ k) i = x₀ i := by
  rw [earlierInput,past,look_tab (pairedInside a b) l,hi_cp]

theorem earlier_label_bit (a : Inside r₀) (b : Inside x₀) (l : i < k) :
    question π (earlierLabel (past r₀ x₀ k)) i = question π r₀ i :=
  question_local _ _ _ _ fun _ t => earlier_label a b (llt t l)

theorem earlier_input_bit (a : Inside r₀) (b : Inside x₀) (l : i < k) :
    question π (earlierInput (past r₀ x₀ k)) i = question π x₀ i :=
  question_local _ _ _ _ fun _ t => earlier_input a b (llt t l)

/-- Instruction at the current auxiliary coordinate. The current
label digit and the other current input are absent. -/
def turnAt (π : Fn M) (k h i x : N M) :=
  if hi k = 0 then x else twist x
    (if lo k = i then question π (earlierLabel h) (IU823FO.cut (hi k) 1) else 0)

theorem turnAt_cancel (π : Fn M) (k h i x : N M) : turnAt π k h i (turnAt π k h i x) = x := by
  unfold turnAt
  split
  · rfl
  exact cancel_twist _ _

theorem turnAt_spin (e : Effective π) (a : Inside r₀) (b : Inside x₀) (i k : N M) (x : Fn M) :
    spin (name π r₀) i x k = turnAt π k (past r₀ x₀ k) i (x k) := by
  unfold spin turnAt
  split
  · rfl
  next l =>
    simp only [mark,ite_eq_right l,name_bit e a,earlier_label_bit a b (phase_pos _ l)]

end Product

end Directed
