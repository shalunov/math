import IU881GridOrbit
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus

variable {J K L₁ : N M → FC M} {r s : Nat}

theorem sq_two (x y z : FC M) : sq (x-z) ≤ 2 * (sq (x-y) + sq (y-z)) := by
  have h := sq_nonnegative (x-y-(y-z))
  simp only [sq,sub_eq_add_neg,re_add,im_add,re_opp,im_opp] at *
  grind only

theorem sq_charge (x y : FC M) : 8*sq x ≤ 9*sq y + 72*sq (x-y) := by
  have h := mul_self_nonneg (8*x.re-9*y.re)
  have g := mul_self_nonneg (8*x.im-9*y.im)
  simp only [sq,sub_eq_add_neg,re_add,im_add,re_opp,im_opp]
  grind only

theorem distance_two (h : Coded J) (g : Coded K) (l : Coded L₁) (m : Nat) (k : N M) :
    distance m k J L₁ ≤ 2*(distance m k J K + distance m k K L₁) := by
  have a := (h.sub g).mass
  have b := (g.sub l).mass
  unfold distance normSum
  rw [← total_add a b,← total_scale _ (a.add b)]
  exact total_mono (h.sub l).mass ((RC.const _).mul (a.add b)) (fun i _ => sq_two _ _ _)

theorem distance_change (p : GPerm m k) (h : Coded J) (g : Coded K) :
    distance m k (fun i => J (p.run i)) (fun i => K (p.run i)) =
      distance m k J K := total_perm p (h.sub g).mass

def variation (p : GPerm m k) (J : N M → FC M) := distance m k J (fun i => J (p.run i))

def iterCost (M : Model.{u}) : Nat → SR M
  | 0 => 0
  | t+1 => 2*(1+iterCost M t)

theorem iter_nonneg (M : Model.{u}) (t : Nat) : 0 ≤ iterCost M t := by
  induction t with
  | zero => exact le_refl _
  | succ t ih => rw [iterCost]; grind only

theorem variation_iter (p : GPerm m k) (h : Coded J) (n : Nat) :
    variation (p.turn n) J ≤ iterCost M n * variation p J := by
  induction n with
  | zero =>
    have e : (fun i => J i - J ((p.turn 0).run i)) = (fun _ => 0) :=
      funext fun i => sub_self _
    unfold variation distance normSum
    rw [e,show (fun _ : N M => sq (0 : FC M)) = (fun _ => 0) from funext fun _ => sq_zero.mpr rfl,
      total_null,iterCost]; grind only
  | succ n ih =>
    have u := distance_two h (h.comp p.fr) ((h.comp (p.turn n).fr).comp p.fr) m k
    rw [distance_change p h (h.comp (p.turn n).fr),
      show (fun i => J ((p.turn n).run (p.run i))) = (fun i => J ((p.turn (n+1)).run i)) from
        funext fun _ => congrArg J (turn_first _ _ _).symm] at u
    rw [iterCost]
    unfold variation at ih ⊢
    grind only

theorem even_variation (p : GPerm m k) (h : Coded J) (g : Coded K) :
    variation (p.turn 2) J ≤
      2*(distance m k J (fun i => K (p.run i)) + distance m k K (fun i => J (p.run i))) := by
  have u := distance_two h (g.comp p.fr) ((h.comp p.fr).comp p.fr) m k
  rw [distance_change p g (h.comp p.fr)] at u
  exact u

theorem turn_twice (p : GPerm m k) (n : Nat) (a : N M) :
    ((p.turn 2).turn n).run a = (p.turn (2*n)).run a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turn_next,ih,Nat.mul_succ]
    rfl

theorem variation_even (p : GPerm m k) (h : Coded J) (g : Coded K) (n : Nat) :
    variation (p.turn (2*n)) J ≤ iterCost M n *
      (2*(distance m k J (fun i => K (p.run i)) + distance m k K (fun i => J (p.run i)))) := by
  have z := variation_iter (p.turn 2) h n
  have t : variation ((p.turn 2).turn n) J = variation (p.turn (2*n)) J := by
    unfold variation
    rw [show (fun i => J (((p.turn 2).turn n).run i)) = (fun i => J ((p.turn (2*n)).run i))
      from funext fun i => congrArg J (turn_twice p n i)]
  rw [t] at z
  exact z.trans (mul_le_mul_of_nonneg_left (even_variation p h g) (iter_nonneg _ _))
end IU881.Freeze.Block.Fourier
