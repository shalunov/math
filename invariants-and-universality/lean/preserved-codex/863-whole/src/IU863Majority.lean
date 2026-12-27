import IU863Center
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


open Lean.Grind.OrderedRing
variable {P : Real M → Prop} {B D : N M}
theorem centered_hit (p : Region M P) (s : 16 * mass m (weight P) ≤ volume m)
    {a : Real M} (z : hit P a) :
    28 * volume m ≤ score (centered m P) a := by
  have g := mul_le_mul_of_nonneg_left (score_hit p z) (show 0 ≤ volume m by
    have := vol_pos m; grind)
  have w := (neighborD (weightR p)).atReal a
  unfold score total neighbors centered
  unfold score total neighbors at g
  unfold neighbors at w
  rw [sumAdd _ ((ziC _).mul w) (ziC _),sumMul _ w,sumC,nfull]
  grind

theorem majority_loss (r : Rule (half M) n (ev m) l B D) (p : Region M P)
    (q : Local m P) (s : 16 * mass m (weight P) ≤ volume m) :
    49 * mass l (weight (hit P)) ≤ volume l := by
  have h := variance_score r p q s
  have d := scoreR (centerR m p)
  let v := volume m
  have t := massLe l ((zrC (784*(v*v))).mul (weightR (hitR p))) (d.mul d) (by
    intro a; unfold weight
    by_cases z : hit P a
    · rw [one_yes z]
      have b := centered_hit p s z
      have u := vol_pos m
      have w := mul_nonneg
        (show 0 ≤ score (centered m P) a - 28*v by unfold v; grind)
        (show 0 ≤ score (centered m P) a + 28*v by unfold v; grind)
      grind
    rw [one_no z]; have := square (score (centered m P) a); grind)
  rw [massMul _ (weightR (hitR p))] at t
  unfold energy at h
  apply cancel_le (mul_pos (vol_pos m) (vol_pos m))
  unfold v at t; grind

theorem step_event {i : N M} (r : Rule (half M) n (ev m) l B D) (p : i < n)
    (t : N M) (u a : Real M) (z : lose D m (S i) t u a)
    (e : ¬excluded B m u a) (f : ¬excluded B m u (twist t u a)) :
    hit (lose D m i (S t) u) a := by
  intro h
  apply z
  apply r.apply i p e f
  apply h.map; intro j _ g
  rw [equivariant,move,left_join,right_join]
  exact not_not.mp g

theorem step_weight {i : N M} (r : Rule (half M) n (ev m) l B D) (p : i < n)
    (t : N M) (u a : Real M) :
    weight (lose D m (S i) t u) a ≤
      (weight (excluded B m u) a + weight (fun x => excluded B m u (twist t u x)) a) +
       weight (hit (lose D m i (S t) u)) a := by
  have h := step_event r p t u a
  unfold weight oneAt; grind
end IU863.Labels.Walsh
end
