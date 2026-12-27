import IU881GridAverage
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

variable {J K : N M → SR M}

theorem has_real_sum (h : RC J) (m : Nat) (k : N M) :
    gsum m k (incFun J) = inc (totalMass m k J) := by
  have t := gsum_cnj h.lift m k
  rw [show (fun i => cnj (inc (J i))) = incFun J from funext fun _ => inc_conj _] at t
  have z := congrArg FC.im t
  change (gsum m k (incFun J)).im = -(gsum m k (incFun J)).im at z
  refine FC.ext rfl ?_
  change (gsum m k (incFun J)).im = 0
  grind only

theorem basis_origin (m : Nat) (k x : N M) : basis m k (origin M m) x = 1 := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [origin,basis,lo_cp,hi_cp,mode_swap,mode_zero,ih]; grind only

theorem ft_origin (h : RC J) (m : Nat) (k : N M) :
    gridFt m k (incFun J) (origin M m) = inc (totalMass m k J) := by
  rw [gridFt,← has_real_sum h]
  apply congrArg (gsum m k)
  funext i
  rw [basis_swap,basis_origin]; grind only

theorem ft_constant (g : grid m k a) (z : SR M) :
    gridFt m k (fun _ => inc z) a =
      if a = origin M m then inc (z*volume m k) else 0 := by
  have c := (basis_matrix m k).col a
  have e : (fun i => basis m k i a) = gpair m k a (origin M m) := by
    funext i
    rw [gpair,basis_origin,basis_swap m k i a,show cnj (1 : FC M) = 1 from inc_conj 1]; grind only
  rw [gridFt,gsum_mul _ c,e,grid_orthogonal g (origin_mem _ _),inc_mul]
  split <;> grind only

def variance (m : Nat) (k : N M) (J : N M → SR M) :=
  err2 m k J (fun _ => avg m k J)

theorem centered_mass (h : RC J) (m : Nat) (k : N M) :
    spectralMass m k (gridFt m k (incFun J)) =
      (volume m k * variance m k J) * volume m k := by
  let z := avg m k J
  have t : Coded (incFun J) := h.lift
  have u : Coded (incFun (fun _ : N M => z)) := Coded.const _
  change _ = (volume m k * err2 m k J (fun _ => z)) * volume m k
  rw [← err_volume,← distance_parseval t u]
  apply total_congr (awakeC (gridFtC t m k) m)
    ((gridFtC t m k).sub (gridFtC u m k)).mass
  intro i g
  change awake m (gridFt m k (incFun J)) i =
    sq (gridFt m k (incFun J) i - gridFt m k (fun _ => inc z) i)
  rw [ft_constant g,awake]
  by_cases p : i = origin M m
  · rw [ite_eq_left p,ite_eq_left p,p,ft_origin h]
    have w : z * volume m k = totalMass m k J := (mul_comm _ _).trans (avg_times _ _ _)
    rw [w,sub_self]; exact (sq_zero.mpr rfl).symm
  rw [ite_eq_right p,ite_eq_right p,sub_zero]

theorem origin_only (g : grid m (0 : N M) a) : a = origin M m := by
  apply grid_ext g (origin_mem _ _)
  intro r p
  have t := axis_mem g p
  rw [pow_zero] at t
  rw [origin_axis p]
  exact anti (ltS.mp t) (zle _)

theorem var_zero (h : RC J) (m : Nat) : variance m 0 J = 0 := by
  have c := centered_mass h m 0
  have t := gridFtC h.lift m 0
  have e : spectralMass m 0 (gridFt m 0 (incFun J)) = 0 := by
    refine (total_congr (awakeC t m) RC.zero ?_).trans (total_null _ _)
    intro i g; exact ite_eq_left (origin_only g)
  rw [e] at c
  have p := (volume_pos m (0 : N M)).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp c.symm).resolve_right p)).resolve_left p

theorem variance_split (h : RC J) (m : Nat) (k : N M) (z : SR M) :
    err2 m k J (fun _ => z) =
      variance m k J + (avg m k J-z)*(avg m k J-z) := by
  have eq (y : SR M) : err2 m k J (fun _ => y) =
      avg m k (fun i => J i*J i) + (-2*y)*avg m k J + y*y := by
    have t : (fun i => (J i-y)*(J i-y)) = (fun i => J i*J i + (-2*y)*J i + y*y) := by
      funext i; grind only
    rw [err2,t,avg_add ((h.mul h).add ((RC.const _).mul h)) (RC.const _),
      avg_add (h.mul h) ((RC.const _).mul h),avg_scale _ h,avg_const]
  rw [variance,eq,eq]; grind only
end IU881.Freeze.Block.Fourier
