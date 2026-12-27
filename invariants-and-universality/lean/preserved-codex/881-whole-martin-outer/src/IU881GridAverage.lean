import IU881GridCover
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

def density (k : N M) := embed (rat (dyQ k 0))

theorem density_inverse (k : N M) : period k * density k = 1 := by
  apply D.ind (r:=fun i => period i * density i = 1) _ _ _ k
  · let i := Num.norm (V.root M)
    have g : SV (base M) (fun t => density (asN M t)) := by
      have v := vRationalCutRead (dyV i (Num.const 0))
      simp only [qRead_code] at v
      exact v.ord (V.const _)
    exact ((dyadicValV i).mul g).eq (SV.const _)
  · have g : density (0 : N M) = 1 := by
      change embed _ = embed 1
      apply congrArg embed; apply NN.ext
      have t := grid_top (0 : N M)
      rw [pow_zero] at t
      exact (grid_next 0 0).symm.trans t
    rw [period,pow_zero,ord_one,g]; grind only
  intro i ih
  have g : density (S i) + density (S i) = density i := by
    unfold density; rw [← embed_add]
    exact congrArg embed (NN.ext (mesh_half i))
  rw [period_next]; rw [← g] at ih
  grind only

def normalizer : Nat → N M → SR M
  | 0,_ => 1
  | m+1,k => density k * normalizer m k

theorem norm_inverse (m : Nat) (k : N M) : volume m k * normalizer m k = 1 := by
  induction m with
  | zero => rw [volume,normalizer]; grind only
  | succ m ih =>
    rw [volume,normalizer]
    have h := density_inverse k
    calc
      _ = (period k*density k)*(volume m k*normalizer m k) := by grind only
      _ = _ := by rw [h,ih]; grind only

theorem norm_pos (m : Nat) (k : N M) : 0 < normalizer m k := by
  by_contra h
  have g := mul_nonneg (volume_pos m k).le (show 0 ≤ -normalizer m k from by grind only)
  have t := norm_inverse m k
  grind only

def avg (m : Nat) (k : N M) (J : N M → SR M) := normalizer m k * totalMass m k J
theorem avg_times (m : Nat) (k : N M) (J : N M → SR M) :
    volume m k * avg m k J = totalMass m k J := by
  rw [avg,← mul_assoc,norm_inverse]; grind only
theorem avg_const (m : Nat) (k : N M) (z : SR M) : avg m k (fun _ => z) = z := by
  rw [avg,total_const,mul_comm, mul_assoc,norm_inverse]; grind only
theorem avg_mono (h : RC J) (g : RC K) (p : ∀ i, grid m k i → J i ≤ K i) :
    avg m k J ≤ avg m k K :=
  mul_le_mul_of_nonneg_left (total_mono h g p) (norm_pos _ _).le
theorem avg_add (h : RC J) (g : RC K) (m : Nat) (k : N M) :
    avg m k (fun i => J i + K i) = avg m k J + avg m k K := by
  unfold avg; rw [total_add h g]; grind only
theorem avg_scale (z : SR M) (h : RC J) (m : Nat) (k : N M) :
    avg m k (fun i => z * J i) = z * avg m k J := by
  unfold avg; rw [total_scale z h]; grind only
theorem avg_sub (h : RC J) (g : RC K) (m : Nat) (k : N M) :
    avg m k (fun i => J i - K i) = avg m k J - avg m k K := by
  have t := avg_add (h.sub g) g m k
  rw [show (fun i => J i - K i + K i) = J from funext fun i => by grind only] at t
  grind only
theorem avg_perm (p : GPerm m k) (h : RC J) :
    avg m k (fun i => J (p.run i)) = avg m k J := by
  rw [avg,avg,total_perm p h]

def err2 (m : Nat) (k : N M) (J K : N M → SR M) :=
  avg m k (fun i => (J i - K i)*(J i - K i))

theorem err_nonneg (h : RC J) (g : RC K) (m : Nat) (k : N M) : 0 ≤ err2 m k J K := by
  rw [← avg_const m k (0 : SR M)]
  exact avg_mono RC.zero ((h.sub g).mul (h.sub g)) (fun _ _ => mul_self_nonneg _)

theorem avg_square (h : RC J) (m : Nat) (k : N M) :
    avg m k J * avg m k J ≤ avg m k (fun i => J i * J i) := by
  let a := avg m k J
  let F := fun i => J i * J i + a*a
  have g : RC F := (h.mul h).add (RC.const _)
  have e := avg_mono (m:=m) (k:=k) ((RC.const (2*a)).mul h) g (by
    intro i _
    unfold F; have := mul_self_nonneg (J i - a); grind only)
  unfold F at e
  rw [avg_scale _ h,avg_add (h.mul h) (RC.const _),avg_const] at e
  unfold a at e; grind only

theorem err_jensen (h : RC J) (g : RC K) (m : Nat) (k : N M) :
    (avg m k J - avg m k K)*(avg m k J - avg m k K) ≤ err2 m k J K := by
  rw [← avg_sub h g]
  exact avg_square (h.sub g) _ _

def incFun (J : N M → SR M) (a : N M) := inc (J a)

theorem err_volume (m : Nat) (k : N M) (J K : N M → SR M) :
    distance m k (incFun J) (incFun K) = volume m k * err2 m k J K := by
  rw [err2,avg_times]
  unfold distance normSum incFun
  apply congrArg (totalMass m k); funext i
  simp only [sq,inc,sub_eq_add_neg,re_add,im_add,re_opp,im_opp]; grind only
end IU881.Freeze.Block.Fourier
