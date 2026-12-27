import IU881SignedCodes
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

structure FC (M : Model.{u}) where
  re : SR M
  im : SR M

theorem FC.ext {a b : FC M} (h : a.re=b.re) (g : a.im=b.im) : a=b := by
  cases a; cases b; congr

instance fcZero : Zero (FC M) := ⟨⟨0,0⟩⟩
instance fcOne : One (FC M) := ⟨⟨1,0⟩⟩
instance fcNeg : Neg (FC M) := ⟨fun z => ⟨-z.re,-z.im⟩⟩
instance fcAdd : Add (FC M) := ⟨fun z w => ⟨z.re+w.re,z.im+w.im⟩⟩
instance fcMul : Mul (FC M) := ⟨fun z w =>
  ⟨z.re*w.re-z.im*w.im,z.im*w.re+z.re*w.im⟩⟩

theorem re_mul (z w : FC M) : (z*w).re = z.re*w.re-z.im*w.im := rfl
theorem im_mul (z w : FC M) : (z*w).im = z.im*w.re+z.re*w.im := rfl
theorem re_add (z w : FC M) : (z+w).re = z.re+w.re := rfl
theorem im_add (z w : FC M) : (z+w).im = z.im+w.im := rfl
theorem re_opp (z : FC M) : (-z).re = -z.re := rfl
theorem im_opp (z : FC M) : (-z).im = -z.im := rfl
theorem re_one (M : Model.{u}) : (1 : FC M).re = 1 := rfl
theorem im_one (M : Model.{u}) : (1 : FC M).im = 0 := rfl
theorem re_zero (M : Model.{u}) : (0 : FC M).re = 0 := rfl
theorem im_zero (M : Model.{u}) : (0 : FC M).im = 0 := rfl

instance fcRing : CommRing (FC M) where
  add_assoc _ _ _ := by apply FC.ext <;> simp only [re_add,im_add] <;> grind only
  add_comm _ _ := by apply FC.ext <;> simp only [re_add,im_add] <;> grind only
  add_zero _ := by apply FC.ext <;> simp only [re_add,im_add,re_zero,im_zero] <;> grind only
  zero_add _ := by apply FC.ext <;> simp only [re_add,im_add,re_zero,im_zero] <;> grind only
  neg_add_cancel _ := by apply FC.ext <;>
    simp only [re_add,im_add,re_opp,im_opp,re_zero,im_zero] <;> grind only
  mul_assoc _ _ _ := by apply FC.ext <;> simp only [re_mul,im_mul] <;> grind only
  mul_comm _ _ := by apply FC.ext <;> simp only [re_mul,im_mul] <;> grind only
  mul_zero _ := by apply FC.ext <;> simp only [re_mul,im_mul,re_zero,im_zero] <;> grind only
  zero_mul _ := by apply FC.ext <;> simp only [re_mul,im_mul,re_zero,im_zero] <;> grind only
  mul_one _ := by apply FC.ext <;> simp only [re_mul,im_mul,re_one,im_one] <;> grind only
  one_mul _ := by apply FC.ext <;> simp only [re_mul,im_mul,re_one,im_one] <;> grind only
  left_distrib _ _ _ := by apply FC.ext <;> simp only [re_mul,im_mul,re_add,im_add] <;> grind only
  right_distrib _ _ _ := by apply FC.ext <;> simp only [re_mul,im_mul,re_add,im_add] <;> grind only
  nsmul := nsmulRec
  zsmul := zsmulRec

def cnj (z : FC M) : FC M := ⟨z.re,-z.im⟩
def sq (z : FC M) := z.re*z.re+z.im*z.im
def inc (x : SR M) : FC M := ⟨x,0⟩

theorem sq_mul (z w : FC M) : sq (z*w) = sq z * sq w := by
  simp only [sq,re_mul,im_mul]; grind only
theorem sq_one (M : Model.{u}) : sq (1 : FC M) = 1 := by
  rw [sq,re_one,im_one]; grind only
theorem sq_neg (z : FC M) : sq (-z) = sq z := by
  rw [sq,re_opp,im_opp,sq]; grind only
theorem sq_nonnegative (z : FC M) : 0 ≤ sq z :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
theorem sq_zero {z : FC M} : sq z = 0 ↔ z = 0 := by
  constructor
  · intro e
    have a := mul_self_nonneg z.re
    have b := mul_self_nonneg z.im
    unfold sq at e
    have c : z.re*z.re = 0 := by grind only
    have d : z.im*z.im = 0 := by grind only
    exact FC.ext ((mul_eq_zero.mp c).elim id id) ((mul_eq_zero.mp d).elim id id)
  rintro rfl; rw [sq,re_zero,im_zero]; grind only

theorem cnj_mul (z w : FC M) : cnj (z*w) = cnj z * cnj w := by
  apply FC.ext <;> simp only [cnj,re_mul,im_mul] <;> grind only
theorem cnj_add (z w : FC M) : cnj (z+w) = cnj z + cnj w := by
  apply FC.ext <;> simp only [cnj,re_add,im_add]; grind only
theorem cnj_sq (z : FC M) : z * cnj z = inc (sq z) := by
  apply FC.ext <;> simp only [inc,sq,cnj,re_mul,im_mul] <;> grind only
theorem sq_cnj (z : FC M) : sq (cnj z) = sq z := by
  simp only [sq,cnj]; grind only

theorem fc_cancel {z x y : FC M} (h : z ≠ 0) (e : x*z=y*z) : x=y := by
  have a : (x-y)*z = 0 := by grind only
  have b : sq ((x-y)*z) = 0 := sq_zero.mpr a
  rw [sq_mul] at b
  exact sub_eq_zero.mp (sq_zero.mp ((mul_eq_zero.mp b).resolve_right fun u => h (sq_zero.mp u)))

theorem unit_bounds {z : FC M} (e : sq z = 1) : -1 ≤ z.re ∧ z.re ≤ 1 := by
  have a := mul_self_nonneg (z.re-1)
  have b := mul_self_nonneg (z.re+1)
  have c := mul_self_nonneg z.im
  unfold sq at e
  grind only

def bisect (z : FC M) : FC M :=
  ⟨rad ((1+z.re)*half M),rad ((1-z.re)*half M)⟩

theorem bisect_sign (z : FC M) : 0 ≤ (bisect z).re ∧ 0 ≤ (bisect z).im :=
  ⟨rad_nonneg _,rad_nonneg _⟩

theorem bisect_laws {z : FC M} (e : sq z = 1) (h : 0 ≤ z.im) :
    sq (bisect z) = 1 ∧ bisect z * bisect z = z := by
  have g := unit_bounds e
  have f := two_halves M
  have r : (bisect z).re*(bisect z).re = (1+z.re)*half M :=
    rad_square (mul_nonneg (by grind only) (embed_nonneg _))
  have i : (bisect z).im*(bisect z).im = (1-z.re)*half M :=
    rad_square (mul_nonneg (by grind only) (embed_nonneg _))
  have t : sq (bisect z) = 1 := by rw [sq,r,i]; grind only
  refine ⟨t,FC.ext ?_ ?_⟩
  · rw [re_mul,r,i]; grind only
  have a : (bisect z * bisect z).re = z.re := by rw [re_mul,r,i]; grind only
  have b : sq (bisect z * bisect z) = 1 := by rw [sq_mul,t]; grind only
  have l := bisect_sign z
  have c : 0 ≤ (bisect z * bisect z).im :=
    add_nonneg (mul_nonneg l.2 l.1) (mul_nonneg l.1 l.2)
  have u : ((bisect z * bisect z).im-z.im)*((bisect z * bisect z).im+z.im) = 0 := by
    rw [sq,a] at b
    rw [sq] at e
    grind only
  rcases mul_eq_zero.mp u with w|w <;> grind only
end IU881.Freeze.Block.Fourier
