import IU881GridVariance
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

variable {J K : N M → SR M} {r s : Nat} {cost : SR M}

def shifted (p : GPerm m k) (J : N M → SR M) (x : N M) := J (p.back x)

theorem shiftedC (p : GPerm m k) (h : RC J) : RC (shifted p J) := h.comp p.br

theorem shear_distance (u : r < m) (v : s < m) (e : r ≠ s)
    (h : RC J) (g : RC K) (k : N M) :
    distance m k (gridFt m k (incFun J))
        (fun i => gridFt m k (incFun K) ((shearPerm k u v e).run i)) =
      (volume m k * err2 m k J (shifted (shearPerm k v u (Ne.symm e)) K)) * volume m k := by
  let p := shearPerm k v u (Ne.symm e)
  have z : Coded (incFun J) := h.lift
  have w : Coded (incFun K) := g.lift
  rw [← err_volume]
  change _ = distance m k (incFun J) (p.act (incFun K)) * volume m k
  rw [← distance_parseval z (p.coded w)]
  apply total_congr
    ((gridFtC z m k).sub ((gridFtC w m k).comp (shearPerm k u v e).fr)).mass
    ((gridFtC z m k).sub (gridFtC (p.coded w) m k)).mass
  intro i l
  rw [spectrum_shear w v u (Ne.symm e) l]; rfl

def flight (m : Nat) (k : N M) (cost : SR M) := volume m k * cost * volume m k

def axisConstant (M : Model.{u}) := 1280 + 4 * shearCost M
def gapConstant (M : Model.{u}) := 4 * axisConstant M

theorem axis_bill (p : 2 ≤ m) (q : s < m) (h : RC J) (g : RC K)
    (l : (1 : N M) < pow k)
    (t : err2 m k J (shifted (translatePerm q l) J) ≤ cost)
    (x : err2 m k J (shifted (shearPerm k q (mate_lt p s) (Ne.symm (mate_ne s))) K) ≤ cost)
    (y : err2 m k K (shifted (shearPerm k q (mate_lt p s) (Ne.symm (mate_ne s))) J) ≤ cost) :
    spectralBill m k p (gridFt m k (incFun J)) s q ≤ axisConstant M * flight m k cost := by
  let c := shearPerm k (mate_lt p s) q (mate_ne s)
  have w := even_variation c (gridFtC (J:=incFun J) h.lift m k) (gridFtC (J:=incFun K) g.lift m k)
  unfold c at w
  rw [shear_distance _ _ _ h g,shear_distance _ _ _ g h] at w
  have pos := (volume_pos m k).le
  have u (r : SR M) (e : r ≤ cost) : volume m k * r * volume m k ≤ flight m k cost :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e pos) pos
  have z : variation (c.turn 2) (gridFt m k (incFun J)) ≤ 4*flight m k cost := by
    unfold c
    have := u _ x; have := u _ y; grind only
  have d := mul_le_mul_of_nonneg_left z (shearCost_nonneg M)
  have a : totalMass m k (translationCharge k s (gridFt m k (incFun J))) ≤ flight m k cost := by
    have b := translation_energy (J:=incFun J) h.lift q l
    change _ = distance m k (incFun J) (incFun (shifted (translatePerm q l) J)) * volume m k at b
    rw [err_volume] at b
    exact b.le.trans (u _ t)
  unfold spectralBill axisConstant
  unfold c at d
  grind only

def directional (m : Nat) (k : N M) (p : 2 ≤ m) (J : N M → SR M) (cost : SR M) :=
  ∀ s, ∀ q : s < m, ∀ l : (1 : N M) < pow k,
    err2 m k J (shifted (translatePerm q l) J) ≤ cost ∧
    ∃ K, RC K ∧ err2 m k J (shifted (shearPerm k q (mate_lt p s) (Ne.symm (mate_ne s))) K) ≤ cost ∧
      err2 m k K (shifted (shearPerm k q (mate_lt p s) (Ne.symm (mate_ne s))) J) ≤ cost

theorem gap_positive (M : Model.{u}) : 0 < gapConstant M := by
  unfold gapConstant axisConstant
  have := shearCost_nonneg M; grind only

theorem finite_gap {i' j' : Nat} (p : 2 ≤ m) (u : i' < m) (v : j' < m)
    (c : ∀ s, s < m → s = 0 ∨ s = 1 ∨ s = i' ∨ s = j') (h : RC J)
    (w : 0 ≤ cost) (g : directional m k p J cost) :
    variance m k J ≤ gapConstant M * cost := by
  rcases casesN k with rfl|⟨n,rfl⟩
  · rw [var_zero h]
    exact mul_nonneg (gap_positive M).le w
  have l : (1 : N M) < pow (S n) := by
    rw [pow_next]
    have t := add_strict_left (pow n) (pow_pos n)
    rw [zp] at t
    exact llt (Sle.mpr (pow_pos _)) t
  have y (s : Nat) (q : s < m) :
      spectralBill m (S n) p (gridFt m (S n) (incFun J)) s q ≤
      axisConstant M * flight m (S n) cost := by
    obtain ⟨t,K,d,x,z⟩ := g s q l
    exact axis_bill p q h d l t x z
  have b := spectral_estimate p (gridFtC (J:=incFun J) h.lift m (S n)) (S n) u v c
  rw [centered_mass h] at b
  have e := add_le_add (add_le_add (add_le_add (y 0 (by omega)) (y 1 (by omega))) (y _ u)) (y _ v)
  have z := b.trans e
  have f := volume_pos m (S n)
  apply le_of_mul_le_mul_left _ f
  apply le_of_mul_le_mul_left _ f
  unfold flight at z
  unfold gapConstant
  grind only
end IU881.Freeze.Block.Fourier
