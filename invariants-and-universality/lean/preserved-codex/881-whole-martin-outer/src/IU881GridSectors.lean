import IU881GridEnergy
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

variable {J K : N M → FC M} {r s : Nat}

def origin (M : Model.{u}) : Nat → N M
  | 0 => 0
  | m+1 => cp 0 (origin M m)

theorem origin_mem (m : Nat) (k : N M) : grid m k (origin M m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact grid_cp.mpr ⟨pow_pos _,ih⟩

theorem origin_axis (p : r < m) : axis r (origin M m) = 0 := by
  induction m generalizing r with
  | zero => exact (Nat.not_lt_zero _ p).elim
  | succ m ih =>
    cases r with
    | zero => rw [axis,origin,lo_cp]
    | succ r => rw [axis,origin,hi_cp,ih (Nat.lt_of_succ_lt_succ p)]

theorem origin_coord (k : N M) (p : r < m) : coord k r (origin M m) = 0 := by
  rw [coord,origin_axis p,center_zero]

theorem nonzero_coord (g : grid m k a) (p : a ≠ origin M m) :
    ∃ s, s < m ∧ 0 < mag (coord k s a) := by
  by_contra h
  apply p
  apply grid_ext g (origin_mem _ _)
  intro i v
  have l := le_of_not_gt (show ¬ 0 < mag (coord k i a) from fun t => h ⟨i,v,t⟩)
  have z := (mag_val (coord k i a)).2.2.2.mp (le_antisymm l (mag_val _).1)
  rw [origin_axis v]
  exact center_inj (axis_mem g v) (pow_pos _) (z.trans (center_zero k).symm)

def awake (m : Nat) (J : N M → FC M) (x : N M) :=
  if x = origin M m then (0 : SR M) else sq (J x)
def spectralMass (m : Nat) (k : N M) (J : N M → FC M) := totalMass m k (awake m J)
def sectorWeight (k : N M) (r s : Nat) (J : N M → FC M) (x : N M) :=
  if wedge k r s x then sq (J x) else (0 : SR M)
def sectorMass (m : Nat) (k : N M) (r s : Nat) (J : N M → FC M) :=
  totalMass m k (sectorWeight k r s J)
def across (p : GPerm m k) (_J : N M → FC M) (r s n : Nat) (y : N M) :=
  wedge k r s ((p.turn (6*n)).back y)
def imageWeight (p : GPerm m k) (J : N M → FC M) (r s n : Nat) (y : N M) :=
  if across p J r s n y then sq (J y) else (0 : SR M)
def imageMass (p : GPerm m k) (J : N M → FC M) (r s n : Nat) :=
  totalMass m k (imageWeight p J r s n)

theorem awakeC (h : Coded J) (m : Nat) : RC (awake m J) :=
  fun _ _ _ u => SV.ite (u.eq (Num.const _)) (SV.const _) (h u).square
theorem sectorC (h : Coded J) (k : N M) (r s : Nat) : RC (sectorWeight k r s J) :=
  fun _ _ _ u => SV.ite (wedgeD _ _ _ u) (h u).square (SV.const _)
theorem imageC (p : GPerm m k) (h : Coded J) (r s n : Nat) : RC (imageWeight p J r s n) :=
  fun _ _ _ u => SV.ite (wedgeD _ _ _ ((p.turn _).br u)) (h u).square (SV.const _)
theorem awake_nonneg (m : Nat) (J : N M → FC M) (x : N M) : 0 ≤ awake m J x := by
  unfold awake; split
  · exact le_refl _
  exact sq_nonnegative _
theorem sector_nonneg (k : N M) (r s : Nat) (J : N M → FC M) (x : N M) :
    0 ≤ sectorWeight k r s J x := by
  unfold sectorWeight; split
  · exact sq_nonnegative _
  exact le_refl _

theorem sector_charge (p : GPerm m k) (h : Coded J) (r s n : Nat) :
    8 * sectorMass m k r s J ≤
      9 * imageMass p J r s n + 72 * variation (p.turn (6*n)) J := by
  let f := p.turn (6*n)
  have c := imageC p h r s n
  have g := (h.sub (h.comp f.fr)).mass
  unfold sectorMass imageMass variation distance normSum
  rw [← total_perm f c,← total_scale _ (sectorC h k r s),← total_scale _ (c.comp f.fr),
    ← total_scale _ g,← total_add ((RC.const _).mul (c.comp f.fr)) ((RC.const _).mul g)]
  apply total_mono ((RC.const _).mul (sectorC h k r s))
    (((RC.const _).mul (c.comp f.fr)).add ((RC.const _).mul g))
  intro x v
  have e : across p J r s n (f.run x) ↔ wedge k r s x := by
    change wedge k r s (f.back (f.run x)) ↔ _
    rw [f.left _ v]
  unfold imageWeight sectorWeight
  by_cases y : wedge k r s x
  · rw [ite_eq_left y,ite_eq_left (e.mpr y)]; exact sq_charge _ _
  rw [ite_eq_right y,ite_eq_right (fun w => y (e.mp w))]
  have := sq_nonnegative (J x - J (f.run x)); grind only

theorem exclusive (u : r < m) (v : s < m) (e : r ≠ s) (g : grid m k a)
    {i j : Nat} (l : i < j) (q : j ≤ 4) :
    ¬ (across (shearPerm k u v e) J r s i a ∧ across (shearPerm k u v e) J r s j a) := by
  rintro ⟨h,b⟩
  let p := shearPerm k u v e
  have t := disjoint_turns u v e ((p.turn (6*i)).bwd _ g) ((p.turn (6*j)).bwd _ g)
    h b (t:=2*i) (w:=2*j) (by omega) (by omega)
  rw [show 3*(2*i) = 6*i by omega,show 3*(2*j) = 6*j by omega] at t
  exact t (((p.turn (6*i)).right _ g).trans ((p.turn (6*j)).right _ g).symm)

theorem across_awake (u : r < m) (v : s < m) (e : r ≠ s) (n : Nat)
    (h : across (shearPerm k u v e) J r s n a) : a ≠ origin M m := by
  intro g
  let p := shearPerm k u v e
  have b := turn_axis u v e k ((p.turn (6*n)).back a) (6*n)
  have t : (p.turn (6*n)).run ((p.turn (6*n)).back a) = a := (p.turn _).right _ (g.symm ▸ origin_mem _ _)
  rw [show ((shearPerm k u v e).turn (6*n)).run ((p.turn (6*n)).back a) = a from t] at b
  have z : coord k s ((p.turn (6*n)).back a) = 0 := by
    rw [coord,← b,g,origin_axis v,center_zero]
  have d : 0 < mag (coord k s ((p.turn (6*n)).back a)) := h.1
  rw [z] at d
  exact d.ne ((mag_val _).2.2.2.mpr rfl).symm
end IU881.Freeze.Block.Fourier
