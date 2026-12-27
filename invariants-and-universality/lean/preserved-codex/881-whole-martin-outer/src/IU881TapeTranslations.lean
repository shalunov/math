import IU881TapeShears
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
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}

def unitCarry (a w i : N M) (x : Real M) : N M := if carries a w 1 i x then 1 else 0

theorem unitCarryV (a w : N M) (x : Real M) (v : Num A i) :
    Num A (fun t => unitCarry a w (i t) x) :=
  Num.cond (carries_code _ _ _ v (RV.const _)) (Num.const _) (Num.const _)

theorem unitCarry_step (a : N M) (p : 0 < w) (x : Real M) (i : N M) :
    bit x (lineSlot a w i) +ₘ unitCarry a w i x =
      bit (lineTranslate a w 1 x) (lineSlot a w i) +ₘ ev (unitCarry a w (S i) x) := by
  rw [translate_bit,carry_slot a 1 i p,unitCarry,unitCarry,carries_step]
  by_cases g : carries a w 1 i x <;> rcases two_bits x (lineSlot a w i) with y|y <;>
    simp [g,y,toggleBit,ev,nz,Ne.symm nz]

theorem translate_lift (a : N M) (p : 0 < w) (x : Real M) (k : N M) :
    ordVal (row a w x k) + ordVal (1 : N M) = ordVal (row a w (lineTranslate a w 1 x) k) +
      period k * ordVal (unitCarry a w k x) := by
  let y := lineTranslate a w 1 x
  apply D.ind (r:=fun k => ordVal (row a w x k) + ordVal (1 : N M) =
    ordVal (row a w y k) + period k * ordVal (unitCarry a w k x)) _ _ _ k
  · let i := Num.norm (V.root M)
    exact ((ordV (rowV _ _ (RV.const _) i)).add (SV.const _)).eq
      ((ordV (rowV _ _ (RV.const _) i)).add ((dyadicValV i).mul (ordV (unitCarryV _ _ _ i))))
  · rw [row_zero,row_zero,period,pow_zero,ord_one,ord_zero]; unfold unitCarry
    have h : carries a w 1 0 x := fun i u => (lt0 i u).elim
    rw [ite_eq_left h,ord_one]; grind only
  intro i ih
  have t := congrArg ordVal (unitCarry_step a p x i)
  simp only [ev,ord_add] at t
  have e := congrArg (fun r => period i * r) t
  simp only [row_next,ord_add,ord_mul,period_next]
  unfold y period at *
  grind only

theorem translate_rows (l k : N M) (p : r < m) (x : Real M) :
    rows l m k (lineTranslate (l +ₘ width M r) (width M m) 1 x) =
      shift k r 1 (rows l m k x) := by
  have t : 0 < width M m := llt (zle _) (width_lt p)
  have d (a : N M) : row a (width M m) (lineTranslate a (width M m) 1 x) k =
      resAdd k (row a (width M m) x k) 1 := by
    have y : unitCarry a (width M m) k x = 0 ∨ unitCarry a (width M m) k x = 1 := by
      unfold unitCarry; split <;> simp
    exact (carry_residue (row_bound _ _ _ _) y (translate_lift a t x k)).symm
  have b : grid m k (shift k r 1 (rows l m k x)) := by
    apply put_mem (rows_mem _ _ _ _) p
    rw [rows_axis _ p,← d]
    exact row_bound _ _ _ _
  apply grid_ext (rows_mem _ _ _ _) b
  intro j v
  rw [rows_axis _ v]
  unfold shift
  by_cases z : j=r
  · subst j; rw [axis_put,rows_axis _ p]; exact d _
  rw [axis_other z,rows_axis _ v]
  apply (row_eq _ _ _ _ _).mpr
  intro i _
  rw [translate_bit,ite_eq_right]
  rintro ⟨k,h,_⟩
  exact slot_neq (offset_slot _ (width_lt v)) (offset_slot _ (width_lt p))
    t (fun y => width_ne z (cancel y)) i k h

theorem untranslate_rows (l : N M) (g : (1 : N M) < pow k) (p : r < m) (x : Real M) :
    rows l m k (lineTranslate (l +ₘ width M r) (width M m) 0 x) =
      (translatePerm p g).back (rows l m k x) := by
  let y := lineTranslate (l +ₘ width M r) (width M m) 0 x
  have h := translate_rows l k p y
  have z : 0 < width M m := llt (zle _) (width_lt p)
  have u := translate_inverse (l +ₘ width M r) z (b:=0) (.inl rfl) x
  rw [toggleBit,ite_eq_left rfl] at u
  unfold y at h
  rw [u] at h
  rw [h]; exact ((translatePerm p g).left _ (rows_mem _ _ _ y)).symm

theorem prefix_unchanged {y : Real M} (e : ∀ i, i < l → bit y i = bit x i) :
    Cyl y l = Cyl x l := cyl_eq e

theorem prefix_shear (l : N M) (p : r < m) (s : Nat) (t : N M) (x : Real M) :
    Cyl (Block.shear (l +ₘ width M r) (l +ₘ width M s) (width M m) t x) l = Cyl x l := by
  apply prefix_unchanged; intro i h
  apply shear_fixed _ _ _ _ (llt (zle _) (width_lt p))
  intro j
  exact ne_of_lt (tll h (ll (leP _ _) (leP _ _)))

theorem prefix_translate (l : N M) (m r : Nat) (t : N M) (x : Real M) :
    Cyl (lineTranslate (l +ₘ width M r) (width M m) t x) l = Cyl x l := by
  apply prefix_unchanged; intro i h
  rw [translate_bit,ite_eq_right]
  rintro ⟨j,e,_⟩
  exact ne_of_lt (tll h (ll (leP _ _) (leP _ _))) e

theorem prefix_rows (e : n < l) (m : Nat) (k : N M) (x : Real M) :
    rows l m k (orbitFlip n x) = rows l m k x := by
  apply grid_ext (rows_mem _ _ _ _) (rows_mem _ _ _ _)
  intro r p
  rw [rows_axis l p,rows_axis l p]
  apply (row_eq _ _ _ _ _).mpr
  intro i _
  rw [orbitFlip_bit,ite_eq_right]
  exact Ne.symm (ne_of_lt (tll e (ll (leP _ _) (leP _ _))))
end IU881.Freeze.Block.Fourier
