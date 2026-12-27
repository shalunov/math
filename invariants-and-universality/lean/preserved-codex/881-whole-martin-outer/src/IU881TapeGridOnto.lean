import IU881TapeTranslations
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
open IU821FO (cylD)

theorem residue_zero (h : a < pow k) : resAdd k a 0 = a := by
  rw [resAdd,p0,ite_eq_left h]

theorem residue_succ (h : a < pow k) (t : S b < pow k) :
    resAdd k (resAdd k a b) 1 = resAdd k a (S b) := by
  have w := trans (next b) t
  have z : (1 : N M) < pow k := llt (monoS (zle _)) t
  have g : mode k 1 = wave k := funext fun i => by rw [mode_swap,mode_one]
  apply wave_inj k _ _ (res_add_law (res_add_law h w).1 z).1 (res_add_law h t).1
  rw [← g,res_mode (res_add_law h w).1 z,res_mode h w,res_mode h t,mode_step,
    mode_one,mul_assoc]

theorem add_row (l k : N M) (p : r < m) (x : Real M) (n : N M) (h : n < pow k) :
    ∃ y : Real M, Cyl y l = Cyl x l ∧ rows l m k y = shift k r n (rows l m k x) := by
  apply D.ind (r:=fun n => n < pow k → ∃ y : Real M, Cyl y l = Cyl x l ∧
    rows l m k y = shift k r n (rows l m k x)) _ _ _ n h
  · let i := Num.norm (V.root M)
    apply D.imp (i.lt (Num.const _))
    apply D.exR
    let z := RV.view (V.last (base M))
    exact ((cylD z (Num.const _)).eq (Num.const _)).and
      ((rowsV _ _ (Num.const _) z).eq (shiftV _ _ i.up (Num.const _)))
  · intro g; refine ⟨x,rfl,?_⟩
    have e := rows_mem l m k x
    apply grid_ext e (shift_mem e p g)
    intro j _
    unfold shift
    by_cases t : j=r
    · subst j; rw [axis_put,residue_zero (axis_mem e p)]
    rw [axis_other t]
  intro i ih t
  obtain ⟨y,cy,b⟩ := ih (trans (next _) t)
  refine ⟨lineTranslate (l +ₘ width M r) (width M m) 1 y,(prefix_translate _ _ _ _ _).trans cy,?_⟩
  rw [translate_rows l k p,b]
  have e := rows_mem l m k x
  apply grid_ext (shift_mem (shift_mem e p (trans (next _) t)) p (llt (monoS (zle _)) t)) (shift_mem e p t)
  intro j _
  unfold shift
  by_cases z : j=r
  · subst j; rw [axis_put,axis_put,axis_put]; exact residue_succ (axis_mem e p) t
  rw [axis_other z,axis_other z,axis_other z]

theorem replace_axis (l : N M) (p : r < m) (x : Real M) (t : a < pow k) :
    ∃ y : Real M, Cyl y l = Cyl x l ∧ rows l m k y = put r a (rows l m k x) := by
  let b := axis r (rows l m k x)
  have e : b < pow k := axis_mem (rows_mem _ _ _ _) p
  obtain ⟨y,h,g⟩ := add_row l k p x (resSub k a b) (res_add_law t (res_neg_law e).1).1
  have c := (res_undo t e).2
  have u : resAdd k b (resSub k a b) = a := by rwa [resAdd,comm b,← resAdd]
  refine ⟨y,h,g.trans ?_⟩
  change put r (resAdd k b (resSub k a b)) _ = _
  rw [u]

theorem rows_onto (l : N M) (h : Level l c) (g : grid m k a) :
    ∃ x : Real M, Cyl x l = c ∧ rows l m k x = a := by
  have aux (j : Nat) (t : j ≤ m) :
      ∃ x : Real M, Cyl x l = c ∧ ∀ i, i < j → axis i (rows l m k x) = axis i a := by
    induction j with
    | zero =>
      obtain ⟨x,rfl⟩ := h
      exact ⟨x,rfl,by intro i p; omega⟩
    | succ j ih =>
      obtain ⟨x,w,e⟩ := ih (by omega)
      obtain ⟨y,p,q⟩ := replace_axis l t x (axis_mem g t)
      refine ⟨y,p.trans w,fun i v => ?_⟩
      rw [q]
      by_cases z : i=j
      · subst i; rw [axis_put]
      rw [axis_other z,e i (by omega)]
  obtain ⟨x,u,v⟩ := aux m (Nat.le_refl _)
  exact ⟨x,u,grid_ext (rows_mem _ _ _ _) g v⟩
end IU881.Freeze.Block.Fourier
