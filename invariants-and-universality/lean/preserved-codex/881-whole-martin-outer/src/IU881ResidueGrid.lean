import IU881GridParseval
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

variable {r s t u v : N M}

def resAdd (k a b : N M) :=
  if a +ₘ b < pow k then a +ₘ b else offset (pow k) (a +ₘ b)
def resNeg (k a : N M) := if a = 0 then 0 else offset a (pow k)
def resSub (k a b : N M) := resAdd k a (resNeg k b)

theorem offV (p : Num A i) (q : Num A j) :
    Num A (fun t => offset (i t) (j t)) := by
  unfold offset; apply Num.pick
  exact q.up.eq (p.up.add (Num.norm (V.last _)))
theorem resAddV (k : N M) (p : Num A i) (q : Num A j) :
    Num A (fun t => resAdd k (i t) (j t)) :=
  Num.cond ((p.add q).lt (Num.const _)) (p.add q) (offV (Num.const _) (p.add q))
theorem resNegV (k : N M) (p : Num A i) : Num A (fun t => resNeg k (i t)) :=
  Num.cond (p.eq (Num.const _)) (Num.const _) (offV p (Num.const _))

theorem res_add_law (p : a < pow k) (q : b < pow k) :
    resAdd k a b < pow k ∧
    (a +ₘ b = resAdd k a b ∨ a +ₘ b = pow k +ₘ resAdd k a b) := by
  unfold resAdd
  split
  · exact ⟨by assumption,.inl rfl⟩
  rename_i h
  have l := trans (strictR a q) (add_strict_left (pow k) p)
  obtain ⟨j,t,e⟩ := (split_sum _ _ _ l).resolve_left h
  rw [e,IU823FO.offset_eq]
  exact ⟨t,.inr rfl⟩

theorem res_neg_law (p : a < pow k) :
    resNeg k a < pow k ∧ (a = 0 ∧ resNeg k a = 0 ∨ a +ₘ resNeg k a = pow k) := by
  unfold resNeg
  split
  · exact ⟨pow_pos _,.inl ⟨by assumption,rfl⟩⟩
  rename_i h
  obtain ⟨j,e⟩ := decompose_le (.inr p : a ≤ pow k)
  rw [e,IU823FO.offset_eq]
  have u := (zle a).resolve_left (Ne.symm h)
  exact ⟨by simpa only [zp] using add_strict_left j u,.inr rfl⟩

theorem res_mode (p : a < pow k) (q : b < pow k) (x : N M) :
    mode k x (resAdd k a b) = mode k x a * mode k x b := by
  rw [← mode_add]
  rcases (res_add_law p q).2 with e|e
  · exact congrArg (mode k x) e.symm
  rw [e,mode_add,mode_period]; grind only

theorem res_mode_neg (p : a < pow k) (x : N M) :
    mode k x (resNeg k a) = cnj (mode k x a) := by
  rcases (res_neg_law p).2 with ⟨e,g⟩|e
  · rw [g,e,mode_zero]; exact (inc_conj (1 : SR M)).symm
  apply fc_cancel (z:=mode k x a)
  · intro u; exact one_ne_zero ((mode_unit k x a).symm.trans (sq_zero.mpr u))
  rw [mul_comm,← mode_add,e,mode_period,mul_comm,unit_inverse (mode_unit _ _ _)]

theorem res_undo (p : a < pow k) (q : b < pow k) :
    resSub k (resAdd k a b) b = a ∧ resAdd k (resSub k a b) b = a := by
  have l := (res_add_law p q).1
  have r := (res_neg_law q).1
  have z : mode k 1 = wave k := funext fun i => by rw [mode_swap,mode_one]
  have w := unit_inverse (mode_unit k 1 b)
  unfold resSub
  constructor
  · apply wave_inj k _ _ (res_add_law l r).1 p
    rw [← z,res_mode l r,res_mode p q,res_mode_neg q,mul_assoc,w]; grind only
  apply wave_inj k _ _ (res_add_law (res_add_law p r).1 q).1 p
  rw [← z,res_mode (res_add_law p r).1 q,res_mode p r,res_mode_neg q,mul_assoc,
    mul_comm (cnj _),w]; grind only

theorem center_bounds (h : a < pow k) :
    -period k < 2 * center k a ∧ 2 * center k a ≤ period k := by
  have p := period_pos k
  have l := ord_nonneg a
  have z : ordVal a < period k := ord_strict h
  unfold center; split <;> grind only

theorem center_inj (p : a < pow k) (q : b < pow k) (e : center k a = center k b) :
    a=b := by
  have c := ord_nonneg a
  have d := ord_nonneg b
  have u : ordVal a < period k := ord_strict p
  have v : ordVal b < period k := ord_strict q
  apply ord_inj
  unfold center at e
  split at e <;> split at e <;> grind only

theorem center_add (p : a < pow k) (q : b < pow k)
    (l : -period k < 2 * (center k a + center k b))
    (u : 2 * (center k a + center k b) ≤ period k) :
    center k (resAdd k a b) = center k a + center k b := by
  obtain ⟨r,e⟩ := res_add_law p q
  have g := center_bounds r
  have v (x : N M) : center k x = ordVal x ∨ center k x = ordVal x - period k := by
    unfold center; split <;> grind only
  have w := v a
  have x := v b
  have y := v (resAdd k a b)
  have f : ordVal a + ordVal b = ordVal (resAdd k a b) ∨
      ordVal a + ordVal b = period k + ordVal (resAdd k a b) := by
    rw [← ord_add]; unfold period; rw [← ord_add]
    exact e.imp (congrArg ordVal) (congrArg ordVal)
  grind only

theorem center_neg (p : a < pow k) (h : smallFreq k a) :
    center k (resNeg k a) = -center k a := by
  rcases (res_neg_law p).2 with ⟨u,v⟩|v
  · rw [v,u,center_zero]; grind only
  have g : ordVal a + ordVal (resNeg k a) = period k := by rw [← ord_add,v]; rfl
  have t := center_bounds (res_neg_law p).1
  unfold smallFreq at h
  unfold center at h t ⊢
  split <;> split <;> grind only
end IU881.Freeze.Block.Fourier
