import IU881PathCoordinates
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
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}

theorem fold_bounded (h : boundedSeq J) (n : N M) : fold n J ≤ ordVal n := by
  apply D.ind (r:=fun i => fold i J ≤ ordVal i) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (h.1.folded i).le (ordV i)
  · rw [fold_zero h.1,ord_zero]
  intro i ih
  rw [fold_succ h.1,ord_succ]
  have := (h.2 i).2; grind only

theorem step_fits (u : n ≤ k) : density k * ordVal n ≤ 1 := by
  have z := (ord_mono (ll u (.inr (pow_above k))))
  have p := mul_le_mul_of_nonneg_left z (step_nonnegative k)
  exact p.trans ((mul_comm _ _).le.trans (density_inverse k).le)

theorem capped_read (h : Process M Z₁) (u : n ≤ k) (x : Real M) :
    cappedTotal Z₁ k n x = (density k * fold n (sequenceAt Z₁ x)).pos.v := by
  have f := h.seq x
  have r := fold_nonnegative (n:=n) f.1 (fun j _ => (f.2 j).1)
  have g := (mul_le_mul_of_nonneg_left (fold_bounded f n) (step_nonnegative k)).trans (step_fits u)
  have b := (from_unit (mul_nonneg (step_nonnegative k) r) g).2
  have t := from_prod (step_nonnegative k) r
  rw [step_raw] at t
  rw [cappedTotal,h.path_eq,t]
  exact eqSub (cap_le _) (le_cap b (subId _))

theorem integ_value (d : NativeFair M μ) (p : UnitRail M P) (e : M.mem E (ActualBorel M)) :
    (integ M μ P E).pos.v = railIntegral P μ E := cv_raw ((integral_add p d).unit e)

theorem scaled_read (d : NativeFair M μ) (p : UnitRail M P) (e : M.mem E (ActualBorel M)) (k : N M) :
    integ M μ (fun z => CutMul M (mesh k) (P z)) E = density k * integ M μ P E := by
  have t : UnitRail M (fun _ => mesh k) := ⟨fixedRails (mesh_mem _),fun _ => mesh_unit _⟩
  have z := rail_scale_bounds p (t.mul p) (prob_finite_cut d.1) e (mesh_mem k) (mesh_mem k)
    (mesh_unit k) (fun _ _ => ⟨subId _,subId _⟩)
  have l := eqSub z.2 z.1
  unfold integ
  rw [l,cv_mul ⟨mesh_mem k,mesh_unit k⟩ ((integral_add p d).unit e)]
  have b : cutVal M (mesh k) = density k := constant_value (step_nonnegative k) (zeroTape M)
  rw [b]

theorem capped_integral (d : NativeFair M μ) (h : Process M Z₁) (e : M.mem E (ActualBorel M))
    (u : n ≤ k) : integ M μ (cappedTotal Z₁ k n) E = density k * fold n (means M μ E Z₁) := by
  have c := h.meansC μ E
  have q := capped_unit h.code h.unit k
  apply D.ind (r:=fun i => i ≤ k → integ M μ (cappedTotal Z₁ k i) E =
    density k * fold i (means M μ E Z₁)) _ _ _ n u
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((cutValV (railIntegralV (H:=fun t => cappedTotal Z₁ k (asN M t))
      μ (V.const E) (capped_code h.code k i.up.up.up (RV.view (V.last _))))).eq
      ((SV.const _).mul (c.folded i)))
  · intro _
    have y : ∀ x : Real M, M.mem x.v E → cappedTotal Z₁ k 0 x = M.empty := by
      intro x _
      rw [capped_read h (zle k),fold_zero (h.seq x).1,show density k * 0 = 0 by grind only]
      rfl
    rw [fixed_integral (q 0) d e ⟨numerical_zero M,subNil _⟩ y,cv_zero,fold_zero c]
    grind only
  intro i ih t
  have l : i ≤ k := .inr (Sle.mp t)
  have r : UnitRail M (fun _ => mesh k) := ⟨fixedRails (mesh_mem _),fun _ => mesh_unit _⟩
  have f := r.mul (h.unit i)
  have v := rail_add_local (q i) f (q (S i)) (prob_finite_cut d.1) e (by
    intro x _
    have z := h.seq x
    have g := step_nonnegative k
    have y := fold_nonnegative (n:=i) z.1 (fun j _ => (z.2 j).1)
    have b := mul_nonneg g (z.2 i).1
    have a := from_prod g (cutVal_nonnegative (Z₁ i x))
    rw [step_raw,cv_raw (ev_unit (h.unit i) x)] at a
    rw [capped_read h t,capped_read h l,fold_succ z.1,a,mul_add]; exact (from_sum (mul_nonneg g y) b).symm)
  have j : integ M μ (cappedTotal Z₁ k (S i)) E =
      integ M μ (cappedTotal Z₁ k i) E + density k * means M μ E Z₁ i := by
    rw [means,← scaled_read d (h.unit i) e k]
    unfold integ; rw [v,cv_add ((integral_add (q i) d).unit e) ((integral_add f d).unit e)]
  rw [j,ih l,fold_succ c,mul_add]

theorem fold_between (d : NativeFair M μ) (h : Process M Z₁) (e : M.mem E (ActualBorel M))
    (w : 0 ≤ δ) (v : 0 ≤ ε)
    (r : ∀ x : Real M, M.mem x.v E → δ ≤ fold n (sequenceAt Z₁ x) ∧ fold n (sequenceAt Z₁ x) ≤ ε) :
    δ * amount M μ E ≤ fold n (means M μ E Z₁) ∧ fold n (means M μ E Z₁) ≤ ε * amount M μ E := by
  have a := density_pos n
  have b := mul_nonneg a.le w
  have c := mul_nonneg a.le v
  have u := capped_unit h.code h.unit n n
  have g := rail_between u (prob_finite_cut d.1) e (density n * δ).pos.ok (density n * ε).pos.ok (by
    intro x t
    have f := mul_nonneg a.le (w.trans (r x t).1)
    rw [capped_read h (refl n),from_order b f,from_order f c]
    exact ⟨mul_le_mul_of_nonneg_left (r x t).1 a.le,mul_le_mul_of_nonneg_left (r x t).2 a.le⟩)
  have m := (amount_unit d e).1
  have j : (amount M μ E).pos.v = IU823FO.read M μ E := cv_raw ((raw_add d).unit e)
  have o : 0 ≤ integ M μ (cappedTotal Z₁ n n) E := cutVal_nonnegative _
  rw [← integ_value d u e,← j,from_prod b m,from_prod c m,from_order (mul_nonneg b m) o,
    from_order o (mul_nonneg c m),capped_integral d h e (refl n),mul_assoc,mul_assoc] at g
  exact ⟨(mul_le_mul_iff_right₀ a).mp g.1,(mul_le_mul_iff_right₀ a).mp g.2⟩
end IU881.Freeze.Block.Fourier
