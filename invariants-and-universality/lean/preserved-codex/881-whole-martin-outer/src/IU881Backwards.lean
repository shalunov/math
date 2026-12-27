import IU881BranchTransfer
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
variable {R₁ : N M → N M → Real M → M.obj}

theorem guard_step (ad : AD M) (h : M.mem E (ActualBorel M)) (t : M.mem U (ActualBorel M))
    (s : safeOn d z k E) (v : k ≤ n) (g : guarded d z k E U (S n)) : guarded d z k E U n := by
  intro x p
  let a := digit x n
  let f := capital d z a
  let Q := probs d 2 a z
  let R := weight M (atLaw d z) (TapeMeet M E U)
  let c := room d z k x (S n)
  have e : Level (digitDepth n) a := ⟨x,rfl⟩
  have b := s x p (S n) (ll v (le_of_lt (next _)))
  have l := tree_cauchy (m:=2) (a:=a) (J:=R) (K:=fun i => c * (f*f) * (Q i*Q i))
    (L₁:=weight M d.μ U) (step_nonnegative (digitDepth (S n)))
    (fun i _ => mul_nonneg (mul_nonneg (zero_le_one.trans b) (mul_self_nonneg f)) (mul_self_nonneg (Q i)))
    (fun _ _ => weight_nonneg _ _ _) (control_child d ad h t s v g x p)
  unfold R at l
  rw [weight_branch (at_probability d ad z) (borel_meet h t) e,weight_branch d.m.1 t e,branch_scale] at l
  have w := mul_le_mul_of_nonneg_left l (show (0:SR M) ≤ 4 by grind only)
  have q := mul_le_mul_of_nonneg_right (room_discount d ad z x v)
    (mul_nonneg (mul_self_nonneg f) (weight_nonneg d.μ U a))
  change 4 * c * branch 2 a (fun i => Q i * Q i) * _ ≤ _ at q
  change R a * R a * density (digitDepth n) ≤ room d z k x n * (f*f) * weight M d.μ U a
  rw [← digit_density n]
  refine le_trans (le_trans (le_of_eq ?_) w) (le_trans (le_of_eq ?_) (q.trans_eq ?_)) <;>
    (try unfold R) <;> grind only

theorem guard_local (ad : AD M) (h : M.mem E (ActualBorel M)) (t : M.mem U (ActualBorel M))
    (s : safeOn d z k E) (v : k ≤ n) (u : TapeLocal M U (digitDepth n)) : guarded d z k E U n := by
  intro x p
  let a := digit x n
  let r := weight M (atLaw d z) (TapeMeet M E U) a
  let f := capital d z a
  have b := s x p n v
  have c : 0 ≤ r := weight_nonneg _ _ _
  have l : r ≤ f := weight_limit (at_probability d ad z) (borel_meet h t) a
  have y (w) (j : M.mem w (inputCell M a)) : M.mem x.v U ↔ M.mem w U := by
    obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (prefix_borel a)).1 _ j)
    rw [inputCell_spec,view_eq] at j
    exact u _ _ (agreeCyl j.2)
  change r*r*density (digitDepth n) ≤ room d z k x n * (f*f) * weight M d.μ U a
  by_cases o : M.mem x.v U
  · have j : marked M a U = inputCell M a := by
      apply M.ext
      intro w
      rw [marked,tapeMeet_spec]
      exact ⟨And.left,fun e => ⟨e,(y w e).mp o⟩⟩
    have e : weight M d.μ U a = density (digitDepth n) := by
      rw [weight,amount,j]; exact prefix_density d.m ⟨x,rfl⟩
    rw [e]
    have r' := mul_self_le_mul_self c l
    have b' := mul_le_mul_of_nonneg_right b (mul_self_nonneg f)
    exact mul_le_mul_of_nonneg_right (r'.trans (by grind only)) (step_nonnegative _)
  have j : marked M a (TapeMeet M E U) = M.empty := by
    refine eqSub ?_ (subNil _)
    intro w e
    rw [marked,tapeMeet_spec,tapeMeet_spec] at e
    exact (o ((y w e.1).mpr e.2.2)).elim
  have i : r = 0 := by unfold r weight amount; rw [j,(at_probability d ad z).2.1,cv_zero]
  have q := mul_nonneg (mul_nonneg (zero_le_one.trans b) (mul_self_nonneg f)) (weight_nonneg d.μ U a)
  rw [i]; exact le_trans (le_of_eq (by grind only)) q

theorem guard_root (ad : AD M) (h : M.mem E (ActualBorel M)) (t : M.mem U (ActualBorel M))
    (s : safeOn d z k E) (u : TapeLocal M U n) : guarded d z k E U k := by
  have w : ∀ j, guarded d z k E U (k +ₘ j) → guarded d z k E U k := by
    intro j
    apply D.ind (r:=fun i => guarded d z k E U (k +ₘ i) → guarded d z k E U k) _ _ _ j
    · exact (guardedD d z k E U ((Num.const k).add (Num.norm (V.root M)))).imp
        (guardedD d z k E U (Num.const k))
    · rw [p0]; exact id
    intro i ih r
    rw [ps] at r
    exact ih (guard_step d ad h t s (leP k i) r)
  exact w n (guard_local d ad h t s (leP _ _)
    (tapeLocal_mono u (ll (leQ _ _) (start_grows 0 (positiveWidth M 1) _))))
end IU881.Freeze.Block.Fourier
