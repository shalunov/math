import IU863Spectral
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


open Lean.Grind.OrderedRing
variable {P : Real M → Prop} {B D : N M}
def centered (m : N M) (P : Real M → Prop) (a : Real M) :=
  volume m * weight P a + (-mass m (weight P))
theorem centerR (m : N M) (p : Region M P) : ZR (centered m P) :=
  ((zrC _).mul (weightR p)).add (zrC _)
theorem centerL (p : Local m P) : Flat m (centered m P) := by
  intro a b l; unfold centered; rw [weightFlat p a b l]
theorem center0 (m : N M) (p : Region M P) : mass m (centered m P) = 0 := by
  unfold centered
  rw [massAdd m ((zrC _).mul (weightR p)) (zrC _),massMul _ (weightR p),massC]
  grind

theorem variance (m : N M) (p : Region M P) :
    energy m (centered m P) = volume m * volume m * mass m (weight P)
      - volume m * (mass m (weight P) * mass m (weight P)) := by
  let a := mass m (weight P)
  let b := volume m * volume m - 2 * volume m * a
  unfold energy
  rw [massEq m (G:=fun x => b * weight P x + a*a) (by
    intro x
    have h : weight P x * weight P x = weight P x := by unfold weight oneAt; split <;> grind
    unfold centered b a; grind),
    massAdd m ((zrC b).mul (weightR p)) (zrC _),massMul _ (weightR p),massC]
  unfold b a; grind

theorem variance_score (r : Rule (half M) n (ev m) l B D) (p : Region M P)
    (q : Local m P) (s : 16 * mass m (weight P) ≤ volume m) :
    energy l (score (centered m P)) ≤ 16 * volume l * (volume m * volume m) := by
  have h := centered_bound r (centerR m p) (centerL q) (center0 m p)
  rw [variance m p] at h
  have v : 0 ≤ volume m := by have := vol_pos m; grind
  have u : 0 ≤ volume l := by have := vol_pos l; grind
  have a := mul_le_mul_of_nonneg_left s (mul_nonneg u (square (volume m)))
  have b := mul_nonneg (mul_nonneg u v) (square (mass m (weight P)))
  apply cancel_le (vol_pos m)
  grind

def hit (P : Real M → Prop) (a : Real M) :=
  ¬ Many (half M) (fun j => ¬P (roll j a))
theorem hitR (p : Region M P) : Region M (hit P) := by
  intro Γ A x h
  unfold hit Many OneOne
  apply IU823FO.D.neg; apply IU823FO.D.ex; apply IU823FO.D.and
  · fd
  apply IU823FO.D.allN
  apply IU823FO.D.imp
  · fd
  apply IU823FO.D.and
  · fd
  apply IU823FO.D.neg
  exact p (rollD (Num.val (V.last A).up (Num.norm (V.last A.up))) h.up.up)

theorem score_hit (p : Region M P) {a : Real M} (z : hit P a) :
    32 ≤ score (weight P) a := by
  let h := half M
  let Q := fun i => i < ev h ∧ ¬ P (roll i a)
  have u : LocalPred M Q :=
    fun t => (t.lt (Num.const _)).and (p (rollD t (RV.const _))).neg
  have v := counted u ⟨ev h,fun _ w => w.1⟩
  have b : count Q ≤ h := by
    apply (split_lt h (count Q)).resolve_left; intro g
    obtain ⟨f,e⟩ := v
    apply z
    have r := Sle.mpr g
    exact ⟨f,fun i j l t => e.1 i j (tll l r) (tll t r),
      fun i l => e.has (tll l r)⟩
  have t : Lists (fun i => i < ev h) (ev h) id :=
    ⟨fun _ _ _ _ e => e,fun i =>
      ⟨fun v => ⟨_,v,rfl⟩,fun ⟨j,l,e⟩ => (show j = i from e) ▸ l⟩⟩
  have g := restricted (Computes.ident (o:=id)).1 t u v (fun _ w => w.1)
  have e : ZI (fun i => oneAt (Q i) 1) := fun _ _ _ r => oneD (u r) (.const _)
  have d := (neighborD (weightR p)).atReal a
  have c := sumEq (n:=ev h) (e.add d) (ziC 1) (by
    intro i l; unfold Q neighbors weight
    by_cases w : P (roll i a)
    · rw [one_no (fun y => y.2 w),one_yes w]; grind
    rw [one_yes ⟨l,w⟩,one_no w]; grind)
  rw [sumAdd _ e d,g,sumC] at c
  have y := nle.mpr b
  unfold h at c y
  rw [nfull] at c; rw [nhalf] at y
  unfold score total; grind
end IU863.Labels.Walsh
end
