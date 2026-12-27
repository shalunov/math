import IU863Majority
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
variable {B D : N M} {u : Real M}
theorem start (r : Rule (half M) n (ev m) l B D) (a b : Real M) :
    Accept D (ev m) 0 a b := by
  have h := r.2.2.1 _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  have e (a : Real M) : Cyl (unword (Cyl a (ev m))) (ev m) = Cyl a (ev m) :=
    cyl_eq (back (agreeCyl (unword_cyl _)))
  rwa [Accept,e,e] at h

theorem zero_cost (r : Rule (half M) n (ev m) l B D) (t : N M) (u : Real M) :
    costMiss D m 0 t u = 0 := by
  unfold costMiss
  rw [massEq m (F:=weight (lose D m 0 t u)) (G:=fun _ => 0) (fun _ => one_no (not_not.mpr (start r _ _)) _),massC]
  grind

theorem next_cost (r : Rule (half M) n (ev m) l B D)
    (small : 64 * costOut B m u ≤ volume m) {i : N M} (p : i < n)
    (t : N M) (s : 16 * costMiss D m i (S t) u ≤ volume m) :
    16 * costMiss D m (S i) t u ≤ volume m := by
  have v := ll (leP m m) r.1
  have x : Region M (excluded B m u) := excludedR _ _ _
  have y : Region M (fun a => excluded B m u (twist t u a)) :=
    fun e => x (twistD (Num.const _) (RV.const _) e)
  have yl : Local m (fun a => excluded B m u (twist t u a)) :=
    fun a b e => excludedL B m u _ _ (twist_agree t u a b e)
  have z : Region M (lose D m i (S t) u) := loseR _ _ _ _ _
  have w : Region M (lose D m (S i) t u) := loseR _ _ _ _ _
  have step := massLe l (weightR w)
    (((weightR x).add (weightR y)).add (weightR (hitR z))) (step_weight r p t u)
  rw [massAdd l ((weightR x).add (weightR y)) (weightR (hitR z)),
    massAdd l (weightR x) (weightR y)] at step
  have h := majority_loss r z (loseL _ _ _ _ _) s
  have v₁ : 0 ≤ volume m := by have := vol_pos m; grind
  have v₂ : 0 ≤ volume l := by have := vol_pos l; grind
  have c := mul_le_mul_of_nonneg_right step v₁
  have dist (a b c : Z M) : (a+b)*c = a*c + b*c := by grind
  rw [dist,dist,scaleMass w (loseL _ _ _ _ _) v,
    scaleMass x (excludedL _ _ _) v,scaleMass y yl v,
    massSize y yl,twist_size,← massSize x (excludedL _ _ _)] at c
  have d := mul_le_mul_of_nonneg_right h v₁
  have e := mul_le_mul_of_nonneg_right small v₂
  apply cancel_le (vol_pos l)
  unfold costOut at e
  unfold costMiss
  have := mul_nonneg v₁ v₂
  grind

theorem levels (r : Rule (half M) n (ev m) l B D) (small : 64 * costOut B m u ≤ volume m) :
    ∀ i, i ≤ n → ∀ t, 16 * costMiss D m i t u ≤ volume m := by
  apply IU823FO.D.ind (r:=fun i => i ≤ n → ∀ t, 16 * costMiss D m i t u ≤ volume m)
  · let v := Num.norm (V.root M)
    apply IU823FO.D.imp (v.le (Num.const n))
    apply IU823FO.D.allN
    exact ((ZV.const _).mul (costMissD D m v.up (Num.norm (V.last _)) (RV.const _))).le
      (ZV.const _)
  · intro _ t; rw [zero_cost r]; have := vol_pos m; grind
  intro i h a t
  exact next_cost r small (Sle.mp a) t (h (.inr (Sle.mp a)) _)

theorem no_excess (M : Model.{u}) : ¬Vote.Excess M (half M) (acc M) := by
  rintro ⟨n,m,l,B,D,r,g,b⟩
  exact nlt (combined B D m n (fun _ v => levels r v n (.inl rfl) 0) g) b

/-- Keeping additional right bits does not change the mean left-section cost.
The two widths are internal. The masked copy has the same cost at each right
tape by twistMass, even when the offset reads beyond the original width. -/
theorem right_enlargement (B : N M) (v : m ≤ l) :
    mass l (costOut B m) * volume m = mass m (costOut B m) * volume l := by
  let H := fun u => mass l (weight (excluded B m u))
  have d : ZR H := by
    intro Γ A x p
    exact massD (F:=fun t => weight (excluded B m (x t))) l
      (oneD (excludedD B m p.up (sampleD _ (Num.norm (V.last _)))) (.const _))
  have e : ZR (costOut B m) := fun _ _ _ p => costOutD _ _ p
  have a : mass l H * volume m = mass l (costOut B m) * volume l := by
    rw [← massRight l d,← massRight l e]
    exact massEq _ (fun _ => scaleMass (excludedR _ _ _) (excludedL _ _ _) v)
  have g : ev m ≤ ev l := ll (monoL m v) (monoR l v)
  have b : mass l H * volume (ev m) = mass m (costOut B m) * volume (ev l) := by
    have w := scaleMass (outR B _) (outL _ _) g
    rw [← splitMass (weightR (outR B _)) (weightFlat ((outL _ _).upward g)),
      ← splitMass (weightR (outR B _)) (weightFlat (outL _ _))] at w
    exact w
  rw [vol_sq,vol_sq] at b
  have c : (mass l H * volume m) * volume m =
      mass m (costOut B m) * (volume l * volume l) := by grind
  rw [a] at c
  apply Std.IsPartialOrder.le_antisymm <;> apply cancel_le (vol_pos l) <;> grind
end IU863.Labels.Walsh
end
