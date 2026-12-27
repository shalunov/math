import IU863Splitting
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
variable {B D : N M} {F C : Real M → Z M}

theorem good_total (r : Rule (half M) n (ev m) l B D) (d : ZR C)
    (e : Flat m C) (z : ∀ s, Empty m s → C s = 0) :
    energy l (total (ev (half M)) (projected m (good m C))) ≤
      64 * (volume l * energy m C) := by
  have p := goodD m d
  have g := projectedD m p
  rw [disjoint_energy g (fun _ _ a b => cross_good d z (rollWire r a) (rollWire r b))]
  have u := sumLe (n:=ev (half M)) (g.norm l) (ziC (volume l * energy m C)) (by
    intro j a
    unfold projected; rw [synth_energy (rollWire r a) (p.atNat j) (goodL e j)]
    exact mul_le_mul_of_nonneg_left (good_energy d _ _) (by have := vol_pos l; grind))
  rwa [sumC,nfull] at u

theorem bad_total (r : Rule (half M) n (ev m) l B D) (d : ZR C) (e : Flat m C) :
    energy l (total (ev (half M)) (projected m (bad m C))) ≤
      64 * (volume l * energy m C) := by
  have p := badD m d
  have g := projectedD m p
  have u := energy64 l g
  rw [sumEq (g.norm l) ((ziC (volume l)).mul (p.norm m)) (by
    intro j a; exact synth_energy (rollWire r a) (p.atNat j) (badL e j)),
    sumMul _ (p.norm m)] at u
  have h := mul_le_mul_of_nonneg_left (bad_energy d m (ev (half M)))
    (show 0 ≤ volume l by have := vol_pos l; grind)
  grind

theorem norm_pair {G H : Real M → Z M} (d : ZR G) (e : ZR H) (l : N M) :
    energy l (fun a => G a + H a) ≤ 2 * (energy l G + energy l H) := by
  have h := massLe l ((d.add e).mul (d.add e))
    ((zrC 2).mul ((d.mul d).add (e.mul e))) (fun a => poly _ _)
  rwa [massMul _ ((d.mul d).add (e.mul e)),massAdd _ (d.mul d) (e.mul e)] at h

def neighbors (F : Real M → Z M) (j : N M) (a : Real M) := F (roll j a)
def score (F : Real M → Z M) := total (ev (half M)) (neighbors F)
theorem neighborD (d : ZR F) : Family (neighbors F) :=
  fun _ _ _ _ p q => d (rollD p q)
theorem scoreR (d : ZR F) : ZR (score F) := (neighborD d).sum _
theorem normalize (d : ZR F) (e : Flat m F) (a : Real M) :
    volume m * score F a =
    total (ev (half M)) (projected m (good m (coeff m F))) a +
    total (ev (half M)) (projected m (bad m (coeff m F))) a := by
  have c := coeffR d m
  have g := projectedD m (goodD m c)
  have b := projectedD m (badD m c)
  unfold score total
  rw [← sumAdd _ (g.atReal a) (b.atReal a),← sumMul _ ((neighborD d).atReal a)]
  apply sumEq ((ziC _).mul ((neighborD d).atReal a)) ((g.atReal a).add (b.atReal a))
  intro j _
  rw [← split_synth _ c]
  exact (expand d e (roll j a)).symm

theorem cancel_le {v a b : Z M} (h : 0 < v) (u : v*a ≤ v*b) : a ≤ b := by
  apply Classical.byContradiction; intro t
  have w := mul_lt_mul_of_pos_left (show b < a by grind) h
  grind

theorem centered_bound (r : Rule (half M) n (ev m) l B D)
    (d : ZR F) (e : Flat m F) (z : mass m F = 0) :
    volume m * energy l (score F) ≤ 256 * volume l * energy m F := by
  have c := coeffR d m
  have f := coeffFlat m F
  have a := good_total r c f (fun _ h => coeff_empty h z)
  have b := bad_total r c f
  have u := norm_pair ((projectedD m (goodD m c)).sum (ev (half M)))
    ((projectedD m (badD m c)).sum (ev (half M))) l
  have v : energy l (fun x => volume m * score F x) ≤ 256 * (volume l * energy m (coeff m F)) := by
    rw [funext (normalize d e)]; grind
  have p := scoreR d
  unfold energy at v
  rw [massEq l (G:=fun x => (volume m * volume m) * (score F x * score F x))
    (by intro x; grind),massMul l (p.mul p)] at v
  have w := parseval d e
  unfold energy at w ⊢
  rw [w] at v
  apply cancel_le (vol_pos m)
  grind
end IU863.Labels.Walsh
end
