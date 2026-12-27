import IU222PairedNorm
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Expansion
open IU863.Labels.Walsh Lean.Grind.OrderedRing
open IU863.Labels.Walsh (total)
set_option maxHeartbeats 14000000
variable {m l a b : N M} {s t : Real M} {P Q : Real M → Prop}
    {F C : Real M → Z M} {G : N M → Real M → Z M}


theorem aggregate_count (p : Region M P) (r : Real M) :
    aggregate (weight P) r = num (count (Hits (half M) P r)) := by
  let n := ev (half M)
  have t : IU821FO.Lists (fun i => i < n) n id :=
    ⟨fun _ _ _ _ e => e,fun i =>
      ⟨fun v => ⟨_,v,rfl⟩,fun ⟨j,l,e⟩ => (show j = i from e) ▸ l⟩⟩
  have u : LocalPred M (Hits (half M) P r) :=
    fun i => (i.lt (Num.const _)).and (p (shiftsD i (RV.const r)))
  rw [← IU863.Labels.Walsh.restricted (Computes.ident (o:=id)).1 t u (hits_card _ p r) (fun _ w => w.1)]
  apply sumEq ((movedD (weightR p)).atReal r)
    (fun _ _ _ i => oneD (u i) (.const _))
  intro a i
  exact congrArg (fun E => oneAt E 1) (propext ⟨fun w => ⟨i,w⟩,And.right⟩)

theorem crowd_score (p : Region M P) (h : 8 * mass m (weight P) ≤ volume m)
    (z : Crowded (half M) P s) :
    24 * volume m ≤ aggregate (centered m P) s := by
  have y := nle.mpr z
  rw [nhalf,← aggregate_count p] at y
  have t := mul_le_mul_of_nonneg_left y (show 0 ≤ volume m by have := vol_pos m; grind)
  have g := (movedD (weightR p)).atReal s
  unfold aggregate IU863.Labels.Walsh.total moved centered
  unfold aggregate IU863.Labels.Walsh.total moved at t
  unfold moved at g
  rw [sumAdd _ ((ziC _).mul g) (ziC _),sumMul _ g,sumC,nfull]
  grind

theorem crowd_lower (p : Region M P) (q : Region M Q)
    (h : 8 * mass m (weight P) ≤ volume m) (w : ∀ s, Q s → Crowded (half M) P s) (l : N M) :
    576 * (volume m * volume m) * mass l (weight Q) ≤ energy l (aggregate (centered m P)) := by
  have g : ZR (aggregate (centered m P)) := (movedD (centerR m p)).sum _
  rw [← massMul _ (weightR q)]
  apply massLe _ ((zrC _).mul (weightR q)) (g.mul g)
  intro r
  unfold weight
  by_cases u : Q r
  · rw [one_yes u]
    have a := crowd_score p h (w _ u)
    have b := vol_pos m
    have t := mul_nonneg (show 0 ≤ aggregate (centered m P) r - 24 * volume m by grind)
      (show 0 ≤ aggregate (centered m P) r + 24 * volume m by grind)
    grind
  rw [one_no u]
  have := IU863.Labels.Walsh.square (aggregate (centered m P) r)
  grind

end Expansion
end IU222FO.Decode
