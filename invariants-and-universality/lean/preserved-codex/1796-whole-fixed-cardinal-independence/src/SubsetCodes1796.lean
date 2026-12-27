import LinearLists1796
import GroundCover16410
import CardinalPreservation16410

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (E : CohenExtension.{0})

/-- Restrict ground relation names to the actual set of pairs, then
    compare their interpretations on the entire old set in the extension. -/
theorem subset_codes (raw : E.relationNames) (A P C : E.ground.obj)
    (p : ∀ x, E.ground.mem x P ↔ E.ground.AddCondition x)
    (c : E.ground.Product A P C) :
    E.extension.AtMost (E.extension.power (E.includeGround A))
      (E.includeGround (E.ground.power C)) := by
  let V := E.ground
  let N := E.extension
  let i := E.includeGround
  obtain ⟨r,h⟩ := N.relate (N.power (i A)) (i (V.power C)) (push (i A) (N.env E.generic))
    (fun s => ∀ x, N.mem x (s 2) → (N.mem x (s 0) ↔
      ∃ q, N.mem q (s 3) ∧ N.atPair (s 1) x q)) (by sets16410)
  change N.Rel (N.power (i A)) (i (V.power C)) r (fun y a =>
    ∀ x, N.mem x (i A) → (N.mem x y ↔ ∃ q, N.mem q E.generic ∧ N.atPair a x q)) at h
  apply disjoint_codes h
  · intro y hy
    obtain ⟨a,ha⟩ := raw _ _ ((N.laws.power_spec _ _).mp hy)
    obtain ⟨b,hb⟩ := V.cut C (V.env a) (fun s => V.mem (s 0) (s 1)) (by sets16410)
    change ∀ u, V.mem u b ↔ V.mem u C ∧ V.mem u a at hb
    refine ⟨i b,(E.lift_mem _ _).mpr ((V.laws.power_spec _ _).mpr
      (fun _ e => ((hb _).mp e).1)),?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp hx
    rw [ha _ hz]
    constructor
    · rintro ⟨q,hq,g,e⟩
      exact ⟨_,g,(E.lift_atPair _ _ _).mpr ((hb _).mpr
        ⟨(c _).mpr ⟨_,_,hz,(p _).mpr hq,rfl⟩,e⟩)⟩
    · rintro ⟨q,g,e⟩
      obtain ⟨u,hu,rfl⟩ := E.conditions _ g
      exact ⟨_,hu,g,((hb _).mp ((E.lift_atPair _ _ _).mp e)).2⟩
  · intro y z a hy hz _ s t
    apply N.laws.ext
    intro x
    exact ⟨fun e => let u := (N.laws.power_spec _ _).mp hy x e
                    (t x u).mpr ((s x u).mp e),
           fun e => let u := (N.laws.power_spec _ _).mp hz x e
                    (s x u).mpr ((t x u).mp e)⟩

end IU1796.Lower
