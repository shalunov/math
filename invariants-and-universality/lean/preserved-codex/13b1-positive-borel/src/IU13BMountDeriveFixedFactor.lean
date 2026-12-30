import IU13BMountDeriveCover
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
open IU13B1.RankClock
variable {δ : M.obj} (fac : Factor M X Y j κ ρ E G P c)

include fac in
theorem Factor.fixes (tp : M.isTrans P) (tr : M.isTrans A)
    (cover : ∀ x, M.mem x A → ∃ y, M.mem y P ∧ M.app c y = x) :
    M.sub A P ∧ ∀ x, M.mem x A → M.app c x = x := by
  have eq (u y) (ua : M.mem u A) (yp : M.mem y P) (yu : M.app c y = u) : y = u := by
    by_contra no
    obtain ⟨D',cut⟩ := M.cut A (push P (M.env c))
      (fun s => ∃ z, M.mem z (s 1) ∧ M.atPair (s 2) z (s 0) ∧ z ≠ s 0) (by sets16410)
    change ∀ t, M.mem t D' ↔ M.mem t A ∧ ∃ z, M.mem z P ∧ M.atPair c z t ∧ z ≠ t at cut
    have bad := (cut u).mpr ⟨ua,y,yp,yu ▸ (fac.map.2 _ yp).2,no⟩
    obtain ⟨b,bd,min⟩ := M.laws.foundation D' (fun q => M.laws.empty_spec _ (q ▸ bad))
    obtain ⟨ba,z,zp,zb,diff⟩ := (cut _).mp bd
    have prior (t v) (tb : M.mem t b) (vp : M.mem v P) (vt : M.app c v = t) : v = t := by
      by_contra ne
      exact min _ tb ((cut t).mpr ⟨tr _ ba _ tb,v,vp,vt ▸ (fac.map.2 _ vp).2,ne⟩)
    apply diff
    apply M.laws.ext
    intro t
    constructor
    · intro tz
      have pt := tp _ zp _ tz
      have image := (fac.member _ _ pt zp).mpr tz
      rw [map_at fac.map zb] at image
      exact (congrArg (fun w => M.mem w b) (prior _ _ image pt rfl)).mpr image
    intro tb
    obtain ⟨v,vp,vt⟩ := cover t (tr _ ba _ tb)
    have vz := (fac.member _ _ vp zp).mp (by rw [vt,map_at fac.map zb]; exact tb)
    exact prior _ _ tb vp vt ▸ vz
  constructor
  · intro x xa
    obtain ⟨y,yp,r⟩ := cover _ xa
    exact eq _ _ xa yp r ▸ yp
  intro x xa
  obtain ⟨y,yp,r⟩ := cover _ xa
  exact (congrArg (M.app c) (eq _ _ xa yp r).symm).trans r

end Derived
end IU13B1.Neeman
