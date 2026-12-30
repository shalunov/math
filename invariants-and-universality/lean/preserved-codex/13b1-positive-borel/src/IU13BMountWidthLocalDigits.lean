import IU13BMountWidthLocalNormal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
open Arena.Policies.NodeCode.Witness.Near.Branch.Duo.Sheet.Reader

theorem LocalKit.digits (kit : LocalKit M P X Y j κ ρ I J D A E F H)
    (sub : M.sub X N) (lx : M.mem l X) (rx : M.mem r X)
    (digits : OnDigits M κ ρ j l r) :
    Decoder M N κ ρ E F l r := by
  obtain ⟨lm,rm,covers⟩ := digits
  have useF (g) (gx : M.mem g X) (q : M.Map g κ κ) : M.atPair F g (M.app F g) := by
    apply kit.pair.apply gx
    intro x xg
    obtain ⟨u,uk,rfl⟩ := q.1 _ xg
    exact (kit.sq _).mpr ⟨_,_,uk,(q.2 _ uk).1,rfl⟩
  have lf := useF _ lx lm
  have rf := useF _ rx rm
  refine ⟨sub _ lx,sub _ rx,lm,rm,kit.full,?_⟩
  intro x y xr yr
  obtain ⟨d,dr,dx,dy⟩ := covers _ xr _ yr
  exact ⟨_,_,_,dr,lf,rf,(kit.pair.pair kit.sq' lf dr xr).mpr dx,
    (kit.pair.pair kit.sq' rf dr yr).mpr dy⟩

theorem actual_codes (core : Local M X) (kx : M.mem κ X) (nw : M.mem n M.omega)
    (c : codes M n κ S) : M.mem S X := by
  obtain ⟨D,dx,eq⟩ := core.spaces _ (core.trans _ core.nat _ nw) _ kx
  have de : S = D := by
    apply M.laws.ext
    intro f
    rw [c f]
    constructor
    · intro fm
      have fx := core.rows _ nw _ (show M.Map f n X from
        ⟨fm.1,fun i h => ⟨core.trans _ kx _ (fm.2 _ h).1,(fm.2 _ h).2⟩⟩)
      exact (eq f fx).mpr fm
    exact fun fd => (eq _ (core.trans _ dx _ fd)).mp fd
  exact de.symm ▸ dx
end Derived
end IU13B1.Neeman
