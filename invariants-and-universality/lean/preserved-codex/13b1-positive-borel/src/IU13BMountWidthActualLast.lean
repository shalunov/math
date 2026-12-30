import IU13BMountWidthLastCheck
import IU13BMountWidthLocalDigits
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
theorem actual_last (core : Local M X) (kx : M.mem κ X) (iw : M.mem i M.omega)
    (sx : M.mem S X) (last : LastTwo M κ i S A) : M.mem A X := by
  have sw := M.laws.infinity.1.2 _ iw
  have nw := M.laws.infinity.1.2 _ sw
  obtain ⟨D,c⟩ := M.map_space (M.succ (M.succ i)) κ
  have dx := actual_codes core kx nw c
  have ix := core.trans _ core.nat _ iw
  have hx := core.trans _ core.nat _ sw
  have bx := core.ordered hx sx
  have ax := core.ordered ix bx
  obtain ⟨B,bm,r⟩ := core.sep dx ax _ (last_check_adm M)
  have eq : B = A := by
    apply M.laws.ext
    intro f
    rw [r,last]
    rw [c f]
    refine and_congr_right fun fm => ?_
    have fx := core.trans _ dx _ ((c _).mpr fm)
    constructor
    · rintro ⟨i',iu,b',bu,h,h',hu,S',su,g,x,xu,y,yu,l,n,m⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff core.trans ax iu bu).mp h)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff core.trans bx hu su).mp g)
      exact ⟨_,_,(graphIn_iff core.trans fx hx xu).mp l,(graphIn_iff core.trans fx ix yu).mp n,
        (graphIn_iff core.trans sx xu yu).mp m⟩
    rintro ⟨x,y,l,n,m⟩
    have xu := core.trans _ kx _ (pair_domain fm l).2
    have yu := core.trans _ kx _ (pair_domain fm n).2
    exact ⟨_,ix,_,bx,(ordered_in_iff core.trans ax ix bx).mpr rfl,_,hx,_,sx,
      (ordered_in_iff core.trans bx hx sx).mpr rfl,x,xu,y,yu,
      (graphIn_iff core.trans fx hx xu).mpr l,(graphIn_iff core.trans fx ix yu).mpr n,
      (graphIn_iff core.trans sx xu yu).mpr m⟩
  exact eq ▸ bm
end Derived
end IU13B1.Neeman
