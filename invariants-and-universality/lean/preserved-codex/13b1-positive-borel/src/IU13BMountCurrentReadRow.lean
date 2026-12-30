import IU13BMountCurrentWalk
import IU13BMountCurrentRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
variable {X V O J μ I E G c h₀ T₀ p₀ s' t' u' k' m' g' : M.obj}
open IU13B2.Dyadic.InternalTree
variable (w₀ : Walk M L O J F Q π P C V)
include w₀
variable (rows : OddRows M L O J I W G T₀ p₀)
include rows

theorem Walk.row (ty : M.isTrans Q)
    (iw : M.mem i M.omega) (pi : M.mem (M.app P i) I) :
    let X := M.app L (M.app P i)
    let c := M.app C i
    let a := M.app W (M.app P i)
    M.mem a X ∧ ∃ s t u, a = M.ordered (M.ordered s t) u ∧
      M.mem t X ∧ M.mem u X ∧
      M.app c a = M.ordered (M.ordered (M.app c s) (M.app c t)) (M.app c u) ∧
      At M (M.app π T₀) (M.app c s) (M.app c t) (M.app c u) ∧ M.sub (M.app c s) (M.app π p₀) := by
  have pw := (w₀.paths.2 _ iw).1
  have zw := M.laws.infinity.1.1
  have zi := rows.index _ pi
  have nz : M.app P i ≠ M.empty := fun eq => rows.off (eq ▸ pi)
  obtain ⟨f,ff⟩ := w₀.tree.arrow _ _ zw pw (.inr zi)
  have fe := w₀.tree.admissible _ _ _ zw pw (.inr zi) ff
  have tr := w₀.tree.ranks _ pw
  have e := w₀.chart _ iw
  obtain ⟨s,t,u,eq,sub,node⟩ := rows.node _ _ pi ff
  have mt := (fe.1.2 _ rows.tree).1
  have mp := (fe.1.2 _ rows.tape).1
  have inside := tr _ mt _ node
  obtain ⟨st,ux⟩ := fields tr inside
  obtain ⟨sx,tx⟩ := fields tr st
  have pair := e.ordered tr ty inside
  rw [e.ordered tr ty st] at pair
  refine ⟨eq.symm ▸ inside,s,t,u,eq,tx,ux,?_,?_,?_⟩
  · exact (congrArg (M.app (M.app C i)) eq).trans pair
  · unfold At
    rw [w₀.at_first iw nz rows.tree ff,← pair]
    exact (e.mem_iff inside mt).mpr node
  rw [w₀.at_first iw nz rows.tape ff]
  exact (e.sub_iff tr ty sx mp).mpr sub

end Current
end Arena
end IU13B1.Neeman
