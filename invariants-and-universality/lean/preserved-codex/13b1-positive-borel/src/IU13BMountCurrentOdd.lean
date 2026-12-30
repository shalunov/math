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

theorem Walk.odd (ev : EvenDrop M L O J I R) :
    ∃ i, M.mem i M.omega ∧ M.mem (M.app P i) I := by
  apply Classical.byContradiction
  intro no
  have all k (kw : M.mem k M.omega) : ¬M.mem (M.app P k) I :=
    fun h => no ⟨k,kw,h⟩
  obtain ⟨A,a⟩ := M.relate M.omega Q (push P (push C (M.env R)))
    (fun q => ∃ i c x, M.atPair (q 2) (q 0) i ∧ M.atPair (q 3) (q 0) c ∧
      M.atPair (q 4) i x ∧ M.atPair c x (q 1)) (by sets16410)
  obtain ⟨g,gm,h⟩ := select a fun k kw => by
    obtain ⟨x,xm,hx⟩ := ev.1 _ (w₀.paths.2 _ kw).1 (all _ kw)
    have z := (w₀.chart _ kw).1.2 _ xm
    exact ⟨_,z.1,_,_,_,(w₀.paths.2 _ kw).2,(w₀.charts.2 _ kw).2,hx,z.2⟩
  have read (k) (kw : M.mem k M.omega) : ∃ x, M.mem x (M.app L (M.app P k)) ∧
      M.atPair R (M.app P k) x ∧ M.app g k = M.app (M.app C k) x := by
    obtain ⟨i,c,x,ik,ck,xi,cx⟩ := h _ kw
    obtain rfl := map_at w₀.paths ik
    obtain rfl := map_at w₀.charts ck
    have m := (w₀.chart _ kw).1
    exact ⟨_,(pair_domain m cx).1,xi,(map_at m cx).symm⟩
  apply model_no_membership_descent gm
  intro k kw
  have sw := M.laws.infinity.1.2 _ kw
  have ij := w₀.legal _ _ sw (at_top _ _)
  have iw := (w₀.paths.2 _ kw).1
  have jw := (w₀.paths.2 _ sw).1
  obtain ⟨f,ff⟩ := w₀.tree.arrow _ _ iw jw (.inr ij)
  obtain ⟨x,xm,xi,bx⟩ := read _ kw
  obtain ⟨y,ym,yj,by'⟩ := read _ sw
  have fm := w₀.tree.admissible _ _ _ iw jw (.inr ij) ff
  rw [bx,by',w₀.commute sw (at_top _ _) f ff xm]
  exact ((w₀.chart _ sw).mem_iff ym (fm.1.2 _ xm).1).mpr
    (ev.2 _ _ _ _ _ (all _ kw) (all _ sw) ij ff xi yj)

end Current
end Arena
end IU13B1.Neeman
