import IU13BMountCurrentReadRow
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

theorem Walk.rows_inside (ty : M.isTrans Q) :
    ∃ X, ∀ z, M.mem z X ↔ ∃ i, M.mem i M.omega ∧ M.mem (M.app P i) I ∧
      M.app (M.app C i) (M.app W (M.app P i)) = z := by
  obtain ⟨X,spec⟩ := M.cut (M.app π T₀) (push P (push C (push W (M.env I))))
    (fun h => ∃ i k c v, M.atPair (h 1) i k ∧ M.mem k (h 4) ∧ M.atPair (h 2) i c ∧
      M.atPair (h 3) k v ∧ M.atPair c v (h 0)) (by sets16410)
  refine ⟨X,fun z => (spec _).trans ?_⟩
  constructor
  · rintro ⟨_,i,k,c,v,ik,ki,ic,wv,cv⟩
    have iw := (pair_domain w₀.paths ik).1
    obtain rfl := map_at w₀.paths ik
    obtain rfl := map_at w₀.charts ic
    obtain rfl := map_at rows.rows wv
    exact ⟨_,iw,ki,map_at (w₀.chart _ iw).1 cv⟩
  rintro ⟨i,iw,ki,rfl⟩
  obtain ⟨inX,_,_,_,_,_,_,dec,hit,_⟩ := w₀.row rows ty iw ki
  exact ⟨by rw [dec];exact hit,_,_,_,_,(w₀.paths.2 _ iw).2,ki,(w₀.charts.2 _ iw).2,
    (rows.rows.2 _ ki).2,((w₀.chart _ iw).1.2 _ inX).2⟩

end Current
end Arena
end IU13B1.Neeman
