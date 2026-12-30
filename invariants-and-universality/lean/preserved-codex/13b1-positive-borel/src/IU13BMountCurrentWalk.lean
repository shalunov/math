import IU13BMountCurrentChain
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

/-- Data read directly from the same-model branch in the common provider. -/
structure Walk (M : ZFCModel.{0}) (L O J F Q π P C V : M.obj) : Prop where
  tree : OriginalTreeDiagram M L O J F
  paths : M.Map P M.omega M.omega
  start : M.app P M.empty = M.empty
  legal : ∀ i j, M.mem j M.omega → M.mem i j → M.atPair O (M.app P i) (M.app P j)
  charts : M.Map C M.omega V
  chart : ∀ i, M.mem i M.omega → Elementary M (M.app L (M.app P i)) Q (M.app C i)
  first : M.app C M.empty = π
  squares : CopiedPathSquares M L J P C

theorem walk (tree : OriginalTreeDiagram M L O J F)
    (c : SameModelCopiedBranch M L O J E π Q U) :
    ∃ P C V, Walk M L O J F Q π P C V := by
  obtain ⟨P,C,V,_,_,_,_,_,⟨pm,start,legal,cm,chart,_,sq,_⟩,z,_⟩ := c
  exact ⟨_,_,_,tree,pm,start,legal,cm,chart,z,sq⟩

variable (w₀ : Walk M L O J F Q π P C V)
include w₀

theorem Walk.commute (jw : M.mem j M.omega) (ij : M.mem i j)
    (f : M.obj) (ff : StageArrow M J (M.app P i) (M.app P j) f)
    (xa : M.mem x (M.app L (M.app P i))) :
    M.app (M.app C i) x = M.app (M.app C j) (M.app f x) := by
  have iw := M.omega_ord.1 _ jw _ ij
  have el := w₀.tree.admissible _ _ _ (w₀.paths.2 _ iw).1 (w₀.paths.2 _ jw).1
    (.inr (w₀.legal _ _ jw ij)) ff
  obtain ⟨z,rfl,ff⟩ := ff
  exact actual_copy_all_squares w₀.tree w₀.paths w₀.legal w₀.charts w₀.chart w₀.squares
    i j jw ij _ _ _ ff (el.1.2 _ xa).2 xa (el.1.2 _ xa).1

theorem Walk.at_first (iw : M.mem i M.omega) (ip : M.app P i ≠ M.empty)
    (xa : M.mem x (M.app L M.empty)) (ff : StageArrow M J M.empty (M.app P i) f) :
    M.app π x = M.app (M.app C i) (M.app f x) := by
  have zi : M.mem M.empty i := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 iw with rfl|lt|gt
    · exact (ip w₀.start).elim
    · exact lt
    exact (M.laws.empty_spec _ gt).elim
  rw [← w₀.first]
  exact w₀.commute iw zi f (by rw [w₀.start]; exact ff) (by rw [w₀.start]; exact xa)

end Current
end Arena
end IU13B1.Neeman
