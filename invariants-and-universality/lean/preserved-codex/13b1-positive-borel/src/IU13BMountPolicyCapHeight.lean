import IU13BMountPolicyShortNode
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock
variable {α β ν η θ σ d₁ d₂ ρ U₁ U₂ args oldArgs newArgs perm arity dom rank rel exceeds : M.obj}

def MaxOrdinal (M : ZFCModel.{0}) (U x : M.obj) :=
  M.Ordinal x ∧ M.mem x U ∧ ∀ y, M.mem y U → M.Ordinal y → y = x ∨ M.mem y x

theorem actual_height (o : M.Ordinal θ) (lev : levels M θ H)
    (lt : M.mem η (M.succ θ)) (cap : MaxOrdinal M (M.app H η) x) :
    η = M.succ x := by
  have xη := Rule5.ordinal_in_actual_rank o lev lt cap.1 cap.2.1
  have oe := ordinal_le o lt
  apply M.laws.ext
  intro a
  constructor
  · intro ae
    rw [M.mem_succ]
    exact Or.symm (cap.2.2 a (lev.ordinals o lt _ ae) (ord_mem oe ae))
  intro ax
  rcases (M.mem_succ _ _).mp ax with y|e
  · exact oe.1 _ xη _ y
  exact e.symm ▸ xη

end Policies
end Arena
end IU13B1.Neeman
