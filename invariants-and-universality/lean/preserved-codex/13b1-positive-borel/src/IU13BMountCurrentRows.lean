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

/-- The odd rows are recorded at their original stages. The two assertions
about the retained word refer to the image by the original iteration arrow.
They make no reference to the path subsequently selected by the provider. -/
structure OddRows (M : ZFCModel.{0}) (L O J I W G T₀ p₀ : M.obj) : Prop where
  off : ¬M.mem M.empty I
  tree : M.mem T₀ (M.app L M.empty)
  tape : M.mem p₀ (M.app L M.empty)
  rows : M.Map W I G
  index : ∀ i, M.mem i I → M.atPair O M.empty i
  node : ∀ i f, M.mem i I → StageArrow M J M.empty i f →
    ∃ s t u, M.app W i = M.ordered (M.ordered s t) u ∧
      M.sub s (M.app f p₀) ∧ At M (M.app f T₀) s t u
  next : ∀ i j, M.mem i I → M.atPair O i j → M.mem j I
  extend : ∀ i j f s t u s' t' u', M.mem i I → M.atPair O i j → StageArrow M J i j f →
    M.app W i = M.ordered (M.ordered s t) u →
    M.app W j = M.ordered (M.ordered s' t') u' →
    M.sub (M.app f t) t' ∧ ¬ M.sub t' (M.app f t) ∧ M.sub (M.app f u) u'

/-- An even node carries a decreasing stage element, for example the
rank of the position in the tree against a winning II strategy. -/
def EvenDrop (M : ZFCModel.{0}) (L O J I R : M.obj) :=
  (∀ i, M.mem i M.omega → ¬M.mem i I → ∃ x, M.mem x (M.app L i) ∧ M.atPair R i x) ∧
  ∀ i j f x y, ¬M.mem i I → ¬M.mem j I → M.atPair O i j → StageArrow M J i j f →
    M.atPair R i x → M.atPair R j y → M.mem y (M.app f x)

def Shaped (M : ZFCModel.{0}) (Γ Z : M.obj) :=
  ∀ s t u, At M Z s t u → ∃ k, M.mem k M.omega ∧
    M.Map s k M.two ∧ M.Map t k M.omega ∧ M.Map u k Γ

theorem Delay.shaped (d : Delay M D S Γ Z) : Shaped M Γ Z := by
  intro s t u h
  obtain ⟨k,kw,sm,tm,um,_⟩ := d.read.mp h
  exact ⟨_,kw,sm,tm,um⟩

end Current
end Arena
end IU13B1.Neeman
