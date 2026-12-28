import IU13BBeyondRead

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}


def Mark (M : ZFCModel.{0}) (C E π I w t o H : M.obj) :=
  M.mem t H ∧
  (∀ p, M.mem p H → M.mem p C ∧ ∃ r, M.mem r I ∧ M.atPair π p r) ∧
  (∀ p, M.mem p H → ∀ q, M.atPair E p q → M.mem q H) ∧
  (∀ p, M.mem p H → ∀ q, M.mem q H → ∃ r, M.mem r H ∧ M.atPair E r p ∧ M.atPair E r q) ∧
  (∀ i, M.mem i o → ∃ X p, M.atPair w i X ∧ M.mem p H ∧ M.mem p X)

theorem mark_formula :
    Uniform (fun M s => Mark M (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)) := by
  unfold Mark
  packetFO

theorem on_image (v₀ : Projection M C E S R π) (vis : Visible ι I G) (p : M.obj)
    (hp : M.mem p C) :
    (∃ r, N.mem r I ∧ N.atPair (ι.j π) (ι.j p) r) ↔ M.app π p ∈ G := by
  constructor
  · rintro ⟨r,j',a'⟩
    obtain ⟨q,hq,rfl⟩ := (vis _).mp j'
    exact (map_at v₀.map ((ι.graph _ _ _).mp a')).symm ▸ hq
  exact fun i' => ⟨_,(vis _).mpr ⟨_,i',rfl⟩,(ι.graph _ _ _).mpr (v₀.map.2 _ hp).2⟩

end IU13B1.Stretch
