import IU13BMountCurrentUniform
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

def Board (V : ZFCModel.{0}) (D Γ π κ C S : V.obj) :=
  ∃ T, PackedGameTree V π C T ∧ Tree V D T κ Γ S ∧
    ∀ p l r, Read V D p l r →
      (GameTreeProjects V π κ C l r ↔ ∃ f, Every V Γ S p f) ∧
      ∀ t, V.Map t V.omega V.omega →
        (GameTreeProjects V π κ C l r ↔ ∃ f, Through V Γ S p t f)

theorem board_of_product (rk : RankedTree M F d κ U)
    (product : CorrespondingProduct M U H C) (grid : Grid M π)
    (packed : PackedGameTree M π C T) (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M κ Γ) (tree : Tree M Clock T κ Γ S) :
    Board M Clock Γ π κ C S := by
  refine ⟨T,packed,tree,?_⟩
  intro p l r read
  have pos := every_of_projection rk product grid packed clk abc tree read
  have neg t f (h : Through M Γ S p t f) :=
    (packedGameBranch_iff grid packed).mp (h.packed clk abc tree read)
  refine ⟨⟨pos,?_⟩,?_⟩
  · rintro ⟨f,h⟩
    obtain ⟨t,m,_⟩ := M.refl_bound M.omega
    exact neg t f (h.through read.1 m)
  intro t tm
  exact ⟨fun h => (pos h).imp fun _ a => a.through read.1 tm,fun ⟨_,u⟩ => neg _ _ u⟩

/-- The original rank product fixes the tree before either player moves.
All the branch and projection quantifiers in the second conclusion are over
the receiving model, including its new reals and ordinal sequences. -/
theorem board (source : OrdinalGameTree M F d κ C) (grid : Grid M π)
    (clk : GStarBinaryClock M Clock) (abc : Alphabet M κ Γ) :
    ∃ S, Board M Clock Γ π κ C S ∧
      ∀ {E : ZFCModel.{0}} (ι : Inclusion M E),
        Board E (ι.j Clock) (ι.j Γ) (ι.j π) (ι.j κ) (ι.j C) (ι.j S) := by
  obtain ⟨T,t⟩ := exists_packedGameTree M π C
  obtain ⟨S,tree⟩ := stock M Clock T κ Γ
  obtain ⟨_,_,U,H,_,_,rk,sec,prod⟩ := source
  refine ⟨S,board_of_product rk prod grid t clk abc tree,?_⟩
  intro E ι
  exact board_of_product (rankedTree_check ι rk) (correspondingProduct_check ι rk sec prod)
    (grid_up grid ι) (packedGameTree_check_any ι t) (clock_check ι clk)
    (alphabet_check ι abc) (tree_check ι clk abc tree)
end Current
end Arena
end IU13B1.Neeman
