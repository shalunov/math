import IU13BMountCurrentInitial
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

def Read (V : ZFCModel.{0}) (D raw l r : V.obj) :=
  V.Map raw V.omega V.two ∧ ∀ i, V.mem i V.omega →
    (V.app raw (V.app D i) = V.one ↔ V.mem i l) ∧
    (V.app raw (V.succ (V.app D i)) = V.one ↔ V.mem i r)

theorem one_at (fm : M.Map f k Γ) (iw : M.mem i k) :
    M.atPair f i M.one ↔ M.app f i = M.one :=
  ⟨map_at fm,fun h => h ▸ (fm.2 _ iw).2⟩

theorem Visible.bits {l' r' : M.obj} (vis : Visible M Clock M.one s n l' r')
    (clk : GStarBinaryClock M Clock) (read : Read M Clock p l r)
    (ss : M.sub s p) (sm : M.Map s k M.two) (nw : M.mem n M.omega)
    (fit : M.sub (M.app Clock n) k) (ll : M.sub l' n) (rr : M.sub r' n) :
    BitsAt M l n l' ∧ BitsAt M r n r' := by
  have a i (ii : M.mem i k) : M.atPair s i M.one ↔ M.app p i = M.one :=
    (one_at sm ii).trans (by rw [map_at read.1 (ss _ (sm.2 _ ii).2)])
  have eq i (hi : M.mem i n) : (M.mem i l' ↔ M.mem i l) ∧ (M.mem i r' ↔ M.mem i r) := by
    obtain ⟨j,_,ji,rfl,left,right⟩ := vis _ hi
    rw [← map_at clk.1 ji] at left right
    have iw := M.omega_ord.1 _ nw _ hi
    have odd := clk.2.2.2.1 _ _ iw nw hi
    have even := M.omega_ord.2.1 _ (clk.1.2 _ nw).1 _ odd _ ((M.mem_succ _ _).mpr (.inr rfl))
    exact ⟨left.symm.trans ((a _ (fit _ even)).trans (read.2 _ iw).1),
      right.symm.trans ((a _ (fit _ odd)).trans (read.2 _ iw).2)⟩
  exact ⟨⟨ll,fun _ h => (eq _ h).1⟩,rr,fun _ h => (eq _ h).2⟩

theorem Read.visible {l' r' : M.obj}
    (read : Read M Clock p l r) (clk : GStarBinaryClock M Clock)
    (ss : M.sub s p) (sm : M.Map s k M.two) (nw : M.mem n M.omega)
    (fit : M.sub (M.app Clock n) k) (ll : BitsAt M l n l') (rr : BitsAt M r n r') :
    Visible M Clock M.one s n l' r' := by
  intro i hi
  have iw := M.omega_ord.1 _ nw _ hi
  have odd := clk.2.2.2.1 _ _ iw nw hi
  have even := M.omega_ord.2.1 _ (clk.1.2 _ nw).1 _ odd _ ((M.mem_succ _ _).mpr (.inr rfl))
  refine ⟨_,_,(clk.1.2 _ iw).2,rfl,?_,?_⟩
  · rw [one_at sm (fit _ even),← map_at read.1 (ss _ (sm.2 _ (fit _ even)).2)]
    exact (read.2 _ iw).1.trans (ll.2 _ hi).symm
  rw [one_at sm (fit _ odd),← map_at read.1 (ss _ (sm.2 _ (fit _ odd)).2)]
  exact (read.2 _ iw).2.trans (rr.2 _ hi).symm
end Current
end Arena
end IU13B1.Neeman
