import IU13BMountCurrentFormula
import IU13BMountCurrentCheckTree
import IU13BNativeReadTreeInclusion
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

/-- The same label function supplies every branch-pair graph. This form
uses only the rank tree and the product, which persist for new reals. -/
def Every (M : ZFCModel.{0}) (Γ S p f : M.obj) :=
  M.Map f M.omega Γ ∧ ∀ k s t u, M.mem k M.omega → M.Map s k M.two → M.sub s p →
    M.Map t k M.omega → M.Map u k Γ → M.sub u f →
    M.mem (M.ordered (M.ordered s t) u) S

theorem Every.through (h : Every M Γ S p f) (pm : M.Map p M.omega M.two)
    (tm : M.Map t M.omega M.omega) : Through M Γ S p t f := by
  refine ⟨pm,tm,h.1,?_⟩
  intro k kw
  obtain ⟨s,sm,ss⟩ := actual_typed_raw_prefix pm kw
  obtain ⟨b,bm,bt⟩ := actual_typed_raw_prefix tm kw
  obtain ⟨u,um,uf⟩ := actual_typed_raw_prefix h.1 kw
  exact ⟨s,b,u,sm,ss,bm,bt,um,uf,h.2 k s b u kw sm ss bm um uf⟩

theorem every_of_projection (rk : RankedTree M F d κ U)
    (product : CorrespondingProduct M U H C) (grid : Grid M π)
    (packed : PackedGameTree M π C T) (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M κ Γ) (stock : Tree M Clock T κ Γ S)
    (read : Read M Clock p l r) (hit : GameTreeProjects M π κ C l r) :
    ∃ f, Every M Γ S p f := by
  obtain ⟨z,a,x,g,_,_,_,gm,b⟩ := (packedGameBranch_iff grid packed).mpr hit
  obtain ⟨f,u⟩ := encode abc gm z a x
  refine ⟨f,u.1,?_⟩
  intro k s t v kw sm ss tm vm vf
  refine stock.read.mpr ⟨k,kw,sm,tm,vm,?_⟩
  intro n m nw nk nm mk
  obtain ⟨l',r',z',a',x',g',ll,rr,zz,aa,xx,gg,znode⟩ := b _ nw
  obtain ⟨_,_,_,_,_,_,_,eq,_,_,_,_,_,prod⟩ := (packed _).mp znode
  have oe := (ordered_inj (M := M) (ordered_inj (M := M) eq).1).1
  obtain ⟨_,_,_,_,pe,hu,_⟩ := (product _).mp prod
  rw [←(ordered_inj (M := M) pe).1,←oe] at hu
  have ng := ((rankedTree_at rk).mp hu).2.2.2.1
  rw [← map_at clk.1 nm] at mk
  refine ⟨_,_,_,_,_,_,_,znode,Rule5.HistoryMark.packed_fields_iff.mpr rfl,
    ll.1,rr.1,zz.1,aa.1,xx.1,ng,read.visible clk ss sm nw mk ll rr,?_⟩
  intro i hi
  have det := (u.2 i (M.omega_ord.1 _ nw _ hi)).restrict gm ng gg zz aa xx hi
  rw [map_at u.1 (vf _ (vm.2 _ (nk _ hi)).2)] at det
  exact ⟨_,(vm.2 _ (nk _ hi)).2,det⟩
end Current
end Arena
end IU13B1.Neeman
