import IU13BMountCurrentTyped
import IU13BMountCurrentSymbols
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

theorem forward (tree : OrdinalGameTree M F d κ C) (packed : PackedGameTree M π C T)
    (clk : GStarBinaryClock M Clock) (abc : Alphabet M δ Γ) (stock : Tree M Clock T δ Γ S)
    (read : Read M Clock p l r) (branch : PackedGameBranch M δ T l r) :
    ∃ f, ∀ t, M.Map t M.omega M.omega → Through M Γ S p t f := by
  obtain ⟨z,a,x,g,_,_,_,gm,b⟩ := branch
  obtain ⟨f,u⟩ := encode abc gm z a x
  refine ⟨f,fun t tm => ⟨read.1,tm,u.1,?_⟩⟩
  intro k kw
  obtain ⟨s,sm,ss⟩ := actual_typed_raw_prefix read.1 kw
  obtain ⟨t₀,t₀m,t₀t⟩ := actual_typed_raw_prefix tm kw
  obtain ⟨f₀,f₀m,f₀f⟩ := actual_typed_raw_prefix u.1 kw
  refine ⟨_,_,_,sm,ss,t₀m,t₀t,f₀m,f₀f,stock.read.mpr ⟨k,kw,sm,t₀m,f₀m,?_⟩⟩
  intro n m nw nk nm mk
  obtain ⟨l',r',z',a',x',g',ll,rr,zz,aa,xx,gg,znode⟩ := b _ nw
  have ng := node_map tree packed znode gm gg
  rw [← map_at clk.1 nm] at mk
  refine ⟨_,_,_,_,_,_,_,znode,Rule5.HistoryMark.packed_fields_iff.mpr rfl,
    ll.1,rr.1,zz.1,aa.1,xx.1,ng,read.visible clk ss sm nw mk ll rr,?_⟩
  intro i hi
  have det := (u.2 i (M.omega_ord.1 _ nw _ hi)).restrict gm ng gg zz aa xx hi
  rw [map_at u.1 (f₀f _ (f₀m.2 _ (nk _ hi)).2)] at det
  exact ⟨_,(f₀m.2 _ (nk _ hi)).2,det⟩
end Current
end Arena
end IU13B1.Neeman
