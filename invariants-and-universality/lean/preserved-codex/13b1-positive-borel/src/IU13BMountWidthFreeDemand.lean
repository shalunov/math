import IU13BMountWidthThroughout
import IU13BMountLosRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open RankSets
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
namespace Bank
open Calculus
open Los
theorem arbitrary_demand (p : Local M X) (nw : M.mem n M.omega) (hi : M.mem i n)
    (rows : ∀ t, M.mem t D → M.Map t n X)
    (cx : M.mem C X) (kx : M.mem κ X) (closed : ∀ f, M.Map f κ X → M.mem f X) :
    Demand M D X (push C (push κ (M.env i))) := by
  obtain ⟨f,m,h⟩ := Los.pick M X κ n D C i p.nat
  have fx := closed _ m
  have ix := p.trans _ p.nat _ (M.omega_ord.1 _ nw _ hi)
  refine ⟨_,fx,(tuple_iff p.trans fx kx).mpr m,?_⟩
  rintro k xk ik ⟨t,tx,td,off⟩
  have mt := rows _ td
  obtain ⟨z,zd,mz,is,rest⟩ := h _ ik ⟨_,(mt.2 _ hi).1,t,td,mt,(mt.2 _ hi).2,
    (off_iff p.trans cx xk tx).mp off⟩
  have zx := p.rows _ nw _ mz
  have yx := (m.2 _ ik).1
  exact ⟨z,zx,⟨zd,(off_iff p.trans cx xk zx).mpr rest⟩,_,yx,
    (graphIn_iff p.trans zx ix yx).mpr is,(graphIn_iff p.trans fx xk yx).mpr (m.2 _ ik).2⟩
end Bank
end IU13B1.Neeman
