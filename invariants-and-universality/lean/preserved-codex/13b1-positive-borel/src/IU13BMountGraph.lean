import IU13BMountConstant
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G D f g x y a b A J U V W : M.obj}
namespace Plane
variable (p : Plane M Q κ Λ E F H T R P G)
include p

theorem project_edge (uq : M.mem U Q) (v : FixedImage M Q κ G a U V)
    (m : M.Map U J Q) (edge : M.atPair V x y) :
    ∃ b r s d, Entry M Q κ Λ E r b ∧ Entry M Q κ Λ E s b ∧ M.Map r d Q ∧ M.Map s d Q ∧
      ev M G r b = x ∧ ev M G s b = y ∧ ∀ i, M.mem i d → M.atPair U (M.app r i) (M.app s i) := by
  obtain ⟨g,b,d,A,gq,bl,dq,dk,mg,e,ba,t,u⟩ := p.from_fixed uq v edge
  have h i (id' : M.mem i d) : ∃ j k, M.app g i = M.ordered j k := by
    obtain ⟨j,_,hj⟩ := m.1 _ (u _ id')
    exact ⟨j,_,hj⟩
  obtain ⟨r,s,rq,sq,mr,ms,eq⟩ := p.loc.split p.bounds dq gq mg h
  have l : Entry M Q κ Λ E r b := ⟨rq,bl,_,_,⟨dk,LevyGraph.of_map mr⟩,e,ba⟩
  have k : Entry M Q κ Λ E s b := ⟨sq,bl,_,_,⟨dk,LevyGraph.of_map ms⟩,e,ba⟩
  obtain ⟨x',y'⟩ := ordered_inj (M := M) ((p.ordered l k dq dk e ba mr ms gq mg eq).symm.trans t)
  exact ⟨_,_,_,_,l,k,mr,ms,x',y',fun j i => show M.mem (M.ordered (M.app r j) (M.app s j)) U from (eq j i) ▸ u j i⟩

theorem functional (uq : M.mem U Q) (v : FixedImage M Q κ G a U V)
    (m : M.Map U J Q) (e : M.atPair V x y) (k : M.atPair V x W) : y = W := by
  obtain ⟨b,r,s,d,l,h,mr,_,xr,ys,f⟩ := p.project_edge uq v m e
  obtain ⟨c,t,u,q,z,w,mt,_,xt,yu,g⟩ := p.project_edge uq v m k
  have a' := triple_in l.2.1 z.2.1 z.2.1
  have valid := p.cube.meet a' (p.cube.valid a' 0 l) (p.cube.valid a' 1 z)
  have eq := p.cube.meet a' (p.atomic a' 0 1 l z true) (p.atomic a' 0 1 h w true)
  obtain ⟨row,_,⟨i,j⟩,e₁,e₂⟩ := p.cube.realize (p.cube.meet a' valid eq) a'
  have m₁ := map_at m (f _ (pair_domain mr i).1)
  have m₂ := map_at m (g _ (pair_domain mt j).1)
  have ij : M.app r (row 0) = M.app t (row 1) := e₁.mp (xr.trans xt.symm)
  rw [ij] at m₁
  exact ys.symm.trans ((e₂.mpr (m₁.symm.trans m₂)).trans yu)

end Plane
end IU13B1.Neeman
