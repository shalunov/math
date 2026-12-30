import IU13BMountSplit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G D f g x y a b A : M.obj}
def FixedImage (M : ZFCModel.{0}) (Q κ G a x y : M.obj) :=
  ∃ f, M.mem f Q ∧ M.Map f κ Q ∧ (∀ i, M.mem i κ → M.atPair f i x) ∧
    ∃ w, w = M.ordered f a ∧ M.atPair G w y

namespace Plane
variable (p : Plane M Q κ Λ E F H T R P G)
include p

theorem constant_image (xq : M.mem x Q) (al : M.mem a Λ) :
    ∃ y, M.mem y P ∧ FixedImage M Q κ G a x y := by
  obtain ⟨f,fq,m,e⟩ := p.const xq
  have t := (p.total fq m al).stock p.terms
  exact ⟨_,(p.map.2 _ t).1,_,fq,m,fun i k => e i k ▸ (m.2 i k).2,_,rfl,(p.map.2 _ t).2⟩

theorem into_fixed (al : M.mem a Λ) (z : FixedImage M Q κ G a x y)
    (e : Entry M Q κ Λ E g b) (m : M.Map g D Q)
    (r : ∀ i, M.mem i D → M.mem (M.app g i) x) : M.mem (ev M G g b) y := by
  obtain ⟨f,fq,mf,v,_,rfl,h⟩ := z
  rw [←map_at p.map h]
  have w := triple_in e.2.1 al al
  obtain ⟨s,k,i,u⟩ := p.cube.realize (p.cube.meet w (p.cube.valid w 0 e)
    (p.atomic w 0 1 e (p.total fq mf al) false)) w
  apply u.mpr
  change M.mem (M.app g (s 0)) (M.app f (s 1))
  rw [map_at mf (v _ (k 1))]
  exact r _ (pair_domain m i).1

theorem from_fixed (xq : M.mem x Q) (z : FixedImage M Q κ G a x y)
    {u : M.obj} (uy : M.mem u y) :
    ∃ g b d A, M.mem g Q ∧ M.mem b Λ ∧ M.mem d Q ∧ M.sub d κ ∧ M.Map g d Q ∧
      M.atPair E d A ∧ M.mem b A ∧ ev M G g b = u ∧ ∀ i, M.mem i d → M.mem (M.app g i) x := by
  obtain ⟨f,fq,mf,v,_,rfl,h⟩ := z
  have t := (pair_domain p.map h).1
  have up := p.trans _ (pair_domain p.map h).2 _ uy
  obtain ⟨l,b,l',rfl⟩ := p.term up
  rw [←map_at p.map h] at uy
  have hit := (p.edge _ _ (l'.stock p.terms) t).mp uy
  obtain ⟨D,_,pf,_,_⟩ := l'.2.2
  obtain ⟨d,g,dq,gq,pg,sub,w⟩ := p.loc.trim p.crit xq l'.1 pf
  obtain ⟨A,ea⟩ := p.rect.unary _ dq pg.1
  obtain ⟨_,_,_,_,S,C,o,r,ss,cc,bc⟩ := hit
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) o
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) r
  have ba : M.mem b A := by
    refine p.rect.left _ _ _ _ ea cc ?_ _ _ bc
    intro i j e
    obtain ⟨_,_,a',b',m,n,o',k⟩ := (ss _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) o'
    have bx := (map_at mf n).symm.trans (map_at mf (v _ (pair_domain mf n).1))
    exact (pair_domain pg.2.map ((w _ _).mpr ⟨m,bx ▸ k⟩)).1
  have mg := pg.2.map
  have m : M.Map g d Q := ⟨mg.1,fun _ i => ⟨p.loc.trans _ xq _ (mg.2 _ i).1,(mg.2 _ i).2⟩⟩
  have e : Entry M Q κ Λ E g b := ⟨gq,l'.2.1,_,_,⟨pg.1,LevyGraph.of_map m⟩,ea,ba⟩
  refine ⟨_,_,_,_,gq,l'.2.1,dq,pg.1,m,ea,ba,?_,fun _ i => (mg.2 _ i).1⟩
  have k := triple_in e.2.1 e.2.1 e.2.1
  obtain ⟨s,_,i,both⟩ := p.cube.realize (p.cube.meet k (p.cube.valid k 0 e)
    (p.atomic k 0 0 e l' true)) k
  exact both.mpr (map_at pf.2.map (sub _ i)).symm

end Plane
end IU13B1.Neeman
