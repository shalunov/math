import IU13BMountLosFull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem inj (al : M.mem a Λ) (c : Constants M Q κ G a P i) : M.InjOn i Q := by
  intro x y xq yq e
  obtain ⟨f,fq,mf,r,_,rfl,fx⟩ := c.values _ xq
  obtain ⟨g,gq,mg,s,_,rfl,gy⟩ := c.values _ yq
  have w := triple_in al al al
  obtain ⟨v,vk,t⟩ := p₀.cube.realize
    (p₀.atomic w 0 0 (p₀.total fq mf al) (p₀.total gq mg al) true) w
  have u := ((map_at p₀.map fx).trans e).trans (map_at p₀.map gy).symm
  exact ((map_at mf (r _ (vk 0))).symm.trans (t.mp u)).trans (map_at mg (s _ (vk 0)))

theorem repeated (a₀ : M.mem a Λ) (c : Constants M Q κ G a P i)
    (ms : M.Map s n Q) (mt : M.Map t n P)
    (eq : Sync M n i s t) :
    ∃ C, Array M Q κ n C ∧ SeedAt M C G a t ∧ ∀ k, M.mem k κ → RowAt M C k s := by
  obtain ⟨W,w⟩ := M.relate n Q (push Q (push κ (push G (push a (push s (M.env t))))))
    (fun u => M.Map (u 1) (u 3) (u 2) ∧ ∃ x y p, M.atPair (u 6) (u 0) x ∧
      M.atPair (u 7) (u 0) y ∧ p = M.ordered (u 1) (u 5) ∧ M.atPair (u 4) p y ∧
      ∀ k, M.mem k (u 3) → M.atPair (u 1) k x) (by sets16410)
  change M.Rel n Q W (fun j f => M.Map f κ Q ∧ ∃ x y p, M.atPair s j x ∧ M.atPair t j y ∧
    p = M.ordered f a ∧ M.atPair G p y ∧ ∀ k, M.mem k κ → M.atPair f k x) at w
  obtain ⟨C,m,h⟩ := select w (by
    intro j jn
    obtain ⟨f,fq,mf,r,_,rfl,z⟩ := c.values _ (ms.2 _ jn).1
    rw [←eq _ jn] at z
    exact ⟨_,fq,mf,_,_,_,(ms.2 _ jn).2,(mt.2 _ jn).2,rfl,z,r⟩)
  have cols : Columns M Q κ n C := ⟨m,fun _ jn => (h _ jn).1⟩
  refine ⟨_,array.mpr cols,(seed p₀ cols a₀ mt).mpr ?_,?_⟩
  · intro j jn
    obtain ⟨_,_,_,_,_,q,rfl,u,_⟩ := h _ jn
    exact (map_at p₀.map u).trans (map_at mt q).symm
  intro k ik
  apply (row cols ik ms).mpr
  intro j jn
  obtain ⟨f,_,_,_,x,_,_,_,r⟩ := h _ jn
  exact (map_at ms x).trans (map_at f (r _ ik)).symm

theorem elementary (dec : Decoder M Q κ Λ E F l r) (choices : Selects M Q κ)
    (al : M.mem a Λ) (c : Constants M Q κ G a P i) : Elementary M Q P i := by
  refine ⟨c.map,inj p₀ al c,?_⟩
  intro n nw U V u v D B gen s t su tv fit
  have ms := (u _).mp su
  have mt := (v _).mp tv
  obtain ⟨C,d,e,h⟩ := repeated p₀ al c ms mt fit
  obtain ⟨S,I,q,m,w⟩ := generated p₀ dec choices nw u v gen _ d
  have a' := triple_in al al al
  obtain ⟨x,xk,z⟩ := p₀.cube.realize (p₀.cube.sign a' (p₀.cube.unary _ _ m 0)) a'
  exact ((q.2.2 _ (xk 0) _ ms (h _ (xk 0))).symm.trans z.symm).trans (w _ al _ mt e)
end Los
end IU13B1.Neeman
