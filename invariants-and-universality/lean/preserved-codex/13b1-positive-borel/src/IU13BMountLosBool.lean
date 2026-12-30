import IU13BMountLosAtomic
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

theorem negate (q : codes M n Q U) (p : codes M n P V)
    (l : TruthLift M Q κ Λ E P G n D B) (d : minus M U D D') (b : minus M V B B') :
    TruthLift M Q κ Λ E P G n D' B' := by
  intro C c
  obtain ⟨S,I,h,k,e⟩ := l C c
  obtain ⟨W,wq,w⟩ := p₀.loc.sep p₀.crit h.1 (fun _ S i => ¬M.mem i S) (member M 4 2).neg
  have sk := fun x a => ((w x).mp a).1
  obtain ⟨J,y⟩ := p₀.rect.unary W wq sk
  refine ⟨_,_,⟨wq,sk,?_⟩,y,?_⟩
  · intro i ik t mt r
    rw [d,w,and_iff_right ik,and_iff_right ((q _).mpr mt),h.2.2 _ ik _ mt r]
  intro a al s ms r
  have z := triple_in al al al
  obtain ⟨x,xk,f,g⟩ := p₀.cube.realize (p₀.cube.meet z (p₀.cube.sign z (p₀.cube.unary _ _ y 0))
    (p₀.cube.sign z (p₀.cube.unary _ _ k 0))) z
  rw [b,and_iff_right ((p _).mpr ms),←e _ al _ ms r]
  exact f.trans (((w _).trans (and_iff_right (xk 0))).trans (not_congr g.symm))

theorem both (l : TruthLift M Q κ Λ E P G n D B)
    (r : TruthLift M Q κ Λ E P G n D' B') (d : meet M D D' A) (b : meet M B B' A') :
    TruthLift M Q κ Λ E P G n A A' := by
  intro C c
  obtain ⟨S,I,h,k,e⟩ := l C c
  obtain ⟨W,J,t,y,g⟩ := r C c
  obtain ⟨Z,zq,v⟩ := p₀.loc.sep h.1 t.1 (fun _ W i => M.mem i W) (member M 4 2)
  have sk := fun x a => h.2.1 _ ((v x).mp a).1
  obtain ⟨Y,f⟩ := p₀.rect.unary Z zq sk
  refine ⟨_,_,⟨zq,sk,?_⟩,f,?_⟩
  · intro i ik u mt a
    rw [d,v,h.2.2 _ ik _ mt a,t.2.2 _ ik _ mt a]
  intro a al s ms h'
  have z := triple_in al al al
  obtain ⟨x,_,u,h₁,h₂⟩ := p₀.cube.realize (p₀.cube.meet z (p₀.cube.sign z (p₀.cube.unary _ _ f 0))
    (p₀.cube.meet z (p₀.cube.sign z (p₀.cube.unary _ _ k 0)) (p₀.cube.sign z (p₀.cube.unary _ _ y 0)))) z
  rw [b,←e _ al _ ms h',←g _ al _ ms h']
  exact u.trans ((v _).trans (and_congr h₁.symm h₂.symm))
end Los
end IU13B1.Neeman
