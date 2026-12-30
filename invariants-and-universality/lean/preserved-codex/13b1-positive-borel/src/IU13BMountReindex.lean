import IU13BMountTotalRep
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

namespace Plane
variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem reindex (lq : M.mem l Q) (ml : M.Map l κ κ)
    (fl : M.atPair F l C) (ca : M.atPair C c a)
    (cl : M.mem c Λ) (al : M.mem a Λ)
    (fq : M.mem f Q) (mf : M.Map f κ Q) :
    ∃ g, M.mem g Q ∧ M.Map g κ Q ∧ ev M G g c = ev M G f a ∧
      ∀ i, M.mem i κ → M.app g i = M.app f (M.app l i) := by
  obtain ⟨B,bq,fb,tr⟩ := p₀.bounds _ fq
  have m : M.Map f κ B := ⟨mf.1,fun _ i =>
    ⟨edge_mem tr fb (mf.2 _ i).2,(mf.2 _ i).2⟩⟩
  obtain ⟨g,gq,m',read⟩ := p₀.loc.compose p₀.crit p₀.crit bq lq fq ml m
  have mg : M.Map g κ Q :=
    ⟨m'.1,fun _ i => ⟨p₀.loc.trans _ bq _ (m'.2 _ i).1,(m'.2 _ i).2⟩⟩
  refine ⟨_,gq,mg,?_,read⟩
  have w := triple_in cl al al
  have s := p₀.cube.sign w (p₀.cube.binary _ _ fl 0 1)
  have h := p₀.atomic w 0 1 (p₀.total gq mg cl) (p₀.total fq mf al) true
  obtain ⟨row,k,v,e⟩ := p₀.cube.realize (p₀.cube.meet w s h) w
  exact e.mpr ((read _ (k 0)).trans (congrArg (M.app f) (map_at ml (v.mp ca))))

end Plane

def CommonLabel (M : ZFCModel.{0}) (Q κ G s a : M.obj) :=
  ∀ j x, M.atPair s j x →
    ∃ f, M.mem f Q ∧ M.Map f κ Q ∧ ∃ p, p = M.ordered f a ∧ M.atPair G p x
end IU13B1.Neeman
