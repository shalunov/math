import IU13BMountLosHit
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

theorem hit (p : Local M Y) (ly : M.mem L Y)
    (cy : M.mem C Y) (dy : M.mem D Y) (iy : M.mem i Y) (ky : M.mem k Y)
    (c : Columns M L κ n C) (nw : M.mem n M.omega) (ym : M.mem y Y)
    (rows : ∀ t, M.mem t D → M.Map t n L) :
    Hit M Y D C i k y ↔ Candidate M L n D C i k y := by
  constructor
  · rintro ⟨t,ty,td,g,h⟩
    refine ⟨t,td,rows _ td,(graphIn_iff p.trans ty iy ym).mp g,?_⟩
    intro j f x ne r s
    have jy := p.trans _ (p.trans _ p.nat _ nw) _ (pair_domain c.family r).1
    have fy := p.trans _ ly _ (pair_domain c.family r).2
    have xy := p.trans _ ly _ (pair_domain (rows _ td) s).2
    exact (graphIn_iff p.trans fy ky xy).mp (h _ jy ne _ fy
      ((graphIn_iff p.trans cy jy fy).mpr r) _ xy ((graphIn_iff p.trans ty jy xy).mpr s))
  rintro ⟨t,td,_,g,h⟩
  have ty := p.trans _ dy _ td
  refine ⟨_,ty,td,(graphIn_iff p.trans ty iy ym).mpr g,?_⟩
  intro j jy ne f fy r x xy s
  exact (graphIn_iff p.trans fy ky xy).mpr (h _ _ _ ne
    ((graphIn_iff p.trans cy jy fy).mp r) ((graphIn_iff p.trans ty jy xy).mp s))

theorem unpack (p : Local M Y) (cy : M.mem C Y) (dy : M.mem D Y) (iy : M.mem i Y) :
    PickTest M Y (M.ordered D (M.ordered C i)) k y ↔
      ((∃ z, M.mem z Y ∧ Hit M Y D C i k z) → Hit M Y D C i k y) := by
  have ci := p.ordered cy iy
  have di := p.ordered dy ci
  constructor
  · rintro ⟨_,d,_,b,u,_,c,_,i',v,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans di d b).mp u)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans ci c i').mp v)
    exact h
  exact fun h => ⟨_,dy,_,ci,(ordered_in_iff p.trans di dy ci).mpr rfl,
    _,cy,_,iy,(ordered_in_iff p.trans ci cy iy).mpr rfl,h⟩
end Los
end IU13B1.Neeman
