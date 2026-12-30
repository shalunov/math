import IU13BMountDeriveTwoWindows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
variable {T' R' P' G' f' : M.obj}
variable (m₀ : Plane M X κ ρ E F H T R P G) (m₁ : Plane M Z κ ρ E F H T' R' P' G')
  (el₀ : Elementary M X P f) (el₁ : Elementary M Z P' f')
  (co₀ : Constants M X κ G a P f) (co₁ : Constants M Z κ G' a P' f')
include m₀ m₁ el₀ el₁ co₀ co₁

theorem two_constants (ar : M.mem a ρ) (inc : M.sub X Z) (lx : M.mem L X)
    (tr : M.isTrans L) (low : LowTerms M X κ L ρ E V) (high : LowTerms M Z κ L ρ E V)
    (xl : M.mem x L) : M.app f x = M.app f' x := by
  have xx := m₀.loc.trans _ lx _ xl
  obtain ⟨s,sx,sm,sc,_,rfl,edge⟩ := co₀.values _ xx
  have ml : M.Map s κ L := ⟨sm.1,fun i ik =>
    ⟨(map_at sm (sc i ik)).symm ▸ xl,(sm.2 i ik).2⟩⟩
  have pv : M.mem (M.ordered s a) V := (low _).mpr
    ⟨s,a,κ,ρ,sx,ar,⟨fun _ h => h,LevyGraph.of_map ml⟩,m₀.full,ar,rfl⟩
  have eq := (two_windows m₀ m₁ el₀ el₁ co₀ co₁ ar lx (inc _ lx) tr low high).2 _ pv
  have tz := low_sub m₁.terms high (m₁.loc.trans _ (inc _ lx)) _ pv
  have val := (m₁.map.2 _ tz).2
  rw [←eq,map_at m₀.map edge] at val
  exact m₁.constant_unique ar ar
    ⟨s,inc _ sx,⟨sm.1,fun _ h => ⟨inc _ (sm.2 _ h).1,(sm.2 _ h).2⟩⟩,sc,_,rfl,val⟩
    (co₁.values _ (inc _ xx))

end Derived
end IU13B1.Neeman
