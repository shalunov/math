import IU13BMountCapacityEnum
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
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

theorem low (p : Local M P) (l : Bounds M P) (v : Limit M P ρ)
    (h : History M P ρ H) (top : M.atPair H ρ D) (ord : M.sub ρ D) (wr : M.mem M.omega ρ)
    (cut : RegularCut M P α J B) (lt : M.mem ρ α)
    (wp : M.mem W P) (cart : M.Product ρ ρ W)
    (fp : M.mem f P) (m : M.Map f W ρ) (j : M.InjOn f W) :
    M.sub D B ∧ M.mem ρ B ∧ M.mem D B ∧ ∃ g, M.mem g B ∧ M.Map g ρ D ∧ M.Onto g ρ D := by
  have t := cut.hist.lower lt
  obtain ⟨U,u⟩ := t.exists_at (at_top _ _)
  have du : D = U := M.laws.ext _ _ (fun x =>
    ⟨fun a => h.common t top u x a (p.trans _ (edge_mem p.trans h.book top) _ a),
     fun b => t.common h u top x b (p.trans _ (edge_mem p.trans t.book u) _ b)⟩)
  subst U
  obtain ⟨db,sub⟩ := cut.hist.below (at_top _ _) cut.top lt u
  have rb := cut.ordinals _ lt
  obtain ⟨g,gp,mg,o⟩ := enumerate p l v h top (ord _ wr) wp cart fp m j
  have y := cut.relative_local p (cut.hist.ord.1 _ lt _ wr)
  obtain ⟨I,ib,r⟩ := y.square db
  refine ⟨sub,rb,db,_,cut.downward gp ib ?_,mg,o⟩
  intro x xg
  obtain ⟨i,ir,rfl⟩ := mg.1 _ xg
  exact (r _).mpr ⟨_,_,ord _ ir,(mg.2 _ ir).1,rfl⟩
end Capacity
end IU13B1.Neeman
