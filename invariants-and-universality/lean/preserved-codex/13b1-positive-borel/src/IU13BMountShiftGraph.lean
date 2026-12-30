import IU13BMountShiftAtoms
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

namespace Transfer
variable (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
include d
variable (o : Plane M Z κ ρ E F H T₀ R₀ N G₀)
variable (m : Lifted M Q σ κ ρ E F H l r T R P G)
include o m

theorem shifted_graph :
    ∃ j, M.Map j N P ∧ ∀ f a, Entry M Z κ ρ E f a →
      M.app j (ev M G₀ f a) = ev M G (M.app π f) (M.app σ a) := by
  obtain ⟨R',rel⟩ := M.relate N P (push G₀ (push G (push π (M.env σ))))
    (fun s => ∃ f a u v p q, p = M.ordered f a ∧ q = M.ordered u v ∧
      M.atPair (s 2) p (s 0) ∧ M.atPair (s 4) f u ∧ M.atPair (s 5) a v ∧
      M.atPair (s 3) q (s 1)) (by sets16410)
  change M.Rel N P R' (fun x y => ∃ f a u v p q, p = M.ordered f a ∧ q = M.ordered u v ∧
      M.atPair G₀ p x ∧ M.atPair π f u ∧ M.atPair σ a v ∧ M.atPair G q y) at rel
  obtain ⟨j,jm,sq⟩ := select rel (by
    intro x xn
    obtain ⟨f,a,u,rfl⟩ := o.term xn
    have k := m.map.2 _ ((d.key u).stock m.terms)
    exact ⟨_,k.1,_,_,_,_,_,_,rfl,rfl,(o.map.2 _ (u.stock o.terms)).2,
      (d.pred.1.2 _ u.1).2,(d.issuer.1.2 _ (d.fromIssuer.trans _ d.r _ u.2.1)).2,k.2⟩)
  refine ⟨_,jm,?_⟩
  intro f a u
  obtain ⟨g,b,_,_,_,_,rfl,rfl,hit,gu,bv,copy⟩ := sq _ (o.map.2 _ (u.stock o.terms)).1
  obtain ⟨g',b',eq,v⟩ := entry o.terms (pair_domain o.map hit).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  rw [←map_at d.pred.1 gu,←map_at d.issuer.1 bv] at copy
  exact (map_at m.map copy).symm.trans ((d.atomic o m v u true).mp (map_at o.map hit))

end Transfer
end IU13B1.Neeman
