import IU13BMountShiftGraph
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

structure OnTerms (M : ZFCModel.{0}) (Z N P ρ π σ G₀ G j : M.obj) : Prop where
  map : M.Map j N P
  inj : M.InjOn j N
  membership : ∀ x y, M.mem x N → M.mem y N → (M.mem (M.app j x) (M.app j y) ↔ M.mem x y)
  read : ∀ f b x, M.mem f Z → M.mem b ρ → M.atPair G₀ (M.ordered f b) x →
    M.atPair G (M.ordered (M.app π f) (M.app σ b)) (M.app j x)

theorem Transfer.on_terms (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
    (o : Plane M Z κ ρ E F H T₀ R₀ N G₀)
    (m : Lifted M Q σ κ ρ E F H l r T R P G) :
    ∃ j, OnTerms M Z N P ρ π σ G₀ G j := by
  obtain ⟨j,mj,k⟩ := d.shifted_graph o m
  have both x y (xn : M.mem x N) (yn : M.mem y N) (bit : Bool) :
      testAt M bit (M.app j x) (M.app j y) ↔ testAt M bit x y := by
    obtain ⟨f,a,u,rfl⟩ := o.term xn
    obtain ⟨g,b,v,rfl⟩ := o.term yn
    rw [k _ _ u,k _ _ v]
    exact (d.atomic o m u v bit).symm
  refine ⟨j,mj,fun _ _ xn yn => (both _ _ xn yn true).mp,fun _ _ xn yn => both _ _ xn yn false,?_⟩
  intro f b x _ _ t
  obtain ⟨g,a,e,u⟩ := entry o.terms (pair_domain o.map t).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  rw [←map_at o.map t]
  have z := k f b u
  exact z.symm ▸ (m.map.2 _ ((d.key u).stock m.terms)).2
end IU13B1.Neeman
