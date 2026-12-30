import IU13BMountDeriveRetain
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

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}
open IU13B1.RankClock
variable {N₁ N₂ Z₁ Wr : M.obj}
variable (ar : Arity M κ ρ j N₁ N₂ Z₁ U K)
include ar

theorem Arity.install (a : Inaccessible M δ) (v : levels M δ W)
    (kd : M.mem κ δ) (rd : M.mem ρ δ) (wk : M.mem M.omega κ)
    (el : Elementary M X Y j) (q : FiniteCore M X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (jump : M.sub ρ (M.app j κ))
    (fixed : ∀ n, M.mem n κ → M.app j n = n) (lst : HasLists M Y ρ)
    (nm : M.Map N₁ M.omega Wr) (km : M.mem K (M.app W δ)) :
    ∃ E F H, Written M X Y j (M.app W δ) κ ρ E F H K := by
  obtain ⟨E,F,H,_,written⟩ := write a v kd rd wk el q ty inc jump fixed lst
  obtain ⟨I,J,D,A,w⟩ := written.kit
  obtain ⟨I',i'⟩ := M.cartesian M.omega κ
  obtain ⟨A',a'⟩ := M.cartesian M.omega ρ
  obtain ⟨D',d'⟩ := M.cartesian M.omega (M.power (M.power I'))
  obtain ⟨K',bk⟩ := book M j ρ D' A'
  have key := rank_power_mem a v (rank_power_mem a v
    (limit_rank_product_object a v (rank_omega_mem a v) written.crit i'))
  have fix n (nw : M.mem n M.omega) := fixed n ((ord_mem a.1.1 kd).1 _ wk _ nw)
  have h := w.cylinders fix d' i' a' (inc _ key) bk
  have c := w.complete fix d' bk inc lst (initial_lists a.2.2.1 a.2.1 v written.crit)
  exact ⟨E,F,H,written.crit,written.supp,written.unary,written.binary,written.ternary,km,
    written.domains,written.boolean,written.normal,ar.cylinders el bk d' h,
    ar.complete el nm bk d' i' a' (v.trans a.1.1 (at_top _ _)) inc c,written.kit⟩

end Derived
end IU13B1.Neeman
