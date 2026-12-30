import IU13BMountDeriveWrite
import IU13BNativeRule5DeriveMoving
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
variable {N₁ N₂ Z₁ : M.obj}

structure Arity (M : ZFCModel.{0}) (κ ρ j N₁ N₂ I U K : M.obj) : Prop where
  tower : Rule5.ActualDerivedTower M N₁ N₂ j I K U
  numbers : ∀ n, M.mem n M.omega → M.atPair N₁ n (M.app N₁ n)
  source : ∀ n, M.mem n M.omega → Rule5.SupportStock M n κ (M.app N₁ n)
  output : ∀ n, M.mem n M.omega → Rule5.SupportStock M n ρ (M.app N₂ n)

variable (ar : Arity M κ ρ j N₁ N₂ I U K)
include ar

theorem Arity.call (nw : M.mem n M.omega) (a : ∀ t, M.mem t S → M.Map t n κ) :
    ∃ B, M.atPair K (M.ordered n S) B ∧
      ∀ t, M.mem t B ↔ M.Map t n ρ ∧ M.mem t (M.app j S) := by
  have v : M.sub S (M.app N₁ n) :=
    fun t z => (ar.source _ nw _).mpr (supportMap_iff.mpr (a t z))
  have b := (ar.tower.keys _).mpr ⟨n,S,_,nw,ar.numbers n nw,v,rfl⟩
  exact ⟨_,(ar.tower.map.2 _ b).2,fun t => (ar.tower.read _ nw _ v _).trans
    (and_congr ((ar.output _ nw t).trans supportMap_iff) Iff.rfl)⟩

theorem Arity.recover {Wr : M.obj} (nm : M.Map N₁ M.omega Wr) (e : Elementary M X Y j) (bk : LayerBook M j ρ D A Z₁)
    (keys : M.Product M.omega (M.power (M.power I')) D) (old : M.Product M.omega κ I')
    (stock : M.Product M.omega ρ A) (sx : M.mem S X) (nw : M.mem n M.omega)
    (q : M.atPair K (M.ordered n S) B) : M.atPair Z₁ (M.ordered n S) B := by
  obtain ⟨m,T,D',_,md,h,v⟩ := (ar.tower.keys _).mp (pair_domain ar.tower.map q).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
  have kn := ar.numbers _ nw
  have z : D' = M.app N₁ n := by
    exact (map_at nm md).symm.trans (map_at nm kn)
  subst D'
  have maps u (b : M.mem u S) : M.Map u n κ := supportMap_iff.mp ((ar.source _ nw _).mp (h _ b))
  obtain ⟨_,g,copy⟩ := ar.call nw maps
  have id := (map_at ar.tower.map q).symm.trans (map_at ar.tower.map g)
  obtain ⟨C,p,read⟩ := bk.pick e keys stock nw sx (fun u l => Calculus.row_bound old nw (maps u l))
  have eq := M.laws.ext _ C (fun t => (copy t).trans (read t).symm)
  exact (id.trans eq).symm ▸ p

end Derived
end IU13B1.Neeman
