import IU13BMountPolicyCodeAlignedGames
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

theorem lower_power (el : Elementary M (M.power X) Y j) (tx : M.isTrans X)
    (ty : M.isTrans Y) (strength : M.sub X Y)
    (cl : ∀ z, M.mem z X → M.mem (M.power z) X) :
    ∃ k, Elementary M X (M.app j X) k ∧ M.isTrans (M.app j X) ∧ M.sub X (M.app j X) ∧
      ∀ x, M.mem x X → M.app k x = M.app j x := by
  have tx' : M.isTrans (M.power X) :=
    fun _ hu _ hv => (M.laws.power_spec _ _).mpr (tx _ ((M.laws.power_spec _ _).mp hu _ hv))
  have self (x : M.obj) : M.mem x (M.power x) := (M.laws.power_spec _ _).mpr fun _ h => h
  have alg : Large.Lift.TruthAlgebra M (M.power X) Y j := by
    refine ⟨el.1,el.2.1,?_⟩
    intro n hn U V u v
    obtain ⟨K,hk,r⟩ := actual_least_closed_family u v
    exact ⟨K,hk,fun d b m => el.2.2 n hn U V u v d b ((r _ _).mp m)⟩
  obtain ⟨k,m,r⟩ := alg.restrict tx' ty (self X)
  refine ⟨k,m,el.map_trans ty (self X) tx,?_,r⟩
  have img := el.transfer3 ((((Emb.member M 2 1).imp
    (Emb.member M 2 0)).all 2).all 1) (self X) (self X) (self X)
  have cov : ∀ v, M.mem v Y → ∀ z, M.mem z Y → M.mem z v → M.mem z (M.app j X) :=
    img.mp (fun v hv z _ hz => (M.laws.power_spec _ _).mp hv z hz)
  exact fun z hz => cov _ (strength _ (cl _ hz)) _ (strength _ hz) (self z)

end Derived
end IU13B1.Neeman
