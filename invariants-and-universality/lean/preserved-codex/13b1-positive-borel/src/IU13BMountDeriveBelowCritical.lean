import IU13BMountDeriveLowerPower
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

theorem bounded_by_critical (el : Elementary M X Y j) (tx : M.isTrans X)
    (ty : M.isTrans Y) (kx : M.mem κ X) (move : M.mem κ (M.app j κ))
    (fixed : ∀ i, M.mem i κ → M.app j i = i)
    (ax : M.mem A X) (fixA : M.app j A = A) (fixAll : ∀ z, M.mem z A → M.app j z = z)
    (mf : M.Map f A κ) (fx : M.mem f X) :
    ∃ b, M.mem b κ ∧ ∀ i, M.mem i A → M.mem (M.app f i) b := by
  by_contra no
  have high : Large.High M X κ A f := by
    intro b _ bk
    by_contra nz
    apply no
    refine ⟨b,bk,?_⟩
    intro i ia
    by_contra bad
    have ix := tx _ ax _ ia
    refine nz ⟨i,ix,ia,fun z zx link => ?_⟩
    rwa [← map_at mf ((Emb.link_iff tx fx ix zx).mp link)]
  have im : Large.High M Y (M.app j κ) A (M.app j f) := by
    have hh := (el.transfer3 (high_formula M) kx ax fx).mp high
    rwa [fixA] at hh
  have ky := ty _ (el.1.2 _ kx).1 _ move
  obtain ⟨i,iy,ia,h⟩ := im _ ky move
  have p := el.atPair tx ty fx (mf.2 _ ia).2
  rw [fixAll i ia,fixed _ (mf.2 _ ia).1] at p
  exact h _ (ty _ ky _ (mf.2 _ ia).1)
    ((Emb.link_iff ty (el.1.2 _ fx).1 iy (ty _ ky _ (mf.2 _ ia).1)).mpr p) (mf.2 _ ia).1

end Derived
end IU13B1.Neeman
