import IU13BMountDeriveCylinder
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

def Realize (M : ZFCModel.{0}) (X w κ u : M.obj) :=
  ∃ v, M.mem v X ∧ MapInRank M X w κ v ∧ BaseSeq M X w κ u v

theorem realize_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => Realize M X (s 9) (s 6) (s 11)) := by
  have e := graphIn_adm_wide M 15 11 3 4 (by decide) (by decide) (by decide)
  have b := prefix_adm M 6 13 3 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have m := adm_map_high M 9 6 13 (by decide) (by decide) (by decide)
  have q := ((member M 3 9).imp ((e.and b).some 4)).all 3
  exact (m.and q).some 13

theorem realize_iff (x : FiniteCore M X) (kx : M.mem κ X)
    (ux : M.mem u X) (cx : M.mem C X) (m : M.Map u M.omega C) :
    Realize M X M.omega κ u ↔
      ∃ v, M.mem v X ∧ M.Map v M.omega κ ∧ ∀ n, M.mem n M.omega → PrefixIn M κ v n (M.app u n) := by
  unfold Realize
  refine exists_congr fun v => and_congr_right fun vx => ?_
  exact and_congr (mapInRank_iff x.trans x.nat kx vx) (base_iff x kx ux cx m)

theorem meet_transfer (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (ux : M.mem u X) :
    Realize M X M.omega κ u ↔ Realize M Y M.omega (M.app j κ) (M.app j u) := by
  let v := fun i : Nat => if i = 6 then κ else M.omega
  have mem i (_ : i < 11) : M.mem (v i) X := by unfold v;split;exact kx;exact x.nat
  have t : Realize M X M.omega κ u ↔ Realize M Y (M.app j M.omega) (M.app j κ) (M.app j u) :=
    elementary_transfer_parameters e (realize_adm M) 11 v ux mem
  rw [image_omega e x.trans ty x.nat] at t
  exact t

end Derived
end IU13B1.Neeman
